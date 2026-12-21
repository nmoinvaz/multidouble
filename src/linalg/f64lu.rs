//! The same blocked LU in plain f64, for the mixed-precision Newton step (an f64 Jacobian).
use super::ddlu::{CW, NB, NC};
use super::{fma_rows, pivot_search, rows_in, DDLu};
use crate::simd::{self, Kernel, Simd};
use crate::v8::V8;
use rayon::prelude::*;

/// `panel_getf2` in f64 (one array; multipliers by the pivot's reciprocal, as LAPACK's dgetf2).
fn panel_getf2_f64<S: Simd>(
    n: usize,
    ld: usize,
    j0: usize,
    jb: usize,
    pa: &mut [f64],
    perm: &mut [usize],
) -> Result<(), String> {
    S::vectorize(
        #[inline(always)]
        move || {
            let mut m = vec![0.0f64; ld];
            let mut blocks: Vec<usize> = Vec::with_capacity(ld / 8);
            for c in 0..jb {
                let k = j0 + c;
                let ck = c * ld;
                let (p, best) = pivot_search::<S>(&pa[ck..ck + ld], k, n);
                if best == 0.0 || !best.is_finite() {
                    return Err(format!("singular or non-finite pivot at column {k} ({best})"));
                }
                perm[k] = p;
                if p != k {
                    for j in 0..jb {
                        pa.swap(j * ld + k, j * ld + p);
                    }
                }
                let inv = V8::<S>::splat(1.0 / pa[ck + k]);
                let mut i = 8 * ((k + 1) / 8);
                while i < n {
                    let x = V8::load(&pa[ck + i..ck + i + 8]);
                    rows_in::<S>(i, k + 1, n)
                        .sel(x.mul(inv), x)
                        .store(&mut pa[ck + i..ck + i + 8]);
                    i += 8;
                }
                if k + 1 == n || c + 1 == jb {
                    continue;
                }
                let r0 = 8 * ((k + 1) / 8);
                blocks.clear();
                let mut i = r0;
                while i < ld {
                    let mut nz = false;
                    for r in i..i + 8 {
                        m[r] = if r > k && r < n { pa[ck + r] } else { 0.0 };
                        nz |= m[r] != 0.0;
                    }
                    if nz {
                        blocks.push(i);
                    }
                    i += 8;
                }
                if blocks.is_empty() {
                    continue;
                }
                let (_, ra) = pa.split_at_mut((c + 1) * ld);
                let w = jb - c - 1;
                for ch in ra[..w * ld].chunks_mut(ld) {
                    if ch[k] == 0.0 {
                        continue;
                    }
                    let nt = V8::<S>::splat(-ch[k]);
                    for &i in &blocks {
                        V8::load(&m[i..i + 8])
                            .fma(nt, V8::load(&ch[i..i + 8]))
                            .store(&mut ch[i..i + 8]);
                    }
                }
            }
            Ok(())
        },
    )
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn tile_rows_f64<S: Simd, const R: usize, const W: usize>(
    ch: &mut [f64],
    cols: &[usize],
    nto: &[usize],
    nt: &[f64],
    rows: &[(usize, usize)],
    pk: &[f64],
    jb: usize,
) {
    let mut acc = [[V8::<S>::zero(); W]; R];
    for r in 0..R {
        for q in 0..W {
            let o = cols[q] + rows[r].0;
            acc[r][q] = V8::load(&ch[o..o + 8]);
        }
    }
    // Check the packed rows and factor columns once per tile.
    let packed: [_; R] = std::array::from_fn(|r| {
        let start = rows[r].1;
        &pk[start..start + 8 * jb]
    });
    let factors: [_; W] = std::array::from_fn(|q| {
        let start = nto[q];
        &nt[start..start + jb]
    });
    for c in 0..jb {
        let mut l = [V8::zero(); R];
        for r in 0..R {
            l[r] = V8::load(&packed[r][c * 8..]);
        }
        for q in 0..W {
            let t = V8::splat(factors[q][c]);
            for r in 0..R {
                acc[r][q] = l[r].fma(t, acc[r][q]);
            }
        }
    }
    for r in 0..R {
        for q in 0..W {
            let o = cols[q] + rows[r].0;
            acc[r][q].store(&mut ch[o..o + 8]);
        }
    }
}

/// `gemm` in f64 (4 row blocks x NC columns per register tile)
fn gemm_f64<S: Simd>(
    jb: usize,
    ch: &mut [f64],
    cols: &[usize],
    nto: &[usize],
    nt: &[f64],
    rows: &[(usize, usize)],
    pk: &[f64],
) {
    const TR64: usize = 4;
    S::vectorize(
        #[inline(always)]
        move || {
            let mut j = 0;
            while j < cols.len() {
                let w = (cols.len() - j).min(NC);
                let mut r = 0;
                while r < rows.len() {
                    let h = (rows.len() - r).min(TR64);
                    if w == NC && h == TR64 {
                        tile_rows_f64::<S, TR64, NC>(ch, &cols[j..], &nto[j..], nt, &rows[r..], pk, jb);
                    } else {
                        for q in 0..w {
                            for rr in 0..h {
                                tile_rows_f64::<S, 1, 1>(
                                    ch,
                                    &cols[j + q..],
                                    &nto[j + q..],
                                    nt,
                                    &rows[r + rr..],
                                    pk,
                                    jb,
                                );
                            }
                        }
                    }
                    r += h;
                }
                j += w;
            }
        },
    )
}

impl DDLu {
    /// The blocked LU of `factor_blocked` (the same panels, row swaps, skipped zero blocks and register tiles) in plain
    /// f64 on an f64 matrix: an f64 LU with partial pivoting (backward stable: L U = P (A + E), |E| of the order of
    /// n eps |L| |U|), stored with lo = 0 so that the double-double solves (solve, solve_t, solve_many, chord) use these
    /// factors as they are. For the mixed-precision Newton step, whose Jacobian is f64 to begin with.
    pub fn factor_f64(n: usize, ld: usize, a: Vec<f64>, par: bool) -> Result<DDLu, String> {
        simd::dispatch(FactorF64 { n, ld, a, par })
    }

    pub(super) fn factor_f64_on<S: Simd>(n: usize, ld: usize, mut a: Vec<f64>, par: bool) -> Result<DDLu, String> {
        S::vectorize(
            #[inline(always)]
            move || {
                assert!(ld.is_multiple_of(8) && ld >= n && a.len() >= ld * n);
                let mut perm = vec![0usize; n];
                // the packed multipliers, kept across the panels: every block is written in full before it is read
                let mut pk_buf: Vec<f64> = Vec::new();
                let mut j0 = 0;
                while j0 < n {
                    let jb = NB.min(n - j0);
                    let je = j0 + jb;
                    let (left, rest) = a.split_at_mut(j0 * ld);
                    let (pan, right) = rest.split_at_mut(jb * ld);
                    panel_getf2_f64::<S>(n, ld, j0, jb, pan, &mut perm)?;
                    let pv = &perm[j0..je];
                    for ch in left.chunks_mut(ld) {
                        for (c, &p) in pv.iter().enumerate() {
                            if p != j0 + c {
                                ch.swap(j0 + c, p);
                            }
                        }
                    }
                    if je == n {
                        break;
                    }
                    let pan: &[f64] = pan;
                    let mut tri = vec![0.0f64; jb * jb];
                    for c in 0..jb {
                        for i in j0 + c + 1..je.min(n) {
                            tri[c * jb + i - j0] = pan[c * ld + i];
                        }
                    }
                    let nrb = (ld - je) / 8;
                    if pk_buf.len() < nrb * jb * 8 {
                        pk_buf.resize(nrb * jb * 8, 0.0);
                    }
                    let pk = &mut pk_buf[..nrb * jb * 8];
                    let mut rows: Vec<(usize, usize)> = Vec::with_capacity(nrb);
                    for rb in 0..nrb {
                        let mut nz = false;
                        for c in 0..jb {
                            for r in 0..8 {
                                let i = je + rb * 8 + r;
                                let x = if i < n { pan[c * ld + i] } else { 0.0 };
                                pk[(rb * jb + c) * 8 + r] = x;
                                nz |= x != 0.0;
                            }
                        }
                        if nz {
                            rows.push((je + rb * 8, rb * jb * 8));
                        }
                    }
                    let ncols = n - je;
                    let task = |ch: &mut [f64]| {
                        S::vectorize(
                            #[inline(always)]
                            || {
                                let w = ch.len() / ld;
                                let mut nt = vec![0.0f64; w * jb];
                                let mut cols: Vec<usize> = Vec::with_capacity(w);
                                let mut nto: Vec<usize> = Vec::with_capacity(w);
                                for j in 0..w {
                                    let h = &mut ch[j * ld..(j + 1) * ld];
                                    for (c, &p) in pv.iter().enumerate() {
                                        if p != j0 + c {
                                            h.swap(j0 + c, p);
                                        }
                                    }
                                    if h[j0..je].iter().all(|&x| x == 0.0) {
                                        continue;
                                    }
                                    for c in 0..jb {
                                        let k = j0 + c;
                                        let t = -h[k];
                                        nt[j * jb + c] = t;
                                        if t == 0.0 {
                                            continue;
                                        }
                                        let tv = V8::<S>::splat(t);
                                        let mut i = 8 * ((k + 1) / 8);
                                        while i < je {
                                            let mv = V8::load(&tri[c * jb + i - j0..c * jb + i - j0 + 8]);
                                            mv.fma(tv, V8::load(&h[i..i + 8])).store(&mut h[i..i + 8]);
                                            i += 8;
                                        }
                                    }
                                    if nt[j * jb..(j + 1) * jb].iter().any(|&x| x != 0.0) {
                                        cols.push(j * ld);
                                        nto.push(j * jb);
                                    }
                                }
                                if !rows.is_empty() {
                                    gemm_f64::<S>(jb, ch, &cols, &nto, &nt, &rows, pk);
                                }
                            },
                        )
                    };
                    let r = &mut right[..ncols * ld];
                    if par && ncols * (ld - j0) > 16384 {
                        r.par_chunks_mut(CW * ld).for_each(task);
                    } else {
                        r.chunks_mut(CW * ld).for_each(task);
                    }
                    j0 = je;
                }
                let lo = vec![0.0; a.len()];
                Ok(DDLu { n, ld, hi: a, lo, perm })
            },
        )
    }
}

/// Partial-pivoting LU, in place, of the first `np` columns of an `nr` x `ncol` f64 matrix: the step of a block
/// (staircase) LU that factors one group of columns and passes the Schur complement on to the next, where the square
/// [`DDLu::factor_f64`] does not apply.
///
/// `a` is column-major with leading dimension `ld` (a multiple of 8, at least `nr`), with rows `nr..ld` zero.
/// Afterwards rows `0..np` of the first `np` columns hold U11 and the rows below them the multipliers L21 (unit lower
/// triangular L11 above them); rows `0..np` of the columns `np..ncol` hold U12, and rows `np..nr` of those columns the
/// Schur complement A22 - L21 U12. `perm[k]` (`k < np`) is the row swapped with row `k` at step `k`, and every swap is
/// applied to all `ncol` columns. The panels, row swaps, skipped zero blocks, register tiles and parallel column
/// chunks are those of `factor_f64`, on the backend [`simd::dispatch`] picks, bitwise the same on every backend. The
/// triangular update inside a panel runs row by row from the pivot down, where `factor_f64` uses aligned 8-row
/// blocks, which can turn a -0 above the pivot into +0: with `nr = ncol = np` the factors equal `factor_f64`'s except
/// possibly in the sign of zero entries.
pub fn lu_rect_f64(
    nr: usize,
    ncol: usize,
    np: usize,
    ld: usize,
    a: &mut [f64],
    perm: &mut [usize],
    par: bool,
) -> Result<(), String> {
    simd::dispatch(LuRectF64 {
        nr,
        ncol,
        np,
        ld,
        a,
        perm,
        par,
    })
}

pub(super) fn lu_rect_f64_on<S: Simd>(
    nr: usize,
    ncol: usize,
    np: usize,
    ld: usize,
    a: &mut [f64],
    perm: &mut [usize],
    par: bool,
) -> Result<(), String> {
    S::vectorize(
        #[inline(always)]
        move || {
            assert!(
                ld.is_multiple_of(8) && ld >= nr && np <= nr && np <= ncol && a.len() >= ld * ncol && perm.len() >= np
            );
            let mut j0 = 0;
            while j0 < np {
                let jb = NB.min(np - j0);
                let je = j0 + jb;
                let (left, rest) = a.split_at_mut(j0 * ld);
                let (pan, right) = rest.split_at_mut(jb * ld);
                panel_getf2_f64::<S>(nr, ld, j0, jb, pan, perm)?;
                let pv = &perm[j0..je];
                for ch in left.chunks_mut(ld) {
                    for (c, &p) in pv.iter().enumerate() {
                        if p != j0 + c {
                            ch.swap(j0 + c, p);
                        }
                    }
                }
                if je == ncol {
                    break;
                }
                let pan: &[f64] = pan;
                // the multipliers packed by 8-row blocks from the aligned row r0 below je for the tiles (zero for rows
                // < je, which the triangular update takes from the panel, and for rows >= nr)
                let r0 = 8 * (je / 8);
                let nrb = (ld - r0) / 8;
                let mut pk = vec![0.0f64; nrb * jb * 8];
                let mut rows: Vec<(usize, usize)> = Vec::with_capacity(nrb);
                for rb in 0..nrb {
                    let mut nz = false;
                    for c in 0..jb {
                        for r in 0..8 {
                            let i = r0 + rb * 8 + r;
                            if i >= je && i < nr {
                                let x = pan[c * ld + i];
                                pk[(rb * jb + c) * 8 + r] = x;
                                nz |= x != 0.0;
                            }
                        }
                    }
                    if nz {
                        rows.push((r0 + rb * 8, rb * jb * 8));
                    }
                }
                let task = |ch: &mut [f64]| {
                    S::vectorize(
                        #[inline(always)]
                        || {
                            let w = ch.len() / ld;
                            let mut nt = vec![0.0f64; w * jb];
                            let mut cols: Vec<usize> = Vec::with_capacity(w);
                            let mut nto: Vec<usize> = Vec::with_capacity(w);
                            for j in 0..w {
                                let h = &mut ch[j * ld..(j + 1) * ld];
                                for (c, &p) in pv.iter().enumerate() {
                                    if p != j0 + c {
                                        h.swap(j0 + c, p);
                                    }
                                }
                                if h[j0..je].iter().all(|&x| x == 0.0) {
                                    continue;
                                }
                                for c in 0..jb {
                                    let k = j0 + c;
                                    let t = -h[k];
                                    nt[j * jb + c] = t;
                                    if t == 0.0 {
                                        continue;
                                    }
                                    fma_rows::<S>(h, &pan[c * ld..(c + 1) * ld], k + 1, je, t);
                                }
                                if nt[j * jb..(j + 1) * jb].iter().any(|&x| x != 0.0) {
                                    cols.push(j * ld);
                                    nto.push(j * jb);
                                }
                            }
                            if !rows.is_empty() {
                                gemm_f64::<S>(jb, ch, &cols, &nto, &nt, &rows, &pk);
                            }
                        },
                    )
                };
                let ncr = ncol - je;
                let r = &mut right[..ncr * ld];
                if par && ncr * (ld - j0) > 16384 {
                    r.par_chunks_mut(CW * ld).for_each(task);
                } else {
                    r.chunks_mut(CW * ld).for_each(task);
                }
                j0 = je;
            }
            Ok(())
        },
    )
}

struct FactorF64 {
    n: usize,
    ld: usize,
    a: Vec<f64>,
    par: bool,
}

impl Kernel for FactorF64 {
    type Output = Result<DDLu, String>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        DDLu::factor_f64_on::<S>(self.n, self.ld, self.a, self.par)
    }
}

struct LuRectF64<'a> {
    nr: usize,
    ncol: usize,
    np: usize,
    ld: usize,
    a: &'a mut [f64],
    perm: &'a mut [usize],
    par: bool,
}

impl Kernel for LuRectF64<'_> {
    type Output = Result<(), String>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        lu_rect_f64_on::<S>(self.nr, self.ncol, self.np, self.ld, self.a, self.perm, self.par)
    }
}
