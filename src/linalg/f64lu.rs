//! The same blocked LU in plain f64, for the mixed-precision Newton step (an f64 Jacobian).
use super::ddlu::{nonzero_rows, swap_moves, CW, NB, NC};
use super::{fma_rows, pivot_search, rows_in, DDLu};
use crate::simd::{self, Kernel, Simd};
use crate::v8::V8;
use rayon::prelude::*;

type F64Cols<'a> = (&'a mut [f64], &'a mut [(usize, usize, bool)]);

/// the row interchanges of one panel on a column whose bits are zero outside the rows [e.0, e.1), except that rows e.1
/// on hold a negative zero where e.2: those that move bits, e grown to cover the rows they write
#[inline(always)]
fn swap_rows_f64(a: &mut [f64], e: &mut (usize, usize, bool), j0: usize, pv: &[usize]) {
    for (c, &p) in pv.iter().enumerate() {
        let k = j0 + c;
        let z = if e.2 { (-0.0f64).to_bits() } else { 0 };
        if p != k
            && swap_moves((e.0, e.1), !e.2, k, p, |r, below| {
                a[r].to_bits() == if below { z } else { 0 }
            })
        {
            a.swap(k, p);
            e.0 = e.0.min(k);
            e.1 = e.1.max(p + 1);
        }
    }
}

/// `panel_getf2` in f64 (one array; multipliers by the pivot's reciprocal, as LAPACK's dgetf2).
fn panel_getf2_f64<S: Simd>(
    n: usize,
    ld: usize,
    j0: usize,
    jb: usize,
    pa: &mut [f64],
    perm: &mut [usize],
    end: usize,
) -> Result<usize, String> {
    S::vectorize(
        #[inline(always)]
        move || {
            // rows from end on are zero bits in every panel column: the search and updates stop there, and the
            // scaling writes those rows' 0 x 1 / pivot without reading them, all of them from a pivot whose
            // reciprocal is not finite on (the rows of the end returned)
            let mut end = end;
            let mut m = vec![0.0f64; ld];
            let mut blocks: Vec<usize> = Vec::with_capacity(ld / 8);
            for c in 0..jb {
                let k = j0 + c;
                let ck = c * ld;
                let ne = n.min(end);
                let (p, best) = pivot_search::<S>(&pa[ck..ck + ld], k, ne);
                if best == 0.0 || !best.is_finite() {
                    return Err(format!("singular or non-finite pivot at column {k} ({best})"));
                }
                perm[k] = p;
                if p != k {
                    for j in 0..jb {
                        pa.swap(j * ld + k, j * ld + p);
                    }
                }
                let r = 1.0 / pa[ck + k];
                if !r.is_finite() {
                    end = ld;
                }
                let ne = n.min(end);
                let inv = V8::<S>::splat(r);
                let mut i = 8 * ((k + 1) / 8);
                while i < ne {
                    let x = V8::load(&pa[ck + i..ck + i + 8]);
                    rows_in::<S>(i, k + 1, n)
                        .sel(x.mul(inv), x)
                        .store(&mut pa[ck + i..ck + i + 8]);
                    i += 8;
                }
                let z = V8::<S>::zero().mul(inv);
                if (0.0 * r).to_bits() != 0 {
                    while i < n {
                        rows_in::<S>(i, k + 1, n)
                            .sel(z, V8::zero())
                            .store(&mut pa[ck + i..ck + i + 8]);
                        i += 8;
                    }
                }
                if k + 1 == n || c + 1 == jb {
                    continue;
                }
                let r0 = 8 * ((k + 1) / 8);
                blocks.clear();
                let mut i = r0;
                while i < end {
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
            Ok(end)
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
                // per column, the rows [top, bot) outside which its bits are zero, except that rows bot..n hold one
                // pattern, a zero of either sign, where the flag is set (the scaling's 0 x 1 / pivot): kept as a hull
                // through the interchanges and updates, which skip what cannot change a bit
                let mut ext: Vec<(usize, usize, bool)> = (0..n)
                    .map(|j| {
                        let c = &a[j * ld..(j + 1) * ld];
                        let (t, b) = nonzero_rows(c, c);
                        (t, b, false)
                    })
                    .collect();
                // the packed multipliers, kept across the panels: every block is written in full before it is read
                let mut pk_buf: Vec<f64> = Vec::new();
                let mut j0 = 0;
                while j0 < n {
                    let jb = NB.min(n - j0);
                    let je = j0 + jb;
                    let (left, rest) = a.split_at_mut(j0 * ld);
                    let (pan, right) = rest.split_at_mut(jb * ld);
                    let pe = ext[j0..je]
                        .iter()
                        .fold(je.next_multiple_of(8), |m, e| m.max(e.1))
                        .min(ld);
                    let pe = panel_getf2_f64::<S>(n, ld, j0, jb, pan, &mut perm, pe)?;
                    for (c, e) in ext[j0..je].iter_mut().enumerate() {
                        let z = (0.0 * (1.0 / pan[c * ld + j0 + c])).to_bits() != 0;
                        *e = (e.0.min(j0), e.1.max(pe), z && pe < n);
                    }
                    let pv = &perm[j0..je];
                    for (ch, e) in left.chunks_mut(ld).zip(&mut ext[..j0]) {
                        swap_rows_f64(ch, e, j0, pv);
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
                    let nrb = pe.saturating_sub(je).div_ceil(8);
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
                    // the rows the updates may write
                    let live = rows.first().map_or((ld, 0), |f| (f.0, rows[rows.len() - 1].0 + 8));
                    // the trailing columns up to the last one with bits on the panel's rows or its interchanges
                    let rmax = pv.iter().fold(je, |m, &p| m.max(p + 1));
                    let ncols = ext[je..n]
                        .iter()
                        .rposition(|e| e.0 < rmax && j0 < e.1)
                        .map_or(0, |j| j + 1);
                    let task = |(ch, ex): F64Cols| {
                        S::vectorize(
                            #[inline(always)]
                            || {
                                let w = ch.len() / ld;
                                let mut nt = vec![0.0f64; w * jb];
                                let mut cols: Vec<usize> = Vec::with_capacity(w);
                                let mut nto: Vec<usize> = Vec::with_capacity(w);
                                for j in 0..w {
                                    let h = &mut ch[j * ld..(j + 1) * ld];
                                    let e = &mut ex[j];
                                    swap_rows_f64(h, e, j0, pv);
                                    if !(e.0 < je && j0 < e.1) || h[j0..je].iter().all(|&x| x == 0.0) {
                                        continue;
                                    }
                                    (e.0, e.1) = (e.0.min(j0), e.1.max(je));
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
                                        if !super::ddlu::hull_control::on() {
                                            (e.0, e.1) = (e.0.min(live.0), e.1.max(live.1));
                                        }
                                    }
                                }
                                if !rows.is_empty() {
                                    gemm_f64::<S>(jb, ch, &cols, &nto, &nt, &rows, pk);
                                }
                            },
                        )
                    };
                    // only the chunks with a column whose bits reach the panel's rows or its interchanges: the task
                    // leaves the others as they are
                    let busy: Vec<F64Cols> = right[..ncols * ld]
                        .chunks_mut(CW * ld)
                        .zip(ext[je..je + ncols].chunks_mut(CW))
                        .filter(|(_, ex)| ex.iter().any(|e| e.0 < rmax && j0 < e.1))
                        .collect();
                    if par && busy.len() * CW * (pe - j0) > 16384 {
                        busy.into_par_iter().for_each(task);
                    } else {
                        busy.into_iter().for_each(task);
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
                panel_getf2_f64::<S>(nr, ld, j0, jb, pan, perm, ld)?;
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
