//! Dense double-double LU with partial pivoting, unblocked and blocked, its solves and Gram matrices.

use super::{
    add_dd_lanes, axpy8, axpy_rows, choose_pivot, dd_axpy, fma_rows, rows_in, sel_dv, sign_ln_det, to_dd_lanes,
};
use crate::dd::DD;
use crate::dv::{self, DV};
use crate::qd::QD;
use crate::simd::{self, Kernel, Simd};
use crate::v8::V8;
use rayon::prelude::*;
#[derive(Clone)]
pub struct DDLu {
    pub n: usize,
    pub ld: usize,
    pub hi: Vec<f64>,
    pub lo: Vec<f64>,
    pub perm: Vec<usize>,
}

/// Skip whole groups of zeros before finding the exact ends of a factor column.
fn column_range(h: &[f64], l: &[f64], k: usize) -> (usize, usize) {
    let n = h.len();
    if h[0] != 0.0 && h[n - 1] != 0.0 {
        return (0, n);
    }
    let empty = |(hi, lo): &(&[f64; 8], &[f64; 8])| {
        let mut bits = 0;
        for i in 0..8 {
            bits |= hi[i].to_bits() | lo[i].to_bits();
        }
        // Ignore only the sign bit so both signs of zero count as empty.
        bits << 1 == 0
    };
    let start = h
        .as_chunks::<8>()
        .0
        .iter()
        .zip(l.as_chunks::<8>().0)
        .take_while(empty)
        .count()
        * 8;
    let end = n - h
        .as_rchunks::<8>()
        .1
        .iter()
        .zip(l.as_rchunks::<8>().1)
        .rev()
        .take_while(empty)
        .count()
        * 8;
    let nz = |i: &usize| h[*i] != 0.0 || l[*i] != 0.0;
    let first = (start..end).find(nz).unwrap_or(k);
    let last = (start..end).rev().find(nz).map_or(k + 1, |i| i + 1);
    (first, last)
}

/// Blocked LU: matrices at least this large take `factor_blocked`; NB: panel width; CW: columns per parallel task;
/// NC: columns per register tile.
pub const BLOCKED_MIN: usize = 96;
pub(super) const NB: usize = 32;
pub(super) const CW: usize = 8;
pub(super) const NC: usize = 4;
pub(super) const TR: usize = 2;

/// a chunk of trailing columns (hi, lo) and their row hulls
type DdCols<'a> = ((&'a mut [f64], &'a mut [f64]), &'a mut [(usize, usize)]);

/// Deliberate breakage of the row hulls of the blocked LUs (`DDLu::factor`, `DDLu::factor_f64`), for the controls of
/// their tests: the trailing updates leave the hulls as they were, so that later interchanges and updates of the rows
/// they wrote are skipped. Selected for the current thread, which runs the whole factorization only when par is false.
pub mod hull_control {
    #[cfg(feature = "mutate")]
    thread_local!(static ON: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });

    /// break the hulls in the current thread (or mend them)
    #[cfg(feature = "mutate")]
    pub fn set(on: bool) {
        ON.with(|m| m.set(on));
    }

    /// whether the hulls are broken in the current thread
    #[cfg(feature = "mutate")]
    #[inline]
    pub(crate) fn on() -> bool {
        ON.with(|m| m.get())
    }

    /// whether the hulls are broken: never, without the feature `mutate`
    #[cfg(not(feature = "mutate"))]
    #[inline(always)]
    pub(crate) fn on() -> bool {
        false
    }
}

/// The rows [top, bot) of a column (hi / lo, a multiple of 8 long) outside which both parts' bits are zero, in 8-row
/// blocks; (len, 0) when every bit is zero.
pub(super) fn nonzero_rows(h: &[f64], l: &[f64]) -> (usize, usize) {
    let nz = |b: usize| {
        h[8 * b..8 * b + 8]
            .iter()
            .zip(&l[8 * b..8 * b + 8])
            .fold(0u64, |a, (x, y)| a | x.to_bits() | y.to_bits())
            != 0
    };
    let nb = h.len() / 8;
    match (0..nb).find(|&b| nz(b)) {
        Some(t) => (8 * t, 8 * (t..nb).rev().find(|&b| nz(b)).unwrap() + 8),
        None => (h.len(), 0),
    }
}

/// Whether the interchange of rows k < p moves bits in a column whose bits are zero above row e.0 and, from row e.1 on,
/// zero too where tail_zero (else one other pattern): is_bg(r, below) tells whether row r of the hull holds the pattern
/// of the rows above it (below false) or below it, and is read only when exactly one of the rows lies in the hull.
#[inline(always)]
pub(super) fn swap_moves(
    e: (usize, usize),
    tail_zero: bool,
    k: usize,
    p: usize,
    is_bg: impl Fn(usize, bool) -> bool,
) -> bool {
    let (ka, kb, pa, pb) = (k < e.0, k >= e.1, p < e.0, p >= e.1);
    if (ka && pa) || (kb && pb) {
        return false;
    }
    if ka && pb {
        return !tail_zero;
    }
    if !ka && !kb && !pa && !pb {
        return true;
    }
    // one row in the hull: the other holds its region's pattern
    if ka {
        !is_bg(p, false)
    } else {
        !is_bg(k, true)
    }
}

/// the row interchanges of one panel on a column whose bits are zero outside the rows e: those that move bits, e grown
/// to cover the rows they write
#[inline(always)]
fn swap_rows(h: &mut [f64], l: &mut [f64], e: &mut (usize, usize), j0: usize, pv: &[usize]) {
    for (c, &p) in pv.iter().enumerate() {
        let k = j0 + c;
        if p != k && swap_moves(*e, true, k, p, |r, _| h[r].to_bits() == 0 && l[r].to_bits() == 0) {
            h.swap(k, p);
            l.swap(k, p);
            e.0 = e.0.min(k);
            e.1 = e.1.max(p + 1);
        }
    }
}

/// getf2 on the panel columns j0..j0+jb (slices ph / pl hold just those columns, leading dimension ld): pivot search,
/// row swaps within the panel, scaling, and updates of the later panel columns, as `factor_unblocked` does them,
/// except that updates which cannot change a value are skipped: 8-row blocks whose multipliers are all exactly zero,
/// and columns whose pivot-row entry is exactly zero (a - 0 t and a - l 0 return a; at most the sign of a zero differs).
#[allow(clippy::too_many_arguments)]
fn panel_getf2<S: Simd>(
    n: usize,
    ld: usize,
    j0: usize,
    jb: usize,
    ph: &mut [f64],
    pl: &mut [f64],
    perm: &mut [usize],
    end: usize,
    ctl: DdLuControl,
) -> Result<(), String> {
    S::vectorize(
        #[inline(always)]
        move || {
            // rows from end on are zero bits in every panel column: the search, scaling and updates stop there
            let ne = n.min(end);
            let mut mh = vec![0.0f64; ld];
            let mut ml = vec![0.0f64; ld];
            let mut blocks: Vec<usize> = Vec::with_capacity(ld / 8);
            for c in 0..jb {
                let k = j0 + c;
                let ck = c * ld;
                let (p, best) = choose_pivot::<S>(&ph[ck..ck + ld], k, ne, ctl == DdLuControl::NoPivot);
                if best == 0.0 || !best.is_finite() {
                    return Err(format!("singular or non-finite pivot at column {k} ({best})"));
                }
                perm[k] = p;
                if p != k {
                    for j in 0..jb {
                        ph.swap(j * ld + k, j * ld + p);
                        pl.swap(j * ld + k, j * ld + p);
                    }
                }
                let inv = DD::ONE
                    / DD {
                        hi: ph[ck + k],
                        lo: pl[ck + k],
                    };
                // the multipliers, 8 rows at a time; zero entries are left as they are
                let iv = DV::<S>::splat(inv);
                let z = V8::<S>::zero();
                let mut i = 8 * ((k + 1) / 8);
                while i < ne {
                    let (h, l) = (&mut ph[ck + i..ck + i + 8], &mut pl[ck + i..ck + i + 8]);
                    let x = DV::load(h, l);
                    let m = rows_in::<S>(i, k + 1, n).and(x.hi.eq(z).and(x.lo.eq(z)).not());
                    sel_dv(m, x * iv, x).store(h, l);
                    i += 8;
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
                        if r > k && r < n {
                            mh[r] = ph[ck + r];
                            ml[r] = pl[ck + r];
                        } else {
                            mh[r] = 0.0;
                            ml[r] = 0.0;
                        }
                        nz |= mh[r] != 0.0 || ml[r] != 0.0;
                    }
                    if nz {
                        blocks.push(i);
                    }
                    i += 8;
                }
                if blocks.is_empty() {
                    continue;
                }
                let (_, rh) = ph.split_at_mut((c + 1) * ld);
                let (_, rl) = pl.split_at_mut((c + 1) * ld);
                let w = jb - c - 1;
                for (ch, cl) in rh[..w * ld].chunks_mut(ld).zip(rl[..w * ld].chunks_mut(ld)) {
                    if ch[k] == 0.0 && cl[k] == 0.0 {
                        continue;
                    }
                    let nt = DV::<S>::splat(DD { hi: -ch[k], lo: -cl[k] });
                    for &i in &blocks {
                        let a = DV::load(&ch[i..i + 8], &cl[i..i + 8]);
                        let l = DV::load(&mh[i..i + 8], &ml[i..i + 8]);
                        axpy8(a, l, nt).store(&mut ch[i..i + 8], &mut cl[i..i + 8]);
                    }
                }
            }
            Ok(())
        },
    )
}

/// The trailing update of one panel on the given columns (offsets into ch / cl, leading dimension ld) and 8-row blocks
/// (each a row offset and its offset into ph / pl): entry -= l_ik u_kj for the panel's k in order, with TR row blocks x
/// NC columns in registers. nto[j]: offset of column j's -u values (jb each) in nth / ntl; ph / pl: packed multipliers,
/// [row block][k][lane].
#[allow(clippy::too_many_arguments)]
fn gemm<S: Simd>(
    ld: usize,
    jb: usize,
    ch: &mut [f64],
    cl: &mut [f64],
    cols: &[usize],
    nto: &[usize],
    nth: &[f64],
    ntl: &[f64],
    rows: &[(usize, usize)],
    ph: &[f64],
    pl: &[f64],
) {
    S::vectorize(
        #[inline(always)]
        move || {
            let mut j = 0;
            while j < cols.len() {
                let w = (cols.len() - j).min(NC);
                let mut r = 0;
                while r < rows.len() {
                    let h = (rows.len() - r).min(TR);
                    match (h, w) {
                        (TR, NC) => {
                            tile_rows::<S, TR, NC>(ld, jb, ch, cl, &cols[j..], &nto[j..], nth, ntl, &rows[r..], ph, pl)
                        }
                        (1, NC) => {
                            tile_rows::<S, 1, NC>(ld, jb, ch, cl, &cols[j..], &nto[j..], nth, ntl, &rows[r..], ph, pl)
                        }
                        (TR, _) => {
                            for q in 0..w {
                                tile_rows::<S, TR, 1>(
                                    ld,
                                    jb,
                                    ch,
                                    cl,
                                    &cols[j + q..],
                                    &nto[j + q..],
                                    nth,
                                    ntl,
                                    &rows[r..],
                                    ph,
                                    pl,
                                )
                            }
                        }
                        _ => {
                            for q in 0..w {
                                tile_rows::<S, 1, 1>(
                                    ld,
                                    jb,
                                    ch,
                                    cl,
                                    &cols[j + q..],
                                    &nto[j + q..],
                                    nth,
                                    ntl,
                                    &rows[r..],
                                    ph,
                                    pl,
                                )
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

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn tile_rows<S: Simd, const R: usize, const W: usize>(
    ld: usize,
    jb: usize,
    ch: &mut [f64],
    cl: &mut [f64],
    cols: &[usize],
    nto: &[usize],
    nth: &[f64],
    ntl: &[f64],
    rows: &[(usize, usize)],
    ph: &[f64],
    pl: &[f64],
) {
    let _ = ld;
    let mut acc = [[DV::<S>::zero(); W]; R];
    for r in 0..R {
        let i = rows[r].0;
        for q in 0..W {
            let o = cols[q] + i;
            acc[r][q] = DV::load(&ch[o..o + 8], &cl[o..o + 8]);
        }
    }
    for c in 0..jb {
        let mut l = [DV::zero(); R];
        for r in 0..R {
            let pb = rows[r].1 + c * 8;
            l[r] = DV::load(&ph[pb..pb + 8], &pl[pb..pb + 8]);
        }
        for q in 0..W {
            let nt = DV::splat(DD {
                hi: nth[nto[q] + c],
                lo: ntl[nto[q] + c],
            });
            for r in 0..R {
                acc[r][q] = axpy8(acc[r][q], l[r], nt);
            }
        }
    }
    for r in 0..R {
        let i = rows[r].0;
        for q in 0..W {
            let o = cols[q] + i;
            acc[r][q].store(&mut ch[o..o + 8], &mut cl[o..o + 8]);
        }
    }
}

/// Deliberate breakage of `DDLu::factor_control`, for the controls of its tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DdLuControl {
    None,
    /// no row interchanges: the pivot of every column is its diagonal entry
    NoPivot,
}

impl DDLu {
    /// Factor the n x n matrix given column-major with leading dimension ld (ld % 8 == 0, padding rows zero).
    /// par: work in parallel (rayon's current pool). Large matrices take the blocked path (`factor_blocked`), which
    /// gives the unblocked one's factors, equal as numbers (the signs of zeros may differ).
    pub fn factor(n: usize, ld: usize, hi: Vec<f64>, lo: Vec<f64>, par: bool) -> Result<DDLu, String> {
        Self::factor_control(n, ld, hi, lo, par, DdLuControl::None)
    }

    /// `factor` with a control (`DdLuControl`; None is `factor`), on the same path
    pub fn factor_control(
        n: usize,
        ld: usize,
        hi: Vec<f64>,
        lo: Vec<f64>,
        par: bool,
        ctl: DdLuControl,
    ) -> Result<DDLu, String> {
        if n >= BLOCKED_MIN {
            simd::dispatch(FactorBlocked {
                n,
                ld,
                hi,
                lo,
                par,
                ctl,
            })
        } else {
            simd::dispatch(FactorUnblocked {
                n,
                ld,
                hi,
                lo,
                par,
                ctl,
            })
        }
    }

    /// LAPACK getf2 order: for each column k, pivot, scale, and update all trailing columns (in parallel if par).
    pub fn factor_unblocked(n: usize, ld: usize, hi: Vec<f64>, lo: Vec<f64>, par: bool) -> Result<DDLu, String> {
        let ctl = DdLuControl::None;
        simd::dispatch(FactorUnblocked {
            n,
            ld,
            hi,
            lo,
            par,
            ctl,
        })
    }

    pub(crate) fn factor_unblocked_on<S: Simd>(
        n: usize,
        ld: usize,
        mut hi: Vec<f64>,
        mut lo: Vec<f64>,
        par: bool,
        ctl: DdLuControl,
    ) -> Result<DDLu, String> {
        S::vectorize(
            #[inline(always)]
            move || {
                assert!(ld.is_multiple_of(8) && ld >= n && hi.len() >= ld * n && lo.len() >= ld * n);
                let mut perm = vec![0usize; n];
                let mut mh = vec![0.0f64; ld];
                let mut ml = vec![0.0f64; ld];
                for k in 0..n {
                    let ck = k * ld;
                    let (p, best) = choose_pivot::<S>(&hi[ck..ck + ld], k, n, ctl == DdLuControl::NoPivot);
                    if best == 0.0 || !best.is_finite() {
                        return Err(format!("singular or non-finite pivot at column {k} ({best})"));
                    }
                    perm[k] = p;
                    if p != k {
                        for j in 0..n {
                            hi.swap(j * ld + k, j * ld + p);
                            lo.swap(j * ld + k, j * ld + p);
                        }
                    }
                    let inv = DD::ONE
                        / DD {
                            hi: hi[ck + k],
                            lo: lo[ck + k],
                        };
                    let iv = DV::<S>::splat(inv);
                    let mut i = 8 * ((k + 1) / 8);
                    while i < n {
                        let (h, l) = (&mut hi[ck + i..ck + i + 8], &mut lo[ck + i..ck + i + 8]);
                        let x = DV::load(h, l);
                        sel_dv(rows_in::<S>(i, k + 1, n), x * iv, x).store(h, l);
                        i += 8;
                    }
                    if k + 1 == n {
                        break;
                    }
                    let r0 = 8 * ((k + 1) / 8);
                    for i in r0..ld {
                        if i > k && i < n {
                            mh[i] = hi[ck + i];
                            ml[i] = lo[ck + i];
                        } else {
                            mh[i] = 0.0;
                            ml[i] = 0.0;
                        }
                    }
                    let (_, rh) = hi.split_at_mut((k + 1) * ld);
                    let (_, rl) = lo.split_at_mut((k + 1) * ld);
                    let ncols = n - k - 1;
                    let upd = |(ch, cl): (&mut [f64], &mut [f64])| {
                        S::vectorize(
                            #[inline(always)]
                            || {
                                let nt = DV::<S>::splat(DD { hi: -ch[k], lo: -cl[k] });
                                let mut i = r0;
                                while i < ld {
                                    let a = DV::load(&ch[i..i + 8], &cl[i..i + 8]);
                                    let l = DV::load(&mh[i..i + 8], &ml[i..i + 8]);
                                    axpy8(a, l, nt).store(&mut ch[i..i + 8], &mut cl[i..i + 8]);
                                    i += 8;
                                }
                            },
                        )
                    };
                    if par && ncols * (ld - r0) > 32768 {
                        rh[..ncols * ld]
                            .par_chunks_mut(ld)
                            .zip(rl[..ncols * ld].par_chunks_mut(ld))
                            .for_each(upd);
                    } else {
                        rh[..ncols * ld]
                            .chunks_mut(ld)
                            .zip(rl[..ncols * ld].chunks_mut(ld))
                            .for_each(upd);
                    }
                }
                Ok(DDLu { n, ld, hi, lo, perm })
            },
        )
    }

    /// Blocked right-looking LU (panel width NB) that applies to every entry the operations of `factor_unblocked`, in
    /// the same order, except those that cannot change a value: updates with an exactly zero multiplier block (8 rows)
    /// or an exactly zero pivot-row entry (a - 0 t and a - l 0 return a; at most the sign of a zero differs). The
    /// factors and pivots are therefore identical in value to getf2's (bitwise apart from the signs of zeros), and the
    /// zero blocks of the multiple-shooting Jacobian cost nothing. Per panel of columns j0..je:
    ///  1. the panel is factored as in getf2 (pivot search, row swaps and updates restricted to the panel);
    ///  2. every column left of the panel gets the panel's row swaps, in order;
    ///  3. every column right of the panel gets the swaps, then the panel's updates k = j0, j0 + 1, ... in order:
    ///     rows above je one k at a time (a unit-lower triangular solve), rows below je on register tiles with the
    ///     k loop innermost, so each entry is loaded and stored once per panel instead of once per k (getf2 sweeps the
    ///     whole trailing matrix through memory for every k).
    ///
    /// Step 3 runs in parallel over chunks of CW columns when par.
    pub fn factor_blocked(n: usize, ld: usize, hi: Vec<f64>, lo: Vec<f64>, par: bool) -> Result<DDLu, String> {
        let ctl = DdLuControl::None;
        simd::dispatch(FactorBlocked {
            n,
            ld,
            hi,
            lo,
            par,
            ctl,
        })
    }

    pub(crate) fn factor_blocked_on<S: Simd>(
        n: usize,
        ld: usize,
        mut hi: Vec<f64>,
        mut lo: Vec<f64>,
        par: bool,
        ctl: DdLuControl,
    ) -> Result<DDLu, String> {
        S::vectorize(
            #[inline(always)]
            move || {
                assert!(ld.is_multiple_of(8) && ld >= n && hi.len() >= ld * n && lo.len() >= ld * n);
                let mut perm = vec![0usize; n];
                // per column, the rows outside which both parts' bits are zero (`nonzero_rows`), kept as a hull
                // through the swaps and updates: a swap of two zeros, or the update of a column zero on the
                // panel's rows, changes nothing and is skipped
                let mut ext: Vec<(usize, usize)> = (0..n)
                    .map(|j| nonzero_rows(&hi[j * ld..(j + 1) * ld], &lo[j * ld..(j + 1) * ld]))
                    .collect();
                // the packed multipliers, kept across the panels: every block is written in full before it is read
                let (mut ph_buf, mut pl_buf) = (Vec::new(), Vec::new());
                let mut j0 = 0;
                while j0 < n {
                    let jb = NB.min(n - j0);
                    let je = j0 + jb;
                    let (left_h, rest_h) = hi.split_at_mut(j0 * ld);
                    let (left_l, rest_l) = lo.split_at_mut(j0 * ld);
                    let (pan_h, right_h) = rest_h.split_at_mut(jb * ld);
                    let (pan_l, right_l) = rest_l.split_at_mut(jb * ld);
                    // rows from pe on are zero bits in every panel column
                    let pe = ext[j0..je]
                        .iter()
                        .fold(je.next_multiple_of(8), |m, e| m.max(e.1))
                        .min(ld);
                    panel_getf2::<S>(n, ld, j0, jb, pan_h, pan_l, &mut perm, pe, ctl)?;
                    for e in &mut ext[j0..je] {
                        *e = (e.0.min(j0), e.1.max(pe));
                    }
                    let pv = &perm[j0..je];
                    // 2. swaps left of the panel
                    for ((ch, cl), e) in left_h.chunks_mut(ld).zip(left_l.chunks_mut(ld)).zip(&mut ext[..j0]) {
                        swap_rows(ch, cl, e, j0, pv);
                    }
                    if je == n {
                        break;
                    }
                    // 3. multipliers: rows j0..je for the triangular part (zero for rows <= k, as getf2's mh), rows je..ld
                    //    packed as [row block][k][lane] for the tiles (zero for padding rows >= n)
                    let pan_h: &[f64] = pan_h;
                    let pan_l: &[f64] = pan_l;
                    let mut th = vec![0.0f64; jb * jb];
                    let mut tl = vec![0.0f64; jb * jb];
                    for c in 0..jb {
                        for i in j0 + c + 1..je.min(n) {
                            th[c * jb + i - j0] = pan_h[c * ld + i];
                            tl[c * jb + i - j0] = pan_l[c * ld + i];
                        }
                    }
                    let nrb = pe.saturating_sub(je).div_ceil(8);
                    if ph_buf.len() < nrb * jb * 8 {
                        ph_buf.resize(nrb * jb * 8, 0.0);
                        pl_buf.resize(nrb * jb * 8, 0.0);
                    }
                    let (ph, pl) = (&mut ph_buf[..nrb * jb * 8], &mut pl_buf[..nrb * jb * 8]);
                    // row blocks with a nonzero multiplier: (row offset, packed offset)
                    let mut rows: Vec<(usize, usize)> = Vec::with_capacity(nrb);
                    for rb in 0..nrb {
                        let mut nz = false;
                        for c in 0..jb {
                            for r in 0..8 {
                                let i = je + rb * 8 + r;
                                let (x, y) = if i < n {
                                    (pan_h[c * ld + i], pan_l[c * ld + i])
                                } else {
                                    (0.0, 0.0)
                                };
                                ph[(rb * jb + c) * 8 + r] = x;
                                pl[(rb * jb + c) * 8 + r] = y;
                                nz |= x != 0.0 || y != 0.0;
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
                    let task = |((ch, cl), ex): DdCols| {
                        S::vectorize(
                            #[inline(always)]
                            || {
                                let w = ch.len() / ld;
                                // nth / ntl: -(entry (j0 + c, column j)) as read at step k = j0 + c (as getf2 reads it)
                                let mut nth = vec![0.0f64; w * jb];
                                let mut ntl = vec![0.0f64; w * jb];
                                let mut cols: Vec<usize> = Vec::with_capacity(w);
                                let mut nto: Vec<usize> = Vec::with_capacity(w);
                                for j in 0..w {
                                    let (h, l) = (&mut ch[j * ld..(j + 1) * ld], &mut cl[j * ld..(j + 1) * ld]);
                                    let e = &mut ex[j];
                                    swap_rows(h, l, e, j0, pv);
                                    // a column that is zero on the panel's rows stays zero there (U12 = 0) and gets no update
                                    if !(e.0 < je && j0 < e.1)
                                        || h[j0..je].iter().all(|&x| x == 0.0) && l[j0..je].iter().all(|&x| x == 0.0)
                                    {
                                        continue;
                                    }
                                    *e = (e.0.min(j0), e.1.max(je));
                                    for c in 0..jb {
                                        let k = j0 + c;
                                        let (a, b) = (-h[k], -l[k]);
                                        nth[j * jb + c] = a;
                                        ntl[j * jb + c] = b;
                                        if a == 0.0 && b == 0.0 {
                                            continue;
                                        }
                                        let nt = DV::<S>::splat(DD { hi: a, lo: b });
                                        let mut i = 8 * ((k + 1) / 8);
                                        while i < je {
                                            let x = DV::load(&h[i..i + 8], &l[i..i + 8]);
                                            let m = DV::load(
                                                &th[c * jb + i - j0..c * jb + i - j0 + 8],
                                                &tl[c * jb + i - j0..c * jb + i - j0 + 8],
                                            );
                                            axpy8(x, m, nt).store(&mut h[i..i + 8], &mut l[i..i + 8]);
                                            i += 8;
                                        }
                                    }
                                    if nth[j * jb..(j + 1) * jb].iter().any(|&x| x != 0.0)
                                        || ntl[j * jb..(j + 1) * jb].iter().any(|&x| x != 0.0)
                                    {
                                        cols.push(j * ld);
                                        nto.push(j * jb);
                                        if !hull_control::on() {
                                            *e = (e.0.min(live.0), e.1.max(live.1));
                                        }
                                    }
                                }
                                if !rows.is_empty() {
                                    gemm::<S>(ld, jb, ch, cl, &cols, &nto, &nth, &ntl, &rows, ph, pl);
                                }
                            },
                        )
                    };
                    // only the chunks with a column whose bits reach the panel's rows or its interchanges: the task
                    // leaves the others as they are
                    let busy: Vec<DdCols> = right_h[..ncols * ld]
                        .chunks_mut(CW * ld)
                        .zip(right_l[..ncols * ld].chunks_mut(CW * ld))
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
                Ok(DDLu { n, ld, hi, lo, perm })
            },
        )
    }

    /// Solve A x = b (transpose: A^T x = b) for nrhs right-hand sides at once, b row-major (nrhs, n) as (hi, lo),
    /// in place. Eight right-hand sides share each lane vector, and the groups of eight run in parallel when par.
    /// Each lane does exactly the operations of `solve` / `solve_t`, so every row of the result is bitwise the
    /// single right-hand-side solve.
    pub fn solve_many(&self, bh: &mut [f64], bl: &mut [f64], nrhs: usize, transpose: bool, par: bool) {
        simd::dispatch(SolveMany {
            lu: self,
            bh,
            bl,
            nrhs,
            transpose,
            par,
        })
    }

    pub(super) fn solve_many_on<S: Simd>(
        &self,
        bh: &mut [f64],
        bl: &mut [f64],
        nrhs: usize,
        transpose: bool,
        par: bool,
    ) {
        let rg = self.col_ranges();
        super::solve_groups::<S>(self.n, bh, bl, nrhs, par, transpose, |v| {
            if transpose {
                self.solve_t_dv(v, &rg);
            } else {
                self.solve_dv(v, &rg);
            }
        });
    }

    /// For each column of the factors, the first and one past the last row holding a nonzero entry. Entries outside
    /// are exact zeros, whose updates (a - 0 t = a) the lane solves skip; the rest run in the scalar solves' order.
    fn col_ranges(&self) -> Vec<(usize, usize)> {
        (0..self.n)
            .map(|k| {
                let (h, l) = (
                    &self.hi[k * self.ld..k * self.ld + self.n],
                    &self.lo[k * self.ld..k * self.ld + self.n],
                );
                column_range(h, l, k)
            })
            .collect()
    }

    /// `solve` lane by lane (padding lanes hold zeros and stay zero).
    fn solve_dv<S: Simd>(&self, b: &mut [DV<S>], rg: &[(usize, usize)]) {
        S::vectorize(
            #[inline(always)]
            move || {
                let n = self.n;
                for k in 0..n {
                    let p = self.perm[k];
                    if p != k {
                        b.swap(k, p);
                    }
                }
                for k in 0..n {
                    let nt = -b[k];
                    // the lanes whose -y_k has a nonzero leading part; the scalar solve skips the others
                    let live = nt.hi.ne(V8::zero());
                    if live.bits() == 0 {
                        continue;
                    }
                    let all = live.bits() == 0xff;
                    let col = k * self.ld;
                    for i in (k + 1).max(rg[k].0)..rg[k].1.max(k + 1) {
                        let u = axpy8(
                            b[i],
                            DV::splat(DD {
                                hi: self.hi[col + i],
                                lo: self.lo[col + i],
                            }),
                            nt,
                        );
                        b[i] = if all { u } else { sel_dv(live, u, b[i]) };
                    }
                }
                for k in (0..n).rev() {
                    let q = b[k] / DV::splat(self.at(k, k));
                    b[k] = q;
                    let nt = -q;
                    let col = k * self.ld;
                    for i in rg[k].0.min(k)..rg[k].1.min(k) {
                        b[i] = axpy8(
                            b[i],
                            DV::splat(DD {
                                hi: self.hi[col + i],
                                lo: self.lo[col + i],
                            }),
                            nt,
                        );
                    }
                }
            },
        )
    }

    /// Negated `solve_t` lane by lane. `solve_groups` restores the signs during unpacking.
    fn solve_t_dv<S: Simd>(&self, b: &mut [DV<S>], rg: &[(usize, usize)]) {
        S::vectorize(
            #[inline(always)]
            move || {
                let n = self.n;
                for k in 0..n {
                    let col = k * self.ld;
                    let mut acc = b[k];
                    for i in rg[k].0.min(k)..rg[k].1.min(k) {
                        acc = axpy8(
                            acc,
                            DV::splat(DD {
                                hi: self.hi[col + i],
                                lo: self.lo[col + i],
                            }),
                            b[i],
                        );
                    }
                    b[k] = -(acc / DV::splat(self.at(k, k)));
                }
                for k in (0..n).rev() {
                    let col = k * self.ld;
                    let mut acc = -b[k];
                    for i in (k + 1).max(rg[k].0)..rg[k].1.max(k + 1) {
                        acc = axpy8(
                            acc,
                            DV::splat(DD {
                                hi: self.hi[col + i],
                                lo: self.lo[col + i],
                            }),
                            b[i],
                        );
                    }
                    b[k] = -acc;
                }
                for k in (0..n).rev() {
                    let p = self.perm[k];
                    if p != k {
                        b.swap(k, p);
                    }
                }
            },
        )
    }

    #[inline(always)]
    pub(super) fn at(&self, i: usize, j: usize) -> DD {
        DD {
            hi: self.hi[j * self.ld + i],
            lo: self.lo[j * self.ld + i],
        }
    }

    /// Solve A x = b in place (b: n values): the row swaps, L y = b column by column (skipping columns whose y_k is
    /// zero), then U x = y, each column's update of the rows below (or above) 8 rows at a time on the backend
    /// `simd::dispatch` picks, every entry with the operations and order of the scalar loops.
    pub fn solve(&self, b: &mut [DD]) {
        simd::dispatch(Solve { lu: self, b })
    }

    pub(crate) fn solve_on<S: Simd>(&self, b: &mut [DD]) {
        S::vectorize(
            #[inline(always)]
            move || {
                let (n, ld) = (self.n, self.ld);
                assert!(b.len() >= n);
                for k in 0..n {
                    let p = self.perm[k];
                    if p != k {
                        b.swap(k, p);
                    }
                }
                let (mut bh, mut bl) = (vec![0.0f64; ld], vec![0.0f64; ld]);
                for i in 0..n {
                    bh[i] = b[i].hi;
                    bl[i] = b[i].lo;
                }
                for k in 0..n {
                    let nt = -DD { hi: bh[k], lo: bl[k] };
                    if nt.hi == 0.0 {
                        continue;
                    }
                    let col = k * ld..(k + 1) * ld;
                    axpy_rows::<S>(
                        &mut bh,
                        &mut bl,
                        &self.hi[col.clone()],
                        Some(&self.lo[col]),
                        k + 1,
                        n,
                        nt,
                    );
                }
                for k in (0..n).rev() {
                    let q = DD { hi: bh[k], lo: bl[k] } / self.at(k, k);
                    (bh[k], bl[k]) = (q.hi, q.lo);
                    let col = k * ld..(k + 1) * ld;
                    axpy_rows::<S>(&mut bh, &mut bl, &self.hi[col.clone()], Some(&self.lo[col]), 0, k, -q);
                }
                for i in 0..n {
                    b[i] = DD { hi: bh[i], lo: bl[i] };
                }
            },
        )
    }

    /// x with A x = b to quad-double accuracy, by iterative refinement with the residual in quad-double (Moler, J.
    /// ACM 14 (1967) 316, doi:10.1145/321386.321394). This is the LU of A or of a double-double approximation of
    /// it (A rounded, or A at a nearby point); `resid(x, r)` writes r = b - A x in quad-double for the caller's own
    /// A and b. x starts as the solve of b rounded to double-double, and each of the `steps` steps adds the solve of
    /// r rounded to double-double, the sum in quad-double: with the LU of A to double-double each step multiplies
    /// the error by about cond(A) 2^-104, so two steps reach quad-double where cond(A) is below about 10^10.
    /// The conversions and sums run 8 entries at a time on `QV` lanes (`QV::to_dv`, `QV + QV`), bitwise the scalar
    /// `QD::to_dd` and `QD + QD`.
    pub fn solve_refine_qd(&self, b: &[QD], steps: usize, resid: impl FnMut(&[QD], &mut [QD])) -> Vec<QD> {
        simd::dispatch(RefineQd {
            lu: self,
            b,
            steps,
            resid,
        })
    }

    pub(super) fn solve_refine_qd_on<S: Simd>(
        &self,
        b: &[QD],
        steps: usize,
        mut resid: impl FnMut(&[QD], &mut [QD]),
    ) -> Vec<QD> {
        S::vectorize(
            #[inline(always)]
            move || {
                let n = self.n;
                assert_eq!(b.len(), n, "solve_refine_qd: b must have n entries");
                let mut d = vec![DD::ZERO; n];
                to_dd_lanes::<S>(b, &mut d);
                self.solve_on::<S>(&mut d);
                let mut x: Vec<QD> = d.iter().map(|&v| QD::from_dd(v)).collect();
                let mut r = vec![QD::ZERO; n];
                for _ in 0..steps {
                    resid(&x, &mut r);
                    to_dd_lanes::<S>(&r, &mut d);
                    self.solve_on::<S>(&mut d);
                    add_dd_lanes::<S>(&mut x, &d);
                }
                x
            },
        )
    }

    /// Solve A^T y = b in place. With P A = L U (P the recorded row swaps): U^T w = b, L^T v = w, y = P^T v.
    pub fn solve_t(&self, b: &mut [DD]) {
        let n = self.n;
        super::solve_upper_t(&mut b[..n], |i, j| self.at(i, j));
        for k in (0..n).rev() {
            let mut acc = b[k];
            for i in k + 1..n {
                acc = dd_axpy(acc, self.at(i, k), -b[i]);
            }
            b[k] = acc;
        }
        for k in (0..n).rev() {
            let p = self.perm[k];
            if p != k {
                b.swap(k, p);
            }
        }
    }

    /// Solve A x = b in plain f64 with the hi parts of the factors (an f64 LU of A, accurate to about one ulp of its
    /// entries), for the f64 lanes of the mixed-precision Jacobian.
    pub fn solve_hi(&self, b: &mut [f64]) {
        simd::dispatch(SolveHi { lu: self, b })
    }

    pub(super) fn solve_hi_on<S: Simd>(&self, b: &mut [f64]) {
        S::vectorize(
            #[inline(always)]
            move || {
                let (n, ld) = (self.n, self.ld);
                assert!(b.len() >= n);
                for k in 0..n {
                    let p = self.perm[k];
                    if p != k {
                        b.swap(k, p);
                    }
                }
                let mut v = vec![0.0f64; ld];
                v[..n].copy_from_slice(&b[..n]);
                for k in 0..n {
                    let nt = -v[k];
                    if nt == 0.0 {
                        continue;
                    }
                    fma_rows::<S>(&mut v, &self.hi[k * ld..(k + 1) * ld], k + 1, n, nt);
                }
                for k in (0..n).rev() {
                    v[k] /= self.hi[k * ld + k];
                    let nt = -v[k];
                    fma_rows::<S>(&mut v, &self.hi[k * ld..(k + 1) * ld], 0, k, nt);
                }
                b[..n].copy_from_slice(&v[..n]);
            },
        )
    }

    /// (sign, ln|det|) of the factored matrix: product of the pivots u_kk, sign flipped per row interchange. Each
    /// pivot is rounded to f64 (hi + lo), and ln|det| is the f64 sum of their ln|u_kk|, each the double-double
    /// logarithm rounded once (the same bits on every platform).
    pub fn logdet(&self) -> (f64, f64) {
        sign_ln_det(&self.perm, |k| {
            let u = self.at(k, k);
            u.hi + u.lo
        })
    }

    /// min and max |u_kk| (hi parts)
    pub fn pivot_range(&self) -> (f64, f64) {
        let mut lo = f64::INFINITY;
        let mut hi = 0.0f64;
        for k in 0..self.n {
            let v = self.hi[k * self.ld + k].abs();
            lo = lo.min(v);
            hi = hi.max(v);
        }
        (lo, hi)
    }
}

/// `lu_rect_f64` in double-double: the first `np` columns of an `nr` x `ncol` matrix given as its high parts `hi` and
/// low parts `lo` (column-major, leading dimension `ld`, a multiple of 8, rows `nr..ld` zero), factored in place with
/// partial pivoting, the Schur complement left in the rows `np..nr` of the columns `np..ncol`. The panels, pivot
/// search, skipped zero blocks and register tiles are those of `DDLu::factor_blocked`; the triangular update within a
/// panel runs row by row, so that `np` need not be a multiple of 8. With `nr = ncol = np` the pivots are
/// `DDLu::factor_blocked`'s and the factors agree with its to rounding (within 1e-28 on the tests' matrices).
#[allow(clippy::too_many_arguments)]
pub fn lu_rect_dd(
    nr: usize,
    ncol: usize,
    np: usize,
    ld: usize,
    hi: &mut [f64],
    lo: &mut [f64],
    perm: &mut [usize],
    par: bool,
) -> Result<(), String> {
    simd::dispatch(LuRectDd {
        nr,
        ncol,
        np,
        ld,
        hi,
        lo,
        perm,
        par,
    })
}

#[allow(clippy::too_many_arguments)]
fn lu_rect_dd_on<S: Simd>(
    nr: usize,
    ncol: usize,
    np: usize,
    ld: usize,
    hi: &mut [f64],
    lo: &mut [f64],
    perm: &mut [usize],
    par: bool,
) -> Result<(), String> {
    S::vectorize(
        #[inline(always)]
        move || {
            assert!(
                ld.is_multiple_of(8)
                    && ld >= nr
                    && np <= nr
                    && np <= ncol
                    && hi.len() >= ld * ncol
                    && lo.len() >= ld * ncol
                    && perm.len() >= np
            );
            let mut j0 = 0;
            while j0 < np {
                let jb = NB.min(np - j0);
                let je = j0 + jb;
                let (left_h, rest_h) = hi.split_at_mut(j0 * ld);
                let (left_l, rest_l) = lo.split_at_mut(j0 * ld);
                let (pan_h, right_h) = rest_h.split_at_mut(jb * ld);
                let (pan_l, right_l) = rest_l.split_at_mut(jb * ld);
                panel_getf2::<S>(nr, ld, j0, jb, pan_h, pan_l, perm, ld, DdLuControl::None)?;
                let pv = &perm[j0..je];
                for (ch, cl) in left_h.chunks_mut(ld).zip(left_l.chunks_mut(ld)) {
                    for (c, &p) in pv.iter().enumerate() {
                        if p != j0 + c {
                            ch.swap(j0 + c, p);
                            cl.swap(j0 + c, p);
                        }
                    }
                }
                if je == ncol {
                    break;
                }
                let pan_h: &[f64] = pan_h;
                let pan_l: &[f64] = pan_l;
                // the multipliers packed by 8-row blocks from the aligned row r0 below je for the tiles (zero for rows
                // < je, which the row-by-row update takes from the panel, and for rows >= nr)
                let r0 = 8 * (je / 8);
                let nrb = (ld - r0) / 8;
                let mut ph = vec![0.0f64; nrb * jb * 8];
                let mut pl = vec![0.0f64; nrb * jb * 8];
                let mut rows: Vec<(usize, usize)> = Vec::with_capacity(nrb);
                for rb in 0..nrb {
                    let mut nz = false;
                    for c in 0..jb {
                        for r in 0..8 {
                            let i = r0 + rb * 8 + r;
                            if i >= je && i < nr {
                                let (x, y) = (pan_h[c * ld + i], pan_l[c * ld + i]);
                                ph[(rb * jb + c) * 8 + r] = x;
                                pl[(rb * jb + c) * 8 + r] = y;
                                nz |= x != 0.0 || y != 0.0;
                            }
                        }
                    }
                    if nz {
                        rows.push((r0 + rb * 8, rb * jb * 8));
                    }
                }
                let ncr = ncol - je;
                let task = |(ch, cl): (&mut [f64], &mut [f64])| {
                    S::vectorize(
                        #[inline(always)]
                        || {
                            let w = ch.len() / ld;
                            let mut nth = vec![0.0f64; w * jb];
                            let mut ntl = vec![0.0f64; w * jb];
                            let mut cols: Vec<usize> = Vec::with_capacity(w);
                            let mut nto: Vec<usize> = Vec::with_capacity(w);
                            for j in 0..w {
                                let (h, l) = (&mut ch[j * ld..(j + 1) * ld], &mut cl[j * ld..(j + 1) * ld]);
                                for (c, &p) in pv.iter().enumerate() {
                                    if p != j0 + c {
                                        h.swap(j0 + c, p);
                                        l.swap(j0 + c, p);
                                    }
                                }
                                if h[j0..je].iter().all(|&x| x == 0.0) && l[j0..je].iter().all(|&x| x == 0.0) {
                                    continue;
                                }
                                for c in 0..jb {
                                    let k = j0 + c;
                                    let (a, b) = (-h[k], -l[k]);
                                    nth[j * jb + c] = a;
                                    ntl[j * jb + c] = b;
                                    if a == 0.0 && b == 0.0 {
                                        continue;
                                    }
                                    let nt = DD { hi: a, lo: b };
                                    for i in k + 1..je {
                                        let m = DD {
                                            hi: pan_h[c * ld + i],
                                            lo: pan_l[c * ld + i],
                                        };
                                        let v = dd_axpy(DD { hi: h[i], lo: l[i] }, m, nt);
                                        (h[i], l[i]) = (v.hi, v.lo);
                                    }
                                }
                                if nth[j * jb..(j + 1) * jb].iter().any(|&x| x != 0.0)
                                    || ntl[j * jb..(j + 1) * jb].iter().any(|&x| x != 0.0)
                                {
                                    cols.push(j * ld);
                                    nto.push(j * jb);
                                }
                            }
                            if !rows.is_empty() {
                                gemm::<S>(ld, jb, ch, cl, &cols, &nto, &nth, &ntl, &rows, &ph, &pl);
                            }
                        },
                    )
                };
                let (rh, rl) = (&mut right_h[..ncr * ld], &mut right_l[..ncr * ld]);
                if par && ncr * (ld - j0) > 16384 {
                    rh.par_chunks_mut(CW * ld)
                        .zip(rl.par_chunks_mut(CW * ld))
                        .for_each(task);
                } else {
                    rh.chunks_mut(CW * ld).zip(rl.chunks_mut(CW * ld)).for_each(task);
                }
                j0 = je;
            }
            Ok(())
        },
    )
}

/// One bit per eight rows, including padding as in the dense dot product.
fn gram_masks(n: usize, ld: usize, hi: &[f64], lo: &[f64]) -> Vec<u64> {
    // Sample columns to avoid indexing dense inputs. A missed zero block only costs speed.
    if ld == 0
        || (0..n)
            .step_by((n / 8).max(1))
            .all(|c| (0..ld).step_by(8).all(|i| hi[c * ld + i] != 0.0))
    {
        return Vec::new();
    }
    let words = ld.div_ceil(512);
    let mut masks = vec![0u64; n * words];
    let mut used = 0;
    for (c, mask) in masks.chunks_exact_mut(words).enumerate() {
        for i in (0..ld).step_by(8) {
            let start = c * ld + i;
            let occupied = |part: &[f64]| part[start..start + 8].iter().any(|&x| x != 0.0);
            if occupied(hi) || occupied(lo) {
                mask[i / 512] |= 1 << ((i / 8) % 64);
                used += 1;
            }
        }
    }
    // Zero products leave finite sums unchanged. Parts up to 1e100 leave room for more
    // than usize::MAX products without overflow.
    if used > n * ld / 16 || !hi.iter().chain(lo).all(|x| x.abs() <= 1e100) {
        return Vec::new();
    }
    masks
}

/// Walk the shared blocks in ascending order so each lane keeps its summation order.
fn shared_offsets<'a>(left: &'a [u64], right: &'a [u64]) -> impl Iterator<Item = usize> + 'a {
    left.iter().zip(right).enumerate().flat_map(|(word, (&x, &y))| {
        let mut bits = x & y;
        std::iter::from_fn(move || {
            if bits == 0 {
                return None;
            }
            let row = word * 512 + bits.trailing_zeros() as usize * 8;
            bits &= bits - 1;
            Some(row)
        })
    })
}

/// Gram matrix G = J^T J and g = J^T b for a column-major J (n x n, leading dimension ld): G column-major with
/// leading dimension ld (only what LU needs; G is symmetric and filled completely).
pub fn gram(n: usize, ld: usize, jh: &[f64], jl: &[f64], bh: &[f64], bl: &[f64]) -> (Vec<f64>, Vec<f64>, Vec<DD>) {
    simd::dispatch(Gram { n, ld, jh, jl, bh, bl })
}

pub(super) fn gram_on<S: Simd>(
    n: usize,
    ld: usize,
    jh: &[f64],
    jl: &[f64],
    bh: &[f64],
    bl: &[f64],
) -> (Vec<f64>, Vec<f64>, Vec<DD>) {
    fn dots<S: Simd, const K: usize>(
        a: usize,
        ld: usize,
        jh: &[f64],
        jl: &[f64],
        yh: &[f64],
        yl: &[f64],
        offsets: impl Iterator<Item = usize>,
    ) -> [DD; K] {
        S::vectorize(
            #[inline(always)]
            || {
                let mut acc = [dv::DDotAcc::<S>::zero(); K];
                for i in offsets {
                    let y = DV::load(&yh[i..i + 8], &yl[i..i + 8]);
                    for (j, sum) in acc.iter_mut().enumerate() {
                        let off = (a + j) * ld + i;
                        let x = DV::load(&jh[off..off + 8], &jl[off..off + 8]);
                        *sum = sum.add_prod(x, y);
                    }
                }
                acc.map(|sum| {
                    let v = sum.finish();
                    let (h, l) = (v.hi.to_array(), v.lo.to_array());
                    let mut s = DD::ZERO;
                    for k in 0..8 {
                        s = s + DD { hi: h[k], lo: l[k] };
                    }
                    s
                })
            },
        )
    }
    let mut gh = vec![0.0; ld * n];
    let mut gl = vec![0.0; ld * n];
    let masks = gram_masks(n, ld, jh, jl);
    let words = ld.div_ceil(512);
    let mask = |c: usize| &masks[c * words..(c + 1) * words];
    // Give each task one output column, then mirror its upper triangle after the tasks finish.
    gh.par_chunks_mut(ld.max(1))
        .zip(gl.par_chunks_mut(ld.max(1)))
        .enumerate()
        .for_each(|(c, (h, l))| {
            let (ch, cl) = (&jh[c * ld..(c + 1) * ld], &jl[c * ld..(c + 1) * ld]);
            if !masks.is_empty() {
                for r in 0..=c {
                    let [v] = dots::<S, 1>(r, ld, jh, jl, ch, cl, shared_offsets(mask(r), mask(c)));
                    (h[r], l[r]) = (v.hi, v.lo);
                }
                return;
            }
            let blocks = || (0..ld).step_by(8);
            // Share each load of column c between two independent sums.
            // On M5, the extra accumulator pays off for short columns but slows long ones.
            let paired = if ld <= 512 { (c + 1) & !1 } else { 0 };
            for r in (0..paired).step_by(2) {
                let [x, y] = dots::<S, 2>(r, ld, jh, jl, ch, cl, blocks());
                (h[r], l[r]) = (x.hi, x.lo);
                (h[r + 1], l[r + 1]) = (y.hi, y.lo);
            }
            for r in paired..=c {
                let [v] = dots::<S, 1>(r, ld, jh, jl, ch, cl, blocks());
                (h[r], l[r]) = (v.hi, v.lo);
            }
        });
    // Limit the number of destination columns touched before writing their next entries.
    for start in (0..n).step_by(32) {
        for c in start + 1..n {
            for r in start..c.min(start + 32) {
                gh[r * ld + c] = gh[c * ld + r];
                gl[r * ld + c] = gl[c * ld + r];
            }
        }
    }
    let mut bpad_h = vec![0.0; ld];
    let mut bpad_l = vec![0.0; ld];
    bpad_h[..n].copy_from_slice(&bh[..n]);
    bpad_l[..n].copy_from_slice(&bl[..n]);
    let g: Vec<DD> = (0..n)
        .into_par_iter()
        .map(|c| dots::<S, 1>(c, ld, jh, jl, &bpad_h, &bpad_l, (0..ld).step_by(8))[0])
        .collect();
    (gh, gl, g)
}

struct FactorUnblocked {
    n: usize,
    ld: usize,
    hi: Vec<f64>,
    lo: Vec<f64>,
    par: bool,
    ctl: DdLuControl,
}

impl Kernel for FactorUnblocked {
    type Output = Result<DDLu, String>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        DDLu::factor_unblocked_on::<S>(self.n, self.ld, self.hi, self.lo, self.par, self.ctl)
    }
}

struct FactorBlocked {
    n: usize,
    ld: usize,
    hi: Vec<f64>,
    lo: Vec<f64>,
    par: bool,
    ctl: DdLuControl,
}

impl Kernel for FactorBlocked {
    type Output = Result<DDLu, String>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        DDLu::factor_blocked_on::<S>(self.n, self.ld, self.hi, self.lo, self.par, self.ctl)
    }
}

struct LuRectDd<'a> {
    nr: usize,
    ncol: usize,
    np: usize,
    ld: usize,
    hi: &'a mut [f64],
    lo: &'a mut [f64],
    perm: &'a mut [usize],
    par: bool,
}

impl Kernel for LuRectDd<'_> {
    type Output = Result<(), String>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        lu_rect_dd_on::<S>(
            self.nr, self.ncol, self.np, self.ld, self.hi, self.lo, self.perm, self.par,
        )
    }
}

struct SolveMany<'a> {
    lu: &'a DDLu,
    bh: &'a mut [f64],
    bl: &'a mut [f64],
    nrhs: usize,
    transpose: bool,
    par: bool,
}

impl Kernel for SolveMany<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        self.lu
            .solve_many_on::<S>(self.bh, self.bl, self.nrhs, self.transpose, self.par)
    }
}

struct Solve<'a> {
    lu: &'a DDLu,
    b: &'a mut [DD],
}

impl Kernel for Solve<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        self.lu.solve_on::<S>(self.b)
    }
}

struct RefineQd<'a, F> {
    lu: &'a DDLu,
    b: &'a [QD],
    steps: usize,
    resid: F,
}

impl<F: FnMut(&[QD], &mut [QD])> Kernel for RefineQd<'_, F> {
    type Output = Vec<QD>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Vec<QD> {
        self.lu.solve_refine_qd_on::<S>(self.b, self.steps, self.resid)
    }
}

struct SolveHi<'a> {
    lu: &'a DDLu,
    b: &'a mut [f64],
}

impl Kernel for SolveHi<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        self.lu.solve_hi_on::<S>(self.b)
    }
}

struct Gram<'a> {
    n: usize,
    ld: usize,
    jh: &'a [f64],
    jl: &'a [f64],
    bh: &'a [f64],
    bl: &'a [f64],
}

impl Kernel for Gram<'_> {
    type Output = (Vec<f64>, Vec<f64>, Vec<DD>);
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        gram_on::<S>(self.n, self.ld, self.jh, self.jl, self.bh, self.bl)
    }
}

#[test]
fn column_range_matches_scalar_scan() {
    for n in 1..=33 {
        let k = n / 2;
        for r in 0..n {
            for x in [0.0, -0.0, f64::from_bits(1), -1.0, f64::INFINITY, f64::NAN] {
                let mut h = vec![-0.0; n];
                let mut l = vec![0.0; n];
                l[r] = x;
                for i in 0..=n {
                    if i < n {
                        h[i] = 1.0;
                    }
                    let nz = |j: &usize| h[*j] != 0.0 || l[*j] != 0.0;
                    let a = (0..n).find(nz).unwrap_or(k);
                    let b = (0..n).rev().find(nz).map_or(k + 1, |j| j + 1);
                    assert_eq!(column_range(&h, &l, k), (a, b));
                    if i < n {
                        h[i] = -0.0;
                    }
                }
            }
        }
    }
    // Dropping the low part must change the bounds.
    let mut lo = [0.0; 17];
    lo[0] = f64::from_bits(1);
    assert_ne!(
        column_range(&[0.0; 17], &lo, 8),
        column_range(&[0.0; 17], &[0.0; 17], 8)
    );
}

#[test]
fn gram_shared_offsets_span_mask_words() {
    let (n, ld) = (8, 1040);
    let mut h = vec![0.0; n * ld];
    let mut l = h.clone();
    for row in [0, 511, 512, 712, 1039] {
        h[row] = 1.0;
    }
    for row in [5, 504, 519, 900, 1032] {
        h[ld + row] = -0.0;
        l[ld + row] = 1e-18;
    }
    let common = |low: &[f64]| {
        let m = gram_masks(n, ld, &h, low);
        shared_offsets(&m[..3], &m[3..6]).collect::<Vec<_>>()
    };
    assert_eq!(common(&l), [0, 504, 512, 1032]);
    // Removing the low-only entry drops the first block of the second word.
    l[ld + 519] = 0.0;
    assert_eq!(common(&l), [0, 504, 1032]);
}
