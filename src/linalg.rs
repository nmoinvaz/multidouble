//! Dense double-double LU with partial pivoting (LAPACK getf2 order), column-major with the leading dimension padded to
//! a multiple of 8 so the trailing update runs on 8-row lane vectors, columns updated in parallel (rayon) for large
//! matrices; the same factorization blocked in plain f64 (LAPACK's right-looking getrf) for mixed-precision use, solves
//! and transpose solves in double-double with either set of factors, solves refined to quad-double
//! (`DDLu::solve_refine_qd`), Gram matrices, and the same unblocked LU in quad-double (`QDLu`, its solves refinable in
//! octo-double by `QDLu::solve_refined`) and octo-double (`ODLu`) for systems too ill-conditioned for the precision
//! below, octo-double solves by a quad-double LU refined in octo-double (`ODMixedLu`). Also the f64 LU of a block of
//! columns (`lu_rect_f64`) and of a staircase system (`StaircaseLu`), the sign and log-determinant of a real matrix in
//! double-double and quad-double (`DDLu::logdet`, `QDLu::logdet`), the log-determinant and pivots of a complex
//! double-double matrix (`clu_logdet`, `clu_pivots`), and the LU of a complex double-double block upper Hessenberg
//! matrix with dense borders (`HessenbergCLu`).
use crate::dd::{two_prod, two_sum, DD};
use crate::dv::{self, DV};
use crate::qd::QD;
use crate::qv::QV;
use crate::simd::Simd;
use crate::v8::{M8, V8};

#[cfg(test)]
mod bench;
mod clu;
#[cfg(test)]
mod clu_pivot_tests;
mod ddlu;
mod f64lu;
mod hessclu;
#[cfg(test)]
mod od_lu_tests;
mod odlu;
mod qdlu;
mod staircase;
#[cfg(test)]
mod tests;

pub use clu::{clu_logdet, clu_logdet_control, clu_pivots, clu_pivots_control, CluControl, CluPivots};
pub use ddlu::{gram, hull_control, lu_rect_dd, DDLu, DdLuControl, BLOCKED_MIN};
pub use f64lu::lu_rect_f64;
pub use hessclu::{HessenbergCLu, HessenbergControl};
pub use odlu::{ODLu, ODMixedLu, OdLuControl, OdMixed, OdMixedControl, OD_BLOCKED_MIN, OD_REFINE_STEPS};
pub(crate) use qdlu::SME_MIN_N;
pub use qdlu::{QDLu, QdLuControl, QdRefineControl, QdRefined, QD_BLOCKED_MIN, QD_REFINE_STEPS};
pub use staircase::{ColumnGroup, StaircaseControl, StaircaseLu};

#[inline(always)]
pub fn ld_for(n: usize) -> usize {
    n.div_ceil(8) * 8
}

/// Pack, solve and write back disjoint groups of eight right-hand sides. Each task reuses one buffer.
fn solve_groups<S: Simd>(
    n: usize,
    bh: &mut [f64],
    bl: &mut [f64],
    nrhs: usize,
    par: bool,
    negated: bool,
    solve: impl Fn(&mut [DV<S>]) + Sync,
) {
    use rayon::prelude::*;

    let len = n.checked_mul(nrhs).expect("right-hand sides too large");
    let (bh, bl) = (&mut bh[..len], &mut bl[..len]);
    if len == 0 {
        return;
    }
    let group = |v: &mut Vec<DV<S>>, (hi, lo): (&mut [f64], &mut [f64])| {
        S::vectorize(
            #[inline(always)]
            || {
                let live = hi.len() / n;
                v.resize(n, DV::zero());
                let mut h = [0.0; 8];
                let mut l = [0.0; 8];
                for (i, vi) in v.iter_mut().enumerate() {
                    for r in 0..live {
                        h[r] = hi[r * n + i];
                        l[r] = lo[r * n + i];
                    }
                    *vi = DV {
                        hi: V8::from_array(h),
                        lo: V8::from_array(l),
                    };
                }
                solve(v);
                // Transpose solves keep solved rows negated for the remaining updates.
                for (i, &vi) in v.iter().enumerate() {
                    let vi = if negated { -vi } else { vi };
                    let (h, l) = (vi.hi.to_array(), vi.lo.to_array());
                    for r in 0..live {
                        hi[r * n + i] = h[r];
                        lo[r * n + i] = l[r];
                    }
                }
            },
        );
    };
    let size = nrhs.min(8) * n;
    if par && nrhs > 8 {
        bh.par_chunks_mut(size)
            .zip(bl.par_chunks_mut(size))
            .for_each_init(Vec::new, group);
    } else {
        let mut v = Vec::new();
        for pair in bh.chunks_mut(size).zip(bl.chunks_mut(size)) {
            group(&mut v, pair);
        }
    }
}

/// a - l t on 8 rows (l, a lane vectors; t scalar), as one DD product added with an error-free sum
#[inline(always)]
fn axpy8<S: Simd>(a: DV<S>, l: DV<S>, nt: DV<S>) -> DV<S> {
    let (p, pe) = dv::two_prod(l.hi, nt.hi);
    let pe = l.hi.fma(nt.lo, pe);
    let pe = l.lo.fma(nt.hi, pe);
    let (s, t) = dv::two_sum(a.hi, p);
    let e = a.lo.add(t.add(pe));
    let (h, lo) = dv::two_sum(s, e);
    DV { hi: h, lo }
}

/// a + l t in double-double, as the LU's updates and solves form it: one double-double product (the hi x hi product
/// exact, the cross terms by FMA, lo x lo dropped) added to a with an error-free sum. Public for code that works on
/// these factors itself (a block LU's solves) and must round as the solves here do.
#[inline(always)]
pub fn dd_axpy(a: DD, l: DD, nt: DD) -> DD {
    let (p, pe) = two_prod(l.hi, nt.hi);
    let pe = l.hi.mul_add(nt.lo, pe);
    let pe = l.lo.mul_add(nt.hi, pe);
    let (s, t) = two_sum(a.hi, p);
    let e = a.lo + (t + pe);
    let (h, lo) = two_sum(s, e);
    DD { hi: h, lo }
}

// Share each solved value across independent columns without changing the row order of any sum.
const TRANSPOSE_COLS: usize = 8;

#[inline(always)]
fn subtract_cols<const W: usize>(out: &mut [DD; W], x: &[DD], at: impl Fn(usize, usize) -> DD) {
    let mut acc = *out;
    for (i, &xi) in x.iter().enumerate() {
        let nt = -xi;
        for (j, a) in acc.iter_mut().enumerate() {
            *a = dd_axpy(*a, at(i, j), nt);
        }
    }
    *out = acc;
}

// Solve U^T x = b. Only the terms inside each diagonal block need the new values from that block.
fn solve_upper_t(b: &mut [DD], at: impl Fn(usize, usize) -> DD) {
    for k in (0..b.len()).step_by(TRANSPOSE_COLS) {
        let (prefix, block) = b.split_at_mut(k);
        let start = if let Some(out) = block.first_chunk_mut::<TRANSPOSE_COLS>() {
            subtract_cols(out, prefix, |i, j| at(i, k + j));
            k
        } else {
            0
        };
        for j in k..(k + TRANSPOSE_COLS).min(b.len()) {
            let mut acc = b[j];
            for i in start..j {
                acc = dd_axpy(acc, at(i, j), -b[i]);
            }
            b[j] = acc / at(j, j);
        }
    }
}

/// the lanes of rows i0..i0 + 8 that lie in lo..hi
#[inline(always)]
fn rows_in<S: Simd>(i0: usize, lo: usize, hi: usize) -> M8<S> {
    let idx = V8::<S>::from_array(std::array::from_fn(|r| (i0 + r) as f64));
    idx.ge(V8::splat(lo as f64)).and(V8::splat(hi as f64).gt(idx))
}

/// u where m is set, a elsewhere
#[inline(always)]
fn sel_dv<S: Simd>(m: M8<S>, u: DV<S>, a: DV<S>) -> DV<S> {
    DV {
        hi: m.sel(u.hi, a.hi),
        lo: m.sel(u.lo, a.lo),
    }
}

/// b[i] = dd_axpy(b[i], l[i], nt) for i in lo..hi, eight rows at a time with a scalar tail; other rows are untouched
/// (bitwise the scalar loop). l's low parts are ll, or zero when None.
#[inline(always)]
pub(crate) fn axpy_rows<S: Simd>(
    bh: &mut [f64],
    bl: &mut [f64],
    lh: &[f64],
    ll: Option<&[f64]>,
    lo: usize,
    hi: usize,
    nt: DD,
) {
    let t = DV::<S>::splat(nt);
    let (bh, bl, lh) = (&mut bh[lo..hi], &mut bl[lo..hi], &lh[lo..hi]);
    let ll = ll.map(|x| &x[lo..hi]);
    let full = bh.len() / 8 * 8;
    for i in (0..full).step_by(8) {
        let a = DV::load(&bh[i..], &bl[i..]);
        let l = DV {
            hi: V8::load(&lh[i..]),
            lo: ll.map_or(V8::zero(), |x| V8::load(&x[i..])),
        };
        axpy8(a, l, t).store(&mut bh[i..], &mut bl[i..]);
    }
    for i in full..bh.len() {
        let a = DD { hi: bh[i], lo: bl[i] };
        let l = DD {
            hi: lh[i],
            lo: ll.map_or(0.0, |x| x[i]),
        };
        let v = dd_axpy(a, l, nt);
        (bh[i], bl[i]) = (v.hi, v.lo);
    }
}

/// b[i] = l[i] t + b[i] (one rounding, as `f64::mul_add`) for i in lo..hi, as `axpy_rows` in f64
#[inline(always)]
fn fma_rows<S: Simd>(b: &mut [f64], l: &[f64], lo: usize, hi: usize, t: f64) {
    let tv = V8::<S>::splat(t);
    let (dst, tail) = b[lo..hi].as_chunks_mut::<8>();
    let (src, rest) = l[lo..hi].as_chunks::<8>();
    for (out, col) in dst.iter_mut().zip(src) {
        V8::load(col).fma(tv, V8::load(out)).store(out);
    }
    for (out, &x) in tail.iter_mut().zip(rest) {
        *out = x.mul_add(t, *out);
    }
}

/// The pivot of column col (rows k..n, col holding n rounded up to 8): the first row with the largest |col[i]| and
/// that value, as the scalar search `if |col[i]| > best` from best = |col[k]| finds them: a NaN never wins, and a NaN
/// at row k leaves k with best NaN. 8 rows at a time, each lane keeping its first maximum; then the largest value
/// over the lanes, at the smallest row.
#[inline(always)]
fn pivot_search<S: Simd>(col: &[f64], k: usize, n: usize) -> (usize, f64) {
    let a = col[k].abs();
    if a.is_nan() {
        return (k, a);
    }
    let none = V8::<S>::splat(-1.0);
    let (mut best, mut at) = (none, V8::<S>::splat(k as f64));
    let mut i = 8 * (k / 8);
    // the row numbers of the block, as f64 (exact), stepped by 8
    let mut idx = V8::<S>::from_array(std::array::from_fn(|r| (i + r) as f64));
    let (step, kv, nv) = (V8::<S>::splat(8.0), V8::<S>::splat(k as f64), V8::<S>::splat(n as f64));
    while i < n {
        let x = V8::load(&col[i..i + 8]).abs();
        let v = if i >= k && i + 8 <= n {
            x
        } else {
            idx.ge(kv).and(nv.gt(idx)).sel(x, none)
        };
        let up = v.gt(best);
        best = up.sel(v, best);
        at = up.sel(idx, at);
        idx = idx.add(step);
        i += 8;
    }
    let (b, x) = (best.to_array(), at.to_array());
    let (mut p, mut m) = (usize::MAX, -1.0f64);
    for r in 0..8 {
        if b[r] > m || (b[r] == m && (x[r] as usize) < p) {
            m = b[r];
            p = x[r] as usize;
        }
    }
    (p, m)
}

/// The pivot of column col as `pivot_search` finds it, or row k itself when no_pivot (the controls' breakage
/// `DdLuControl::NoPivot` and `QdLuControl::NoPivot`)
#[inline(always)]
fn choose_pivot<S: Simd>(col: &[f64], k: usize, n: usize, no_pivot: bool) -> (usize, f64) {
    if no_pivot {
        (k, col[k].abs())
    } else {
        pivot_search::<S>(col, k, n)
    }
}

/// ln x of an f64 as the double-double logarithm rounded once to f64: the same bits on every platform, which the
/// platform's libm `ln` does not give. NaN for a negative x, -inf for zero.
fn ln_f64(x: f64) -> f64 {
    crate::explog::ln_of_f64(x)
}

/// (sign, ln|det|) of P A = L U from its pivots u_kk rounded to f64 (`u(k)`) and its row interchanges: the sign of
/// their product, flipped once per interchange, and the f64 sum of ln|u_kk| for k = 0, 1, ..., n - 1 in turn, each
/// from `ln_f64`. The rule of `DDLu::logdet` and `QDLu::logdet`.
fn sign_ln_det(perm: &[usize], u: impl Fn(usize) -> f64) -> (f64, f64) {
    let mut sign = 1.0f64;
    let mut la = 0.0f64;
    for (k, &p) in perm.iter().enumerate() {
        let v = u(k);
        if v < 0.0 {
            sign = -sign;
        }
        la += ln_f64(v.abs());
        if p != k {
            sign = -sign;
        }
    }
    (sign, la)
}

/// d[i] = q[i].to_dd(), 8 entries at a time (`QV::to_dv`), the remainder scalar
#[inline(always)]
fn to_dd_lanes<S: Simd>(q: &[QD], d: &mut [DD]) {
    let full = q.len() / 8 * 8;
    for i in (0..full).step_by(8) {
        let v = QV::<S>::from_lanes(q[i..i + 8].try_into().unwrap()).to_dv();
        let (h, l) = (v.hi.to_array(), v.lo.to_array());
        for r in 0..8 {
            d[i + r] = DD { hi: h[r], lo: l[r] };
        }
    }
    for i in full..q.len() {
        d[i] = q[i].to_dd();
    }
}

/// x[i] = x[i] + QD::from_dd(d[i]), 8 entries at a time (`QV + QV`), the remainder scalar
#[inline(always)]
fn add_dd_lanes<S: Simd>(x: &mut [QD], d: &[DD]) {
    let full = x.len() / 8 * 8;
    for i in (0..full).step_by(8) {
        let dv = DV::<S> {
            hi: V8::from_array(std::array::from_fn(|r| d[i + r].hi)),
            lo: V8::from_array(std::array::from_fn(|r| d[i + r].lo)),
        };
        let s = QV::<S>::from_lanes(x[i..i + 8].try_into().unwrap()) + QV::from_dv(dv);
        x[i..i + 8].copy_from_slice(&s.lanes());
    }
    for i in full..x.len() {
        x[i] = x[i] + QD::from_dd(d[i]);
    }
}
