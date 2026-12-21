//! Dense quad-double LU.

use super::{choose_pivot, rows_in, sign_ln_det};
use crate::od::OD;
use crate::ov::{ODotAcc, OV};
use crate::qd::QD;
use crate::qv::{QDotAcc, QV};
use crate::simd::{self, Kernel, Simd};
use crate::v8::{M8, V8};
use rayon::prelude::*;
/// Quad-double LU: matrices at least this large take `QDLu::factor_blocked`.
pub const QD_BLOCKED_MIN: usize = 32;

/// The panel width of `QDLu::factor_blocked` at order n: 16 columns below n = 208, which leaves fewer updates to
/// quad-double and more to the trailing products, and the products' largest inner dimension from there
fn qd_panel(n: usize) -> usize {
    if n < 208 {
        16
    } else {
        crate::ozaki::KMAX
    }
}

/// The blocked quad- and octo-double LUs of at least this order form their trailing sums by SME's outer products
/// where the CPU has them (`crate::sme`). On Apple M5 smaller orders gain at most 5%, and those below 128 lose
/// about 1%.
pub(crate) const SME_MIN_N: usize = 256;

/// Deliberate breakage of `QDLu::factor_control`, for the controls of its accuracy tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QdLuControl {
    None,
    /// every trailing update rounded to double-double (its two lower parts dropped)
    UpdateDd,
    /// no row interchanges: the pivot of every column is its diagonal entry
    NoPivot,
    /// the blocked path's trailing products with the CRT's last residue zeroed
    DropModulus,
    /// the blocked path's trailing products kept on the entries flagged for the quad-double updates
    NoFallback,
}

/// Dense quad-double LU with partial pivoting, column-major with the leading dimension a multiple of 8 and each entry's
/// four parts in four arrays, so that the multipliers and the updates run on 8-row `QV` lanes; the trailing columns are
/// updated in parallel (rayon) for large matrices. Orders below `QD_BLOCKED_MIN` take LAPACK's getf2 order (as
/// `DDLu::factor_unblocked`), larger ones the blocked order (`QDLu::factor_blocked`), whose trailing products are
/// formed by Ozaki scheme II in f64.
/// For systems whose condition number nears 2^104, where a double-double solve has no correct digit: a solve's error
/// is about cond(A) 2^-209 (backward stability of partial pivoting; Higham, Accuracy and Stability of Numerical
/// Algorithms, 2nd ed., SIAM 2002, ch. 9). An update with an exactly zero multiplier block (8 rows) or an exactly zero
/// pivot-row entry is skipped (it cannot change a value), so the zero blocks of a sparse matrix cost nothing.
#[derive(Clone)]
pub struct QDLu {
    pub n: usize,
    pub ld: usize,
    /// part q of entry (i, j) of L (unit, below the diagonal) and U (on and above it) at c[q][j * ld + i]
    pub c: [Vec<f64>; 4],
    pub perm: Vec<usize>,
}

/// one column's four parts, as the parallel update zips them
type Cols4<'a> = (((&'a mut [f64], &'a mut [f64]), &'a mut [f64]), &'a mut [f64]);

/// the rows [top, bot) of a column of four parts outside which every part's bits are zero, in 8-row blocks; (len, 0)
/// when every bit is zero
fn nonzero_rows4(c: [&[f64]; 4]) -> (usize, usize) {
    let nz = |b: usize| {
        c.iter()
            .any(|p| p[8 * b..8 * b + 8].iter().fold(0u64, |a, x| a | x.to_bits()) != 0)
    };
    let nb = c[0].len() / 8;
    match (0..nb).find(|&b| nz(b)) {
        Some(t) => (8 * t, 8 * (t..nb).rev().find(|&b| nz(b)).unwrap() + 8),
        None => (c[0].len(), 0),
    }
}

/// whether the interchange of rows k < p can change a bit of a column whose bits are zero outside the rows
/// [e.0, e.1), except that rows e.1 on hold one pattern where e.2; if so, e grown to cover both rows
#[inline(always)]
fn swap_needed(e: &mut (usize, usize, bool), k: usize, p: usize) -> bool {
    let inside = |r: usize| e.0 <= r && r < e.1;
    let keep = if e.2 {
        p < e.0 || k >= e.1
    } else {
        !inside(k) && !inside(p)
    };
    if !keep {
        e.0 = e.0.min(k);
        e.1 = e.1.max(p + 1);
    }
    !keep
}

#[inline(always)]
fn load_qv<S: Simd>(c: [&[f64]; 4], i: usize) -> QV<S> {
    QV::load([&c[0][i..i + 8], &c[1][i..i + 8], &c[2][i..i + 8], &c[3][i..i + 8]])
}

#[inline(always)]
fn sel_qv<S: Simd>(m: M8<S>, u: QV<S>, a: QV<S>) -> QV<S> {
    QV {
        c: std::array::from_fn(|q| m.sel(u.c[q], a.c[q])),
    }
}

/// b[i] += l[i] t for i in lo..hi, on the 8-row blocks that meet lo..hi; rows outside keep their value. Blocks of l
/// that are exactly zero are skipped. Every slice holds hi rounded up to 8 rows.
#[inline(always)]
fn qd_axpy_rows<S: Simd>(b: [&mut [f64]; 4], l: [&[f64]; 4], lo: usize, hi: usize, t: QD, ctl: QdLuControl) {
    let tv = QV::<S>::splat(t);
    let [b0, b1, b2, b3] = b;
    let mut i = 8 * (lo / 8);
    while i < hi {
        if l[0][i..i + 8].iter().any(|&v| v != 0.0) {
            let a = QV::<S>::load([&b0[i..i + 8], &b1[i..i + 8], &b2[i..i + 8], &b3[i..i + 8]]);
            let mut r = a + load_qv::<S>(l, i) * tv;
            if ctl == QdLuControl::UpdateDd {
                r = QV::from_dv(r.to_dv());
            }
            let r = sel_qv(rows_in::<S>(i, lo, hi), r, a);
            r.store([
                &mut b0[i..i + 8],
                &mut b1[i..i + 8],
                &mut b2[i..i + 8],
                &mut b3[i..i + 8],
            ]);
        }
        i += 8;
    }
}

impl QDLu {
    /// Factor the n x n matrix given column-major with leading dimension ld (ld % 8 == 0, padding rows zero), part q
    /// of entry (i, j) at c[q][j * ld + i]. par: update the trailing columns in parallel (rayon's current pool). Orders
    /// from `QD_BLOCKED_MIN` up take `factor_blocked`, smaller ones `factor_unblocked`.
    pub fn factor(n: usize, ld: usize, c: [Vec<f64>; 4], par: bool) -> Result<QDLu, String> {
        Self::factor_control(n, ld, c, par, QdLuControl::None)
    }

    /// `factor` with a control (`QdLuControl`; None is `factor`), on the same path
    pub fn factor_control(n: usize, ld: usize, c: [Vec<f64>; 4], par: bool, ctl: QdLuControl) -> Result<QDLu, String> {
        if n >= QD_BLOCKED_MIN {
            simd::dispatch(FactorQdBlocked { n, ld, c, par, ctl })
        } else {
            simd::dispatch(FactorQd { n, ld, c, par, ctl })
        }
    }

    /// LAPACK getf2 order: for each column k, pivot, scale, and update all trailing columns (in parallel if par).
    pub fn factor_unblocked(n: usize, ld: usize, c: [Vec<f64>; 4], par: bool) -> Result<QDLu, String> {
        let ctl = QdLuControl::None;
        simd::dispatch(FactorQd { n, ld, c, par, ctl })
    }

    pub(super) fn factor_on<S: Simd>(
        n: usize,
        ld: usize,
        mut c: [Vec<f64>; 4],
        par: bool,
        ctl: QdLuControl,
    ) -> Result<QDLu, String> {
        S::vectorize(
            #[inline(always)]
            move || {
                assert!(ld.is_multiple_of(8) && ld >= n && c.iter().all(|p| p.len() >= ld * n));
                let mut perm = vec![0usize; n];
                let mut m: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0f64; ld]);
                for k in 0..n {
                    let ck = k * ld;
                    let (p, best) = choose_pivot::<S>(&c[0][ck..ck + ld], k, n, ctl == QdLuControl::NoPivot);
                    if best == 0.0 || !best.is_finite() {
                        return Err(format!("singular or non-finite pivot at column {k} ({best})"));
                    }
                    perm[k] = p;
                    if p != k {
                        for j in 0..n {
                            for part in c.iter_mut() {
                                part.swap(j * ld + k, j * ld + p);
                            }
                        }
                    }
                    let piv = QV::<S>::splat(QD {
                        x: std::array::from_fn(|q| c[q][ck + k]),
                    });
                    // the multipliers l_ik = a_ik / a_kk, rows k + 1..n
                    let mut i = 8 * ((k + 1) / 8);
                    while i < n {
                        let x = load_qv::<S>([&c[0], &c[1], &c[2], &c[3]], ck + i);
                        let y = sel_qv(rows_in::<S>(i, k + 1, n), x / piv, x);
                        let [c0, c1, c2, c3] = &mut c;
                        let o = ck + i;
                        y.store([
                            &mut c0[o..o + 8],
                            &mut c1[o..o + 8],
                            &mut c2[o..o + 8],
                            &mut c3[o..o + 8],
                        ]);
                        i += 8;
                    }
                    if k + 1 == n {
                        break;
                    }
                    let r0 = 8 * ((k + 1) / 8);
                    for q in 0..4 {
                        for i in r0..ld {
                            m[q][i] = if i > k && i < n { c[q][ck + i] } else { 0.0 };
                        }
                    }
                    let ncols = n - k - 1;
                    let [c0, c1, c2, c3] = &mut c;
                    let (r0s, r1s, r2s, r3s) = (
                        &mut c0[(k + 1) * ld..(k + 1 + ncols) * ld],
                        &mut c1[(k + 1) * ld..(k + 1 + ncols) * ld],
                        &mut c2[(k + 1) * ld..(k + 1 + ncols) * ld],
                        &mut c3[(k + 1) * ld..(k + 1 + ncols) * ld],
                    );
                    let ml = [&m[0][..], &m[1][..], &m[2][..], &m[3][..]];
                    let upd = |(((a0, a1), a2), a3): Cols4| {
                        S::vectorize(
                            #[inline(always)]
                            || {
                                if a0[k] == 0.0 {
                                    return;
                                }
                                let nt = -QD {
                                    x: [a0[k], a1[k], a2[k], a3[k]],
                                };
                                qd_axpy_rows::<S>([a0, a1, a2, a3], ml, k + 1, n, nt, ctl);
                            },
                        )
                    };
                    if par && ncols * (ld - r0) > 4096 {
                        r0s.par_chunks_mut(ld)
                            .zip(r1s.par_chunks_mut(ld))
                            .zip(r2s.par_chunks_mut(ld))
                            .zip(r3s.par_chunks_mut(ld))
                            .for_each(upd);
                    } else {
                        // inline, not through upd: a `vectorize` per column costs about a third of the update's time
                        // on AVX2 under runtime dispatch
                        for (((a0, a1), a2), a3) in r0s
                            .chunks_mut(ld)
                            .zip(r1s.chunks_mut(ld))
                            .zip(r2s.chunks_mut(ld))
                            .zip(r3s.chunks_mut(ld))
                        {
                            if a0[k] == 0.0 {
                                continue;
                            }
                            let nt = -QD {
                                x: [a0[k], a1[k], a2[k], a3[k]],
                            };
                            qd_axpy_rows::<S>([a0, a1, a2, a3], ml, k + 1, n, nt, ctl);
                        }
                    }
                }
                Ok(QDLu { n, ld, c, perm })
            },
        )
    }

    /// Blocked LU with partial pivoting (LAPACK getrf's right-looking order), panels of 16 or 32 columns
    /// (`qd_panel`):
    ///  1. the panel is factored as in getf2 (pivot search, row swaps across the matrix, updates of the later panel
    ///     columns);
    ///  2. every column right of the panel gets the panel's updates on the panel's rows, k = j0, j0 + 1, ... in order
    ///     (a unit-lower triangular solve, U12);
    ///  3. the rows below take the trailing product L21 U12 at once, by Ozaki scheme II in f64 (`crate::ozaki`): each
    ///     row of L21 and column of U12 scaled by a power of two to integers below 2^218 (each part rounded), their
    ///     product formed exactly from residues modulo 18 primes, rounded to quad-double and subtracted.
    ///
    /// An entry of the product errs by at most 2^-216 T_ij, T_ij = max_h |l_ih| sum_h |u_hj| + max_h |u_hj| sum_h
    /// |l_ih|, plus a quad-double rounding: a normwise bound, which keeps the partitioned LU backward stable (Demmel
    /// and Higham, Stability of block algorithms with fast level-3 BLAS, ACM TOMS 18, 1992). getf2's at most 32 updates
    /// in quad-double err by about 32 2^-209 S_ij, S_ij = sum_h |l_ih u_hj|. Where T_ij exceeds 2^10 S_ij (rows or
    /// columns whose parts differ widely in scale, where the normwise bound would lose bits against getf2), the entry
    /// takes the panel's updates in quad-double in order instead, so every entry errs by at most about 2^-206 S_ij.
    /// So does an entry that the product, or its subtraction, cancels to exactly zero with S_ij > 0. The product still
    /// drops terms below 2^-218 of a row's scale, so a matrix singular to quad-double precision can give a zero pivot
    /// where getf2's order gives a tiny one (`factor_unblocked` keeps getf2's). Every backend gives the same bits.
    /// Steps 2 and 3 run in parallel over chunks of 8 columns when par. Updates that cannot change a value are
    /// skipped, as in `factor`: zero multipliers, zero pivot-row entries, 8-row blocks of L21 and columns of U12 that
    /// are exactly zero.
    pub fn factor_blocked(n: usize, ld: usize, c: [Vec<f64>; 4], par: bool) -> Result<QDLu, String> {
        let ctl = QdLuControl::None;
        simd::dispatch(FactorQdBlocked { n, ld, c, par, ctl })
    }

    pub(super) fn factor_blocked_on<S: Simd>(
        n: usize,
        ld: usize,
        mut c: [Vec<f64>; 4],
        par: bool,
        ctl: QdLuControl,
    ) -> Result<QDLu, String> {
        use crate::ozaki::Qd;
        let qnb = qd_panel(n);
        const QCW: usize = 8;
        S::vectorize(
            #[inline(always)]
            move || {
                assert!(ld.is_multiple_of(8) && ld >= n && c.iter().all(|p| p.len() >= ld * n));
                let mut perm = vec![0usize; n];
                let mut m: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0f64; ld]);
                // the residues of L21, kept across the panels: every live block's data is written before it is read
                let mut ar_buf: Vec<f64> = Vec::new();
                // per column, the rows [top, bot) outside which its bits are zero, except that rows bot..n hold one
                // pattern where the flag is set (the scaling's 0 / pivot): kept as a hull through the interchanges
                // and updates, which skip what cannot change a bit
                let mut ext: Vec<(usize, usize, bool)> = (0..n)
                    .map(|j| {
                        let (t, b) = nonzero_rows4(std::array::from_fn(|q| &c[q][j * ld..(j + 1) * ld]));
                        (t, b, false)
                    })
                    .collect();
                let mut zf = vec![false; qnb];
                let mut j0 = 0;
                while j0 < n {
                    let jb = qnb.min(n - j0);
                    let je = j0 + jb;
                    // rows from pe on are zero bits in every panel column: the search, scaling and updates stop there
                    let pe = ext[j0..je]
                        .iter()
                        .fold(je.next_multiple_of(8), |m, e| m.max(e.1))
                        .min(ld);
                    let ne = n.min(pe);
                    // the panel writes its columns' rows j0..pe only, its own interchanges among them
                    for e in &mut ext[j0..je] {
                        *e = (e.0.min(j0), e.1.max(pe), false);
                    }
                    // 1. the panel, as getf2 on its columns
                    for k in j0..je {
                        let ck = k * ld;
                        let (p, best) = choose_pivot::<S>(&c[0][ck..ck + ld], k, ne, ctl == QdLuControl::NoPivot);
                        if best == 0.0 || !best.is_finite() {
                            return Err(format!("singular or non-finite pivot at column {k} ({best})"));
                        }
                        perm[k] = p;
                        if p != k {
                            for (j, e) in ext.iter_mut().enumerate() {
                                if swap_needed(e, k, p) {
                                    for part in c.iter_mut() {
                                        part.swap(j * ld + k, j * ld + p);
                                    }
                                }
                            }
                        }
                        let piv = QV::<S>::splat(QD {
                            x: std::array::from_fn(|q| c[q][ck + k]),
                        });
                        let mut i = 8 * ((k + 1) / 8);
                        while i < ne {
                            let x = load_qv::<S>([&c[0], &c[1], &c[2], &c[3]], ck + i);
                            let y = sel_qv(rows_in::<S>(i, k + 1, n), x / piv, x);
                            let [c0, c1, c2, c3] = &mut c;
                            let o = ck + i;
                            y.store([
                                &mut c0[o..o + 8],
                                &mut c1[o..o + 8],
                                &mut c2[o..o + 8],
                                &mut c3[o..o + 8],
                            ]);
                            i += 8;
                        }
                        // rows ne..n were zero bits: 0 / pivot, unless that is zero bits too
                        let z = QV::<S>::splat(QD { x: [0.0; 4] }) / piv;
                        zf[k - j0] = z.c.iter().any(|v| v.to_array()[0].to_bits() != 0);
                        if zf[k - j0] {
                            while i < n {
                                let y = sel_qv(rows_in::<S>(i, k + 1, n), z, QV::splat(QD { x: [0.0; 4] }));
                                let [c0, c1, c2, c3] = &mut c;
                                let o = ck + i;
                                y.store([
                                    &mut c0[o..o + 8],
                                    &mut c1[o..o + 8],
                                    &mut c2[o..o + 8],
                                    &mut c3[o..o + 8],
                                ]);
                                i += 8;
                            }
                        }
                        if k + 1 == n {
                            break;
                        }
                        let r0 = 8 * ((k + 1) / 8);
                        for q in 0..4 {
                            for i in r0..pe {
                                m[q][i] = if i > k && i < n { c[q][ck + i] } else { 0.0 };
                            }
                        }
                        let ml = [&m[0][..], &m[1][..], &m[2][..], &m[3][..]];
                        for j in k + 1..je {
                            let o = j * ld;
                            if c[0][o + k] == 0.0 {
                                continue;
                            }
                            let nt = -QD {
                                x: std::array::from_fn(|q| c[q][o + k]),
                            };
                            let [c0, c1, c2, c3] = &mut c;
                            let r = o..o + ld;
                            qd_axpy_rows::<S>(
                                [&mut c0[r.clone()], &mut c1[r.clone()], &mut c2[r.clone()], &mut c3[r]],
                                ml,
                                k + 1,
                                ne,
                                nt,
                                ctl,
                            );
                        }
                    }
                    for (h, e) in ext[j0..je].iter_mut().enumerate() {
                        e.2 = zf[h] && pe < n;
                    }
                    if je == n {
                        break;
                    }
                    // 2. the residues of L21 (rows je..n of the panel's columns) by 8-row blocks, those with a nonzero
                    //    multiplier
                    let nrb = (ne.max(je) - je).div_ceil(8);
                    let kq = Qd::l_len(jb);
                    if ar_buf.len() < nrb * kq {
                        ar_buf.resize(nrb * kq, 0.0);
                    }
                    let ar = &mut ar_buf[..nrb * kq];
                    let mut live: Vec<usize> = Vec::with_capacity(nrb);
                    for rb in 0..nrb {
                        let i0 = je + 8 * rb;
                        if (j0..je).all(|h| c[0][h * ld + i0..h * ld + i0 + 8].iter().all(|&v| v == 0.0)) {
                            continue;
                        }
                        let x = |h: usize| -> [V8<S>; 4] {
                            let o = (j0 + h) * ld + i0;
                            std::array::from_fn(|q| V8::load(&c[q][o..o + 8]))
                        };
                        Qd::residues_l::<S>(jb, x, &mut ar[rb * kq..(rb + 1) * kq]);
                        live.push(rb);
                    }
                    // 3. per column right of the panel: the triangular solve on rows j0..je, U12's residues, and the
                    //    trailing product on rows je..n
                    let [c0, c1, c2, c3] = &mut c;
                    let (l0, r0s) = c0.split_at_mut(je * ld);
                    let (l1, r1s) = c1.split_at_mut(je * ld);
                    let (l2, r2s) = c2.split_at_mut(je * ld);
                    let (l3, r3s) = c3.split_at_mut(je * ld);
                    let pan: [&[f64]; 4] = [&l0[j0 * ld..], &l1[j0 * ld..], &l2[j0 * ld..], &l3[j0 * ld..]];
                    let (ar, live) = (&*ar, &live[..]);
                    // the rows the trailing products may write
                    let lr = live
                        .first()
                        .map_or((ld, 0), |&f| (je + 8 * f, je + 8 * live[live.len() - 1] + 8));
                    let drop = ctl == QdLuControl::DropModulus;
                    let task = |((((a0, a1), a2), a3), ex): (Cols4, &mut [(usize, usize, bool)])| {
                        S::vectorize(
                            #[inline(always)]
                            || {
                                let w = a0.len() / ld;
                                let qk = Qd::u_len(jb);
                                let mut br = vec![0.0f64; w * qk];
                                let mut cols: Vec<usize> = Vec::with_capacity(w);
                                for j in 0..w {
                                    let e = &mut ex[j];
                                    // zero bits on the panel's rows: no update
                                    if !(e.0 < je && j0 < e.1) {
                                        continue;
                                    }
                                    (e.0, e.1) = (e.0.min(j0), e.1.max(je));
                                    let r = j * ld..(j + 1) * ld;
                                    let (b0, b1, b2, b3) =
                                        (&mut a0[r.clone()], &mut a1[r.clone()], &mut a2[r.clone()], &mut a3[r]);
                                    for k in j0..je {
                                        if b0[k] == 0.0 {
                                            continue;
                                        }
                                        let nt = -QD {
                                            x: [b0[k], b1[k], b2[k], b3[k]],
                                        };
                                        let o = (k - j0) * ld;
                                        let lk: [&[f64]; 4] = std::array::from_fn(|q| &pan[q][o..o + ld]);
                                        qd_axpy_rows::<S>(
                                            [&mut *b0, &mut *b1, &mut *b2, &mut *b3],
                                            lk,
                                            k + 1,
                                            je,
                                            nt,
                                            ctl,
                                        );
                                    }
                                    if b0[j0..je].iter().all(|&v| v == 0.0) {
                                        continue;
                                    }
                                    let bq: [&[f64]; 4] = [&*b0, &*b1, &*b2, &*b3];
                                    let x = |b: usize| -> [V8<S>; 4] {
                                        std::array::from_fn(|q| V8::load(&bq[q][j0 + 8 * b..j0 + 8 * b + 8]))
                                    };
                                    Qd::residues_u::<S>(jb, x, &mut br[j * qk..(j + 1) * qk]);
                                    cols.push(j);
                                    if !super::ddlu::hull_control::on() {
                                        (e.0, e.1) = (e.0.min(lr.0), e.1.max(lr.1));
                                    }
                                }
                                // a - p, or on the flagged lanes the panel's updates in quad-double in order, as getf2
                                let mut apply = |j: usize, i0: usize, p: QV<S>, flag: M8<S>, mask: M8<S>| {
                                    let o = j * ld + i0;
                                    let a = load_qv::<S>([&a0[..], &a1[..], &a2[..], &a3[..]], o);
                                    let mut r = a - p;
                                    if ctl == QdLuControl::UpdateDd {
                                        r = QV::from_dv(r.to_dv());
                                    }
                                    // a nonzero product that cancels the entry to exactly zero
                                    let flag = flag.or(r.c[0].eq(V8::zero()).and(p.c[0].ne(V8::zero())));
                                    if flag.bits() != 0 && ctl != QdLuControl::NoFallback {
                                        let mut v = a;
                                        for h in 0..jb {
                                            let t = QD {
                                                x: [
                                                    a0[j * ld + j0 + h],
                                                    a1[j * ld + j0 + h],
                                                    a2[j * ld + j0 + h],
                                                    a3[j * ld + j0 + h],
                                                ],
                                            };
                                            if t.x[0] == 0.0 {
                                                continue;
                                            }
                                            let lo = h * ld + i0;
                                            v = v + load_qv::<S>(pan, lo) * QV::splat(-t);
                                            if ctl == QdLuControl::UpdateDd {
                                                v = QV::from_dv(v.to_dv());
                                            }
                                        }
                                        r = sel_qv(flag, v, r);
                                    }
                                    sel_qv(mask, r, a).store([
                                        &mut a0[o..o + 8],
                                        &mut a1[o..o + 8],
                                        &mut a2[o..o + 8],
                                        &mut a3[o..o + 8],
                                    ]);
                                };
                                let sme = n >= SME_MIN_N;
                                Qd::trailing::<S>(sme, jb, ar, kq, live, &br, qk, &cols, drop, |j, rb, p, f| {
                                    let i0 = je + 8 * rb;
                                    apply(j, i0, QV { c: p }, f, rows_in::<S>(i0, je, n));
                                });
                            },
                        )
                    };
                    // the trailing columns up to the last one with bits on the panel's rows
                    let ncols = ext[je..n]
                        .iter()
                        .rposition(|e| e.0 < je && j0 < e.1)
                        .map_or(0, |j| j + 1);
                    let (r0s, r1s, r2s, r3s) = (
                        &mut r0s[..ncols * ld],
                        &mut r1s[..ncols * ld],
                        &mut r2s[..ncols * ld],
                        &mut r3s[..ncols * ld],
                    );
                    let ex = &mut ext[je..je + ncols];
                    if par && ncols * (pe - j0) > 4096 {
                        r0s.par_chunks_mut(QCW * ld)
                            .zip(r1s.par_chunks_mut(QCW * ld))
                            .zip(r2s.par_chunks_mut(QCW * ld))
                            .zip(r3s.par_chunks_mut(QCW * ld))
                            .zip(ex.par_chunks_mut(QCW))
                            .for_each(task);
                    } else {
                        r0s.chunks_mut(QCW * ld)
                            .zip(r1s.chunks_mut(QCW * ld))
                            .zip(r2s.chunks_mut(QCW * ld))
                            .zip(r3s.chunks_mut(QCW * ld))
                            .zip(ex.chunks_mut(QCW))
                            .for_each(task);
                    }
                    j0 = je;
                }
                Ok(QDLu { n, ld, c, perm })
            },
        )
    }

    /// entry (i, j) of the factors
    #[inline(always)]
    pub fn at(&self, i: usize, j: usize) -> QD {
        let o = j * self.ld + i;
        QD {
            x: std::array::from_fn(|q| self.c[q][o]),
        }
    }

    fn col(&self, k: usize) -> [&[f64]; 4] {
        let r = k * self.ld..(k + 1) * self.ld;
        std::array::from_fn(|q| &self.c[q][r.clone()])
    }

    /// Solve A x = b in place (b: n values): the row swaps, L y = b column by column (skipping columns whose y_k is
    /// zero), then U x = y, each column's update 8 rows at a time on the backend `simd::dispatch` picks.
    pub fn solve(&self, b: &mut [QD]) {
        simd::dispatch(SolveQd { lu: self, b })
    }

    pub(super) fn solve_on<S: Simd>(&self, b: &mut [QD]) {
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
                let mut v: [Vec<f64>; 4] = std::array::from_fn(|q| {
                    let mut a = vec![0.0f64; ld];
                    for i in 0..n {
                        a[i] = b[i].x[q];
                    }
                    a
                });
                let get = |v: &[Vec<f64>; 4], i: usize| QD {
                    x: std::array::from_fn(|q| v[q][i]),
                };
                for k in 0..n {
                    let t = -get(&v, k);
                    if t.x[0] == 0.0 {
                        continue;
                    }
                    let [v0, v1, v2, v3] = &mut v;
                    qd_axpy_rows::<S>([v0, v1, v2, v3], self.col(k), k + 1, n, t, QdLuControl::None);
                }
                for k in (0..n).rev() {
                    let q = get(&v, k) / self.at(k, k);
                    for p in 0..4 {
                        v[p][k] = q.x[p];
                    }
                    if q.x[0] != 0.0 {
                        let [v0, v1, v2, v3] = &mut v;
                        qd_axpy_rows::<S>([v0, v1, v2, v3], self.col(k), 0, k, -q, QdLuControl::None);
                    }
                }
                for i in 0..n {
                    b[i] = get(&v, i);
                }
            },
        )
    }

    /// Solve A^T y = b in place. With P A = L U (P the recorded row swaps): U^T w = b, L^T v = w, y = P^T v.
    pub fn solve_t(&self, b: &mut [QD]) {
        let n = self.n;
        for k in 0..n {
            let mut acc = b[k];
            for i in 0..k {
                acc = acc - self.at(i, k) * b[i];
            }
            b[k] = acc / self.at(k, k);
        }
        for k in (0..n).rev() {
            let mut acc = b[k];
            for i in k + 1..n {
                acc = acc - self.at(i, k) * b[i];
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

    /// (sign, ln|det|) of the factored matrix by the rule of `DDLu::logdet`: product of the pivots u_kk, sign flipped
    /// per row interchange, each pivot rounded to f64 (`QD::to_f64`) and ln|det| the f64 sum of their ln|u_kk|, each
    /// the double-double logarithm rounded once.
    pub fn logdet(&self) -> (f64, f64) {
        sign_ln_det(&self.perm, |k| self.at(k, k).to_f64())
    }

    /// min and max |u_kk| (leading parts)
    pub fn pivot_range(&self) -> (f64, f64) {
        let mut lo = f64::INFINITY;
        let mut hi = 0.0f64;
        for k in 0..self.n {
            let v = self.c[0][k * self.ld + k].abs();
            lo = lo.min(v);
            hi = hi.max(v);
        }
        (lo, hi)
    }
}

struct FactorQd {
    n: usize,
    ld: usize,
    c: [Vec<f64>; 4],
    par: bool,
    ctl: QdLuControl,
}

impl Kernel for FactorQd {
    type Output = Result<QDLu, String>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        QDLu::factor_on::<S>(self.n, self.ld, self.c, self.par, self.ctl)
    }
}

struct FactorQdBlocked {
    n: usize,
    ld: usize,
    c: [Vec<f64>; 4],
    par: bool,
    ctl: QdLuControl,
}

impl Kernel for FactorQdBlocked {
    type Output = Result<QDLu, String>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        QDLu::factor_blocked_on::<S>(self.n, self.ld, self.c, self.par, self.ctl)
    }
}

/// Deliberate breakage of `QDLu::solve_refined_control`, for the controls of its tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QdRefineControl {
    None,
    /// each step's residual b - A x formed in quad-double (x rounded to it), not in octo-double
    ResidQd,
}

/// How `QDLu::solve_refined` went.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct QdRefined {
    /// the refinement steps taken
    pub steps: usize,
    /// whether the last step's correction was at most 2^-209 of x, so that x is A^-1 b rounded to quad-double
    pub converged: bool,
    /// the last step's correction: max_i |dx_i| / max_i |x_i|
    pub correction: f64,
}

/// the default limit on refinement steps of `QDLu::solve_refined`
pub const QD_REFINE_STEPS: usize = 10;

impl QDLu {
    /// Solve A x = b in place as `solve` does, then refine x in octo-double (C. B. Moler, "Iterative refinement in
    /// floating point", J. ACM 14(2), 316–321, 1967): each step forms r = b - A x in octo-double, from A's own entries
    /// (`a`, the parts `factor` took: part q of entry (i, j) at a[q][j * ld + i]) and x kept in octo-double, solves A d
    /// = r with the factors and adds d to x. The LU's x errs by about cond(A) 2^-209, and a step multiplies the error
    /// by about that much again, so x is A^-1 b rounded to quad-double after two steps while cond(A) 2^-209 is well
    /// below one. Refinement stops when a correction is at most 2^-209 of x (`converged`), when it is more than half the
    /// previous one or not finite, which is then left out, or after `max_steps` steps; 0 gives `solve`'s bits. The
    /// residual's rows run 8 at a time on `ODotAcc`, b first and then the columns in order, the same bits on every
    /// backend. b: n values.
    pub fn solve_refined(&self, a: &[Vec<f64>; 4], b: &mut [QD], max_steps: usize) -> QdRefined {
        self.solve_refined_control(a, b, max_steps, QdRefineControl::None)
    }

    /// `solve_refined` with a control (`QdRefineControl`; None is `solve_refined`), on the same path
    pub fn solve_refined_control(
        &self,
        a: &[Vec<f64>; 4],
        b: &mut [QD],
        max_steps: usize,
        ctl: QdRefineControl,
    ) -> QdRefined {
        simd::dispatch(SolveRefinedQd {
            lu: self,
            a,
            b,
            max_steps,
            ctl,
        })
    }

    fn solve_refined_on<S: Simd>(
        &self,
        a: &[Vec<f64>; 4],
        b: &mut [QD],
        max_steps: usize,
        ctl: QdRefineControl,
    ) -> QdRefined {
        S::vectorize(
            #[inline(always)]
            move || {
                let n = self.n;
                assert!(b.len() >= n && a.iter().all(|p| p.len() >= n * self.ld));
                let rhs = b[..n].to_vec();
                self.solve_on::<S>(b);
                let mut x: Vec<OD> = b[..n].iter().map(|&v| OD::from_qd(v)).collect();
                let (mut steps, mut converged, mut correction) = (0, n == 0, 0.0);
                let mut prev = f64::INFINITY;
                let mut d = vec![QD::ZERO; n];
                while !converged && steps < max_steps {
                    match ctl {
                        QdRefineControl::None => resid_od::<S>(self.ld, a, &rhs, &x, &mut d),
                        QdRefineControl::ResidQd => resid_qd::<S>(self.ld, a, &rhs, &x, &mut d),
                    }
                    self.solve_on::<S>(&mut d);
                    let max_abs = |v: &mut dyn Iterator<Item = f64>| v.fold(0.0f64, |m, t| m.max(t.abs()));
                    let fin = d.iter().all(|v| v.x.iter().all(|p| p.is_finite()));
                    let dm = max_abs(&mut d.iter().map(|v| v.x[0]));
                    let c = match (fin, dm) {
                        (false, _) => f64::INFINITY,
                        (true, 0.0) => 0.0,
                        (true, _) => dm / max_abs(&mut x.iter().map(|v| v.x[0])),
                    };
                    // a correction that does not contract, or is not finite, is left out
                    if c > prev / 2.0 || c == f64::INFINITY {
                        break;
                    }
                    for (xi, di) in x.iter_mut().zip(&d) {
                        *xi = *xi + OD::from_qd(*di);
                    }
                    steps += 1;
                    (prev, correction) = (c, c);
                    converged = c <= QD::EPS;
                }
                for (bi, xi) in b.iter_mut().zip(&x) {
                    *bi = xi.to_qd();
                }
                QdRefined {
                    steps,
                    converged,
                    correction,
                }
            },
        )
    }
}

/// 8 rows of a quad-double vector of n entries from row i on, as lanes, zero past n
#[inline(always)]
fn qd_rows<S: Simd>(v: &[QD], i: usize) -> QV<S> {
    QV::from_lanes(&std::array::from_fn(|t| v.get(i + t).copied().unwrap_or(QD::ZERO)))
}

/// whether 8 rows of a column of A are zero, read from the leading parts of normalized entries. The residuals skip
/// them, as the solves' row updates do: a product of zeros and a finite x adds only zeros to `ODotAcc`'s levels,
/// which leaves their bits as they were, since a level is never -0.
#[inline(always)]
pub(super) fn zero_rows(lead: &[f64]) -> bool {
    lead.iter().all(|&v| v == 0.0)
}

/// out_i = b_i - sum_k a_ik x_k for the n rows of A, in octo-double and rounded to quad-double: 8 rows at a time on
/// `ODotAcc`, b first and then the columns in order, skipping 8 rows of a column that are zero (A's parts
/// column-major with leading dimension ld, the padding rows zero)
#[inline(always)]
pub(super) fn resid_od<S: Simd>(ld: usize, a: &[Vec<f64>; 4], b: &[QD], x: &[OD], out: &mut [QD]) {
    let n = b.len();
    let nx: Vec<OV<S>> = x.iter().map(|&v| OV::splat(-v)).collect();
    for i in (0..n).step_by(8) {
        let mut acc = ODotAcc::<S>::zero().add(OV::from_qv(qd_rows(b, i)));
        for (k, xk) in nx.iter().enumerate() {
            let o = k * ld + i;
            if zero_rows(&a[0][o..o + 8]) {
                continue;
            }
            let col = QV::<S>::load([&a[0][o..o + 8], &a[1][o..o + 8], &a[2][o..o + 8], &a[3][o..o + 8]]);
            acc.add_prod_mut(&OV::from_qv(col), xk);
        }
        let v = acc.finish();
        for t in 0..8.min(n - i) {
            out[i + t] = v.lane(t).to_qd();
        }
    }
}

/// `resid_od` in quad-double, x rounded to it: the control `QdRefineControl::ResidQd`
#[inline(always)]
fn resid_qd<S: Simd>(ld: usize, a: &[Vec<f64>; 4], b: &[QD], x: &[OD], out: &mut [QD]) {
    let n = b.len();
    let nx: Vec<QV<S>> = x.iter().map(|&v| QV::splat(-v.to_qd())).collect();
    for i in (0..n).step_by(8) {
        let mut acc = QDotAcc::<S>::zero().add(qd_rows(b, i));
        for (k, xk) in nx.iter().enumerate() {
            let o = k * ld + i;
            let col = QV::<S>::load([&a[0][o..o + 8], &a[1][o..o + 8], &a[2][o..o + 8], &a[3][o..o + 8]]);
            acc.add_prod_mut(&col, xk);
        }
        let v = acc.finish();
        for t in 0..8.min(n - i) {
            out[i + t] = v.lane(t);
        }
    }
}

struct SolveRefinedQd<'a> {
    lu: &'a QDLu,
    a: &'a [Vec<f64>; 4],
    b: &'a mut [QD],
    max_steps: usize,
    ctl: QdRefineControl,
}

impl Kernel for SolveRefinedQd<'_> {
    type Output = QdRefined;
    #[inline(always)]
    fn run<S: Simd>(self) -> QdRefined {
        self.lu.solve_refined_on::<S>(self.a, self.b, self.max_steps, self.ctl)
    }
}

struct SolveQd<'a> {
    lu: &'a QDLu,
    b: &'a mut [QD],
}

impl Kernel for SolveQd<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        self.lu.solve_on::<S>(self.b)
    }
}
