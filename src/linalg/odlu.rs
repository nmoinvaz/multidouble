//! Dense octo-double LU.
use super::qdlu::zero_rows;
use super::{pivot_search, rows_in, QDLu, SME_MIN_N};
use crate::od::OD;
use crate::ov::{ODotAcc, OV};
use crate::qd::QD;
use crate::qv::{QDotAcc, QV};
use crate::simd::{self, Kernel, Simd};
use crate::v8::{M8, V8};
use rayon::prelude::*;

/// Octo-double LU: matrices at least this large take `ODLu::factor_blocked`.
pub const OD_BLOCKED_MIN: usize = 24;

/// The panel width of `ODLu::factor_blocked` at order n: 16 columns below n = 384, as `qd_panel`
fn od_panel(n: usize) -> usize {
    if n < 384 {
        16
    } else {
        crate::ozaki::KMAX
    }
}

/// Variants of `ODLu::factor_control`: the scalar reference of the lanes, and deliberate breakage for the controls of
/// the accuracy tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OdLuControl {
    /// the factorization itself
    None,
    /// every update in scalar octo-double (`OD`), entry by entry, in getf2's order at every order: bitwise
    /// `ODLu::factor_unblocked` (each lane of `OV` is the scalar computation), the reference of the bitwise tests and
    /// of the lanes' benchmark
    Scalar,
    /// every trailing update rounded to quad-double (its four lower parts dropped)
    UpdateQd,
    /// the blocked path's trailing products with the CRT's last residue zeroed
    DropModulus,
    /// the blocked path's trailing products kept on the entries flagged for the octo-double updates
    NoFallback,
}

/// Dense octo-double LU with partial pivoting, column-major with the leading dimension a multiple of 8 and each entry's
/// eight parts in eight arrays, so that the multipliers and the trailing update run on 8-row `OV` lanes; the trailing
/// columns are updated in parallel (rayon) for large matrices. Orders below `OD_BLOCKED_MIN` take LAPACK's getf2 order,
/// larger ones the blocked order (`ODLu::factor_blocked`), whose trailing products are formed by Ozaki scheme II in
/// f64, as `QDLu`'s. For systems whose
/// condition number nears 2^209, where a quad-double solve has no correct digit: a solve's error is about cond(A)
/// 2^-418 (backward stability of partial pivoting; Higham, Accuracy and Stability of Numerical Algorithms, 2nd ed.,
/// SIAM 2002, ch. 9). An update with an exactly zero multiplier block (8 rows) or an exactly zero pivot-row entry is
/// skipped (it cannot change a value). Every backend gives the same bits.
#[derive(Clone)]
pub struct ODLu {
    /// the order
    pub n: usize,
    /// the leading dimension, a multiple of 8
    pub ld: usize,
    /// part q of entry (i, j) of L (unit, below the diagonal) and U (on and above it) at c[q][j * ld + i]
    pub c: [Vec<f64>; 8],
    /// the row swaps: row k was exchanged with row perm\[k\] at step k
    pub perm: Vec<usize>,
}

/// the 8 entries i..i + 8 of an octo-double column, from its eight part arrays
#[inline(always)]
fn load_ov<S: Simd>(c: [&[f64]; 8], i: usize) -> OV<S> {
    OV::load(c.map(|p| &p[i..i + 8]))
}

/// u where m is set, a elsewhere, in every part
#[inline(always)]
fn sel_ov<S: Simd>(m: M8<S>, u: OV<S>, a: OV<S>) -> OV<S> {
    OV {
        c: std::array::from_fn(|q| m.sel(u.c[q], a.c[q])),
    }
}

/// b[i] += l[i] t for i in lo..hi, on the 8-row blocks that meet lo..hi (rows outside keep their value), or with
/// `OdLuControl::Scalar` row by row in `OD`. Blocks of l that are exactly zero are skipped. Every slice holds hi
/// rounded up to 8 rows.
#[inline(always)]
fn od_axpy_rows<S: Simd>(b: [&mut [f64]; 8], l: [&[f64]; 8], lo: usize, hi: usize, t: OD, ctl: OdLuControl) {
    let tv = OV::<S>::splat(t);
    let mut b = b;
    let mut i = 8 * (lo / 8);
    while i < hi {
        if l[0][i..i + 8].iter().any(|&v| v != 0.0) {
            if ctl == OdLuControl::Scalar {
                for r in i.max(lo)..(i + 8).min(hi) {
                    let a = OD {
                        x: std::array::from_fn(|q| b[q][r]),
                    };
                    let y = a + OD {
                        x: std::array::from_fn(|q| l[q][r]),
                    } * t;
                    for q in 0..8 {
                        b[q][r] = y.x[q];
                    }
                }
            } else {
                let a = OV::<S>::load(b.each_ref().map(|p| &p[i..i + 8]));
                let mut r = a + load_ov::<S>(l, i) * tv;
                if ctl == OdLuControl::UpdateQd {
                    r = OV::from_qv(r.to_qv());
                }
                sel_ov(rows_in::<S>(i, lo, hi), r, a).store(b.each_mut().map(|p| &mut p[i..i + 8]));
            }
        }
        i += 8;
    }
}

impl ODLu {
    /// Factor the n x n matrix given column-major with leading dimension ld (ld % 8 == 0, padding rows zero), part q
    /// of entry (i, j) at c[q][j * ld + i]. Each entry's parts must be normalized, as `OD` keeps them (`OD::new`
    /// renormalizes raw parts): the pivot search and the skipped zero updates read the leading parts only, as in
    /// `QDLu`. par: update the trailing columns in parallel (rayon's current pool). Orders from `OD_BLOCKED_MIN` up
    /// take `factor_blocked`, smaller ones `factor_unblocked`. A zero or non-finite pivot is an error naming its
    /// column.
    ///
    /// ```
    /// use multidouble::linalg::ODLu;
    /// use multidouble::od::OD;
    /// // [[2, 1], [1, 3]] x = [1, 2]: x = (1/5, 3/5)
    /// let (n, ld) = (2, 8);
    /// let mut c: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; ld * n]);
    /// (c[0][0], c[0][1], c[0][ld], c[0][ld + 1]) = (2.0, 1.0, 1.0, 3.0);
    /// let lu = ODLu::factor(n, ld, c, false).unwrap();
    /// let mut b = [OD::from_f64(1.0), OD::from_f64(2.0)];
    /// lu.solve(&mut b);
    /// assert!((b[0] * OD::from_f64(5.0) - OD::ONE).abs().to_f64() < 1e-125);
    /// assert!((b[1] * OD::from_f64(5.0) - OD::from_f64(3.0)).abs().to_f64() < 1e-125);
    /// ```
    pub fn factor(n: usize, ld: usize, c: [Vec<f64>; 8], par: bool) -> Result<ODLu, String> {
        Self::factor_control(n, ld, c, par, OdLuControl::None)
    }

    /// `factor` with a variant (`OdLuControl`; None is `factor`), on the same path but for `OdLuControl::Scalar`, which
    /// takes getf2's order at every order
    pub fn factor_control(n: usize, ld: usize, c: [Vec<f64>; 8], par: bool, ctl: OdLuControl) -> Result<ODLu, String> {
        if n >= OD_BLOCKED_MIN && ctl != OdLuControl::Scalar {
            simd::dispatch(FactorOdBlocked { n, ld, c, par, ctl })
        } else {
            simd::dispatch(FactorOd { n, ld, c, par, ctl })
        }
    }

    /// LAPACK getf2 order: for each column k, pivot, scale, and update all trailing columns (in parallel if par).
    pub fn factor_unblocked(n: usize, ld: usize, c: [Vec<f64>; 8], par: bool) -> Result<ODLu, String> {
        let ctl = OdLuControl::None;
        simd::dispatch(FactorOd { n, ld, c, par, ctl })
    }

    /// `factor_unblocked` with a variant, on the backend S
    pub(super) fn factor_on<S: Simd>(
        n: usize,
        ld: usize,
        mut c: [Vec<f64>; 8],
        par: bool,
        ctl: OdLuControl,
    ) -> Result<ODLu, String> {
        S::vectorize(
            #[inline(always)]
            move || {
                assert!(ld.is_multiple_of(8) && ld >= n && c.iter().all(|p| p.len() >= ld * n));
                let mut perm = vec![0usize; n];
                let mut m: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0f64; ld]);
                for k in 0..n {
                    let ck = k * ld;
                    let (p, best) = pivot_search::<S>(&c[0][ck..ck + ld], k, n);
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
                    let piv = OD {
                        x: std::array::from_fn(|q| c[q][ck + k]),
                    };
                    // the multipliers l_ik = a_ik / a_kk, rows k + 1..n
                    if ctl == OdLuControl::Scalar {
                        for i in k + 1..n {
                            let l = OD {
                                x: std::array::from_fn(|q| c[q][ck + i]),
                            } / piv;
                            for q in 0..8 {
                                c[q][ck + i] = l.x[q];
                            }
                        }
                    } else {
                        let pv = OV::<S>::splat(piv);
                        let r = pv.c[0].divisor();
                        let mut i = 8 * ((k + 1) / 8);
                        while i < n {
                            let o = ck + i;
                            let x = OV::<S>::load(c.each_ref().map(|p| &p[o..o + 8]));
                            let y = sel_ov(rows_in::<S>(i, k + 1, n), x.div_by(pv, r), x);
                            y.store(c.each_mut().map(|p| &mut p[o..o + 8]));
                            i += 8;
                        }
                    }
                    if k + 1 == n {
                        break;
                    }
                    let r0 = 8 * ((k + 1) / 8);
                    for q in 0..8 {
                        for i in r0..ld {
                            m[q][i] = if i > k && i < n { c[q][ck + i] } else { 0.0 };
                        }
                    }
                    let ncols = n - k - 1;
                    let ml: [&[f64]; 8] = m.each_ref().map(|p| &p[..]);
                    // the trailing columns, each as its eight parts
                    let mut parts = c
                        .each_mut()
                        .map(|p| p[(k + 1) * ld..(k + 1 + ncols) * ld].chunks_mut(ld));
                    let cols: Vec<[&mut [f64]; 8]> = (0..ncols)
                        .map(|_| parts.each_mut().map(|it| it.next().unwrap()))
                        .collect();
                    let upd = |a: [&mut [f64]; 8]| {
                        S::vectorize(
                            #[inline(always)]
                            || {
                                if a[0][k] == 0.0 {
                                    return;
                                }
                                let nt = -OD {
                                    x: std::array::from_fn(|q| a[q][k]),
                                };
                                od_axpy_rows::<S>(a, ml, k + 1, n, nt, ctl);
                            },
                        )
                    };
                    if par && ncols * (ld - r0) > 512 {
                        cols.into_par_iter().for_each(upd);
                    } else {
                        cols.into_iter().for_each(upd);
                    }
                }
                Ok(ODLu { n, ld, c, perm })
            },
        )
    }

    /// Blocked LU with partial pivoting (LAPACK getrf's right-looking order), panels of 16 or 32 columns
    /// (`od_panel`), as `QDLu::factor_blocked`:
    ///  1. the panel is factored as in getf2;
    ///  2. every column right of the panel gets the panel's updates on the panel's rows in order (U12);
    ///  3. the rows below take the trailing product L21 U12 at once, by Ozaki scheme II in f64 (`crate::ozaki`): each
    ///     row of L21 and column of U12 scaled by a power of two to integers below 2^439 (each part rounded), their
    ///     product formed exactly from residues modulo 36 primes, rounded to octo-double and subtracted.
    ///
    /// An entry of the product errs by at most 2^-435.9 T_ij, T_ij = max_h |l_ih| sum_h |u_hj| + max_h |u_hj| sum_h
    /// |l_ih|, plus an octo-double rounding: a normwise bound, which keeps the partitioned LU backward stable (Demmel
    /// and Higham, Stability of block algorithms with fast level-3 BLAS, ACM TOMS 18, 1992). getf2's at most 32 updates
    /// in octo-double err by about 32 2^-418 S_ij, S_ij = sum_h |l_ih u_hj|. Where T_ij exceeds 2^10 S_ij, or either
    /// overflows, the entry takes the panel's updates in octo-double in order instead, so every entry errs by at most
    /// about 2^-423.7 S_ij, most of it the rounding to octo-double. So does an entry that the product, or its
    /// subtraction, cancels to exactly zero with S_ij > 0. The product still drops terms below 2^-439 of a row's scale,
    /// so a matrix singular to octo-double precision can give a zero pivot where getf2's order gives a tiny one
    /// (`factor_unblocked` keeps getf2's). Every backend gives the same bits. Steps 2 and 3 run in parallel over chunks
    /// of 8 columns when par. Updates that cannot change a value are skipped, as in `factor_unblocked`: zero
    /// multipliers, zero pivot-row entries, 8-row blocks of L21 and columns of U12 that are exactly zero.
    pub fn factor_blocked(n: usize, ld: usize, c: [Vec<f64>; 8], par: bool) -> Result<ODLu, String> {
        let ctl = OdLuControl::None;
        simd::dispatch(FactorOdBlocked { n, ld, c, par, ctl })
    }

    /// `factor_blocked` with a variant, on the backend S
    pub(super) fn factor_blocked_on<S: Simd>(
        n: usize,
        ld: usize,
        mut c: [Vec<f64>; 8],
        par: bool,
        ctl: OdLuControl,
    ) -> Result<ODLu, String> {
        use crate::ozaki::Od;
        let qnb = od_panel(n);
        const QCW: usize = 8;
        S::vectorize(
            #[inline(always)]
            move || {
                assert!(ld.is_multiple_of(8) && ld >= n && c.iter().all(|p| p.len() >= ld * n));
                let mut perm = vec![0usize; n];
                let mut m: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0f64; ld]);
                let mut j0 = 0;
                while j0 < n {
                    let jb = qnb.min(n - j0);
                    let je = j0 + jb;
                    // 1. the panel, as getf2 on its columns
                    for k in j0..je {
                        let ck = k * ld;
                        let (p, best) = pivot_search::<S>(&c[0][ck..ck + ld], k, n);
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
                        let pv = OV::<S>::splat(OD {
                            x: std::array::from_fn(|q| c[q][ck + k]),
                        });
                        let r = pv.c[0].divisor();
                        let mut i = 8 * ((k + 1) / 8);
                        while i < n {
                            let o = ck + i;
                            let x = OV::<S>::load(c.each_ref().map(|p| &p[o..o + 8]));
                            let y = sel_ov(rows_in::<S>(i, k + 1, n), x.div_by(pv, r), x);
                            y.store(c.each_mut().map(|p| &mut p[o..o + 8]));
                            i += 8;
                        }
                        if k + 1 == n {
                            break;
                        }
                        let r0 = 8 * ((k + 1) / 8);
                        for q in 0..8 {
                            for i in r0..ld {
                                m[q][i] = if i > k && i < n { c[q][ck + i] } else { 0.0 };
                            }
                        }
                        let ml: [&[f64]; 8] = m.each_ref().map(|p| &p[..]);
                        for j in k + 1..je {
                            let o = j * ld;
                            if c[0][o + k] == 0.0 {
                                continue;
                            }
                            let nt = -OD {
                                x: std::array::from_fn(|q| c[q][o + k]),
                            };
                            od_axpy_rows::<S>(c.each_mut().map(|p| &mut p[o..o + ld]), ml, k + 1, n, nt, ctl);
                        }
                    }
                    if je == n {
                        break;
                    }
                    // 2. the residues of L21 (rows je..n of the panel's columns) by 8-row blocks, those with a nonzero
                    //    multiplier
                    let nrb = (n - je).div_ceil(8);
                    let kq = Od::l_len(jb);
                    let mut ar = vec![0.0f64; nrb * kq];
                    let mut live: Vec<usize> = Vec::with_capacity(nrb);
                    for rb in 0..nrb {
                        let i0 = je + 8 * rb;
                        if (j0..je).all(|h| c[0][h * ld + i0..h * ld + i0 + 8].iter().all(|&v| v == 0.0)) {
                            continue;
                        }
                        let x = |h: usize| -> [V8<S>; 8] {
                            let o = (j0 + h) * ld + i0;
                            std::array::from_fn(|q| V8::load(&c[q][o..o + 8]))
                        };
                        Od::residues_l::<S>(jb, x, &mut ar[rb * kq..(rb + 1) * kq]);
                        live.push(rb);
                    }
                    // 3. per column right of the panel: the triangular solve on rows j0..je, U12's residues, and the
                    //    trailing product on rows je..n
                    let ncols = n - je;
                    let mut pan: [&[f64]; 8] = [&[]; 8];
                    let mut rest: Vec<&mut [f64]> = Vec::with_capacity(8);
                    for (q, part) in c.iter_mut().enumerate() {
                        let (l, r) = part.split_at_mut(je * ld);
                        pan[q] = &l[j0 * ld..];
                        rest.push(&mut r[..ncols * ld]);
                    }
                    let rest: [&mut [f64]; 8] = rest.try_into().unwrap();
                    let mut parts = rest.map(|p| p.chunks_mut(QCW * ld));
                    let chunks: Vec<[&mut [f64]; 8]> = (0..ncols.div_ceil(QCW))
                        .map(|_| parts.each_mut().map(|it| it.next().unwrap()))
                        .collect();
                    let (ar, live) = (&ar[..], &live[..]);
                    let drop = ctl == OdLuControl::DropModulus;
                    let task = |mut a: [&mut [f64]; 8]| {
                        S::vectorize(
                            #[inline(always)]
                            || {
                                let w = a[0].len() / ld;
                                let qk = Od::u_len(jb);
                                let mut br = vec![0.0f64; w * qk];
                                let mut cols: Vec<usize> = Vec::with_capacity(w);
                                for j in 0..w {
                                    let o = j * ld;
                                    for k in j0..je {
                                        if a[0][o + k] == 0.0 {
                                            continue;
                                        }
                                        let nt = -OD {
                                            x: std::array::from_fn(|q| a[q][o + k]),
                                        };
                                        let lo = (k - j0) * ld;
                                        let lk: [&[f64]; 8] = std::array::from_fn(|q| &pan[q][lo..lo + ld]);
                                        let b = a.each_mut().map(|p| &mut p[o..o + ld]);
                                        od_axpy_rows::<S>(b, lk, k + 1, je, nt, ctl);
                                    }
                                    if a[0][o + j0..o + je].iter().all(|&v| v == 0.0) {
                                        continue;
                                    }
                                    let x = |b: usize| -> [V8<S>; 8] {
                                        std::array::from_fn(|q| V8::load(&a[q][o + j0 + 8 * b..o + j0 + 8 * b + 8]))
                                    };
                                    Od::residues_u::<S>(jb, x, &mut br[j * qk..(j + 1) * qk]);
                                    cols.push(j);
                                }
                                // a - p, or on the flagged lanes the panel's updates in octo-double in order, as getf2
                                let mut apply = |j: usize, i0: usize, pr: OV<S>, flag: M8<S>, mask: M8<S>| {
                                    let o = j * ld + i0;
                                    let x = OV::<S>::load(a.each_ref().map(|p| &p[o..o + 8]));
                                    let mut r = x - pr;
                                    if ctl == OdLuControl::UpdateQd {
                                        r = OV::from_qv(r.to_qv());
                                    }
                                    // a nonzero product that cancels the entry to exactly zero
                                    let flag = flag.or(r.c[0].eq(V8::zero()).and(pr.c[0].ne(V8::zero())));
                                    if flag.bits() != 0 && ctl != OdLuControl::NoFallback {
                                        let mut v = x;
                                        for h in 0..jb {
                                            let t = OD {
                                                x: std::array::from_fn(|q| a[q][j * ld + j0 + h]),
                                            };
                                            if t.x[0] == 0.0 {
                                                continue;
                                            }
                                            v = v + load_ov::<S>(pan, h * ld + i0) * OV::splat(-t);
                                            if ctl == OdLuControl::UpdateQd {
                                                v = OV::from_qv(v.to_qv());
                                            }
                                        }
                                        r = sel_ov(flag, v, r);
                                    }
                                    sel_ov(mask, r, x).store(a.each_mut().map(|p| &mut p[o..o + 8]));
                                };
                                let sme = n >= SME_MIN_N;
                                Od::trailing::<S>(sme, jb, ar, kq, live, &br, qk, &cols, drop, |j, rb, p, f| {
                                    let i0 = je + 8 * rb;
                                    apply(j, i0, OV { c: p }, f, rows_in::<S>(i0, je, n));
                                });
                            },
                        )
                    };
                    if par && ncols * (ld - j0) > 512 {
                        chunks.into_par_iter().for_each(task);
                    } else {
                        chunks.into_iter().for_each(task);
                    }
                    j0 = je;
                }
                Ok(ODLu { n, ld, c, perm })
            },
        )
    }

    /// entry (i, j) of the factors
    #[inline(always)]
    pub fn at(&self, i: usize, j: usize) -> OD {
        let o = j * self.ld + i;
        OD {
            x: std::array::from_fn(|q| self.c[q][o]),
        }
    }

    /// the eight part arrays of column k of the factors
    fn col(&self, k: usize) -> [&[f64]; 8] {
        let r = k * self.ld..(k + 1) * self.ld;
        std::array::from_fn(|q| &self.c[q][r.clone()])
    }

    /// Solve A x = b in place (b: n values): the row swaps, L y = b column by column (skipping columns whose y_k is
    /// zero), then U x = y, each column's update 8 rows at a time on the backend `simd::dispatch` picks.
    pub fn solve(&self, b: &mut [OD]) {
        simd::dispatch(SolveOd { lu: self, b })
    }

    /// `solve` on the backend S
    pub(super) fn solve_on<S: Simd>(&self, b: &mut [OD]) {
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
                let mut v: [Vec<f64>; 8] = std::array::from_fn(|q| {
                    let mut a = vec![0.0f64; ld];
                    for i in 0..n {
                        a[i] = b[i].x[q];
                    }
                    a
                });
                let get = |v: &[Vec<f64>; 8], i: usize| OD {
                    x: std::array::from_fn(|q| v[q][i]),
                };
                for k in 0..n {
                    let t = -get(&v, k);
                    if t.x[0] == 0.0 {
                        continue;
                    }
                    od_axpy_rows::<S>(
                        v.each_mut().map(|p| &mut p[..]),
                        self.col(k),
                        k + 1,
                        n,
                        t,
                        OdLuControl::None,
                    );
                }
                for k in (0..n).rev() {
                    let q = get(&v, k) / self.at(k, k);
                    for p in 0..8 {
                        v[p][k] = q.x[p];
                    }
                    if q.x[0] != 0.0 {
                        od_axpy_rows::<S>(
                            v.each_mut().map(|p| &mut p[..]),
                            self.col(k),
                            0,
                            k,
                            -q,
                            OdLuControl::None,
                        );
                    }
                }
                for i in 0..n {
                    b[i] = get(&v, i);
                }
            },
        )
    }

    /// Solve A^T y = b in place. With P A = L U (P the recorded row swaps): U^T w = b, L^T v = w, y = P^T v.
    pub fn solve_t(&self, b: &mut [OD]) {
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

struct FactorOd {
    n: usize,
    ld: usize,
    c: [Vec<f64>; 8],
    par: bool,
    ctl: OdLuControl,
}

impl Kernel for FactorOd {
    type Output = Result<ODLu, String>;
    /// ODLu::factor_unblocked with a variant on the backend S
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        ODLu::factor_on::<S>(self.n, self.ld, self.c, self.par, self.ctl)
    }
}

struct FactorOdBlocked {
    n: usize,
    ld: usize,
    c: [Vec<f64>; 8],
    par: bool,
    ctl: OdLuControl,
}

impl Kernel for FactorOdBlocked {
    type Output = Result<ODLu, String>;
    /// ODLu::factor_blocked with a variant on the backend S
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        ODLu::factor_blocked_on::<S>(self.n, self.ld, self.c, self.par, self.ctl)
    }
}

struct SolveOd<'a> {
    lu: &'a ODLu,
    b: &'a mut [OD],
}

impl Kernel for SolveOd<'_> {
    type Output = ();
    /// ODLu::solve on the backend S
    #[inline(always)]
    fn run<S: Simd>(self) {
        self.lu.solve_on::<S>(self.b)
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Octo-double solves by a quad-double LU refined in octo-double
// ---------------------------------------------------------------------------------------------------------------

/// Deliberate breakage of `ODMixedLu::solve_control`, for the controls of its tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OdMixedControl {
    None,
    /// each step's residual b - A x formed in quad-double (A and x rounded to it), not in octo-double
    ResidQd,
    /// no fall back to `ODLu` during refinement, where the corrections do not contract or contract too slowly to reach
    /// its accuracy within max_steps (nor do the other controls); a quad-double LU with a zero pivot still takes `ODLu`
    NoFallback,
}

/// How `ODMixedLu::solve` went.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct OdMixed {
    /// the refinement steps taken
    pub steps: usize,
    /// whether a correction was at most 2^-418 of x, or predicted the next one to be (itself times its ratio to the one
    /// before): no further step would move x by more
    pub converged: bool,
    /// the last step's correction: max_i |dx_i| / max_i |x_i|
    pub correction: f64,
    /// whether x is `ODLu`'s solve instead: the quad-double LU had a zero pivot, a correction did not contract before
    /// two had, or two contracted too slowly to reach `ODLu`'s accuracy within max_steps
    pub fallback: bool,
}

/// the default limit on refinement steps of `ODMixedLu::solve`
pub const OD_REFINE_STEPS: usize = 10;

/// An octo-double solver in mixed precision: A factored in quad-double (`QDLu`, of A's entries rounded to quad-double),
/// each solve refined in octo-double (Moler's iterative refinement, as `QDLu::solve_refined`), and `ODLu` factored
/// only where the refinement cannot reach its accuracy. The quad-double LU takes about a quarter of `ODLu`'s time and a
/// step costs about n^2 octo-double products, so that a well-conditioned solve (two steps) takes about a third of
/// `ODLu`'s time. A step's residual skips 8 rows of a column of A that are zero, as `ODLu`'s solve skips them in its
/// factors, so that a block-sparse A's solve keeps about the same ratio to `ODLu`'s as a dense one's. Its x is more
/// accurate than `ODLu`'s: the residual on `ODotAcc` errs far less than `ODLu`'s factors, each update of which rounds
/// to octo-double. Where the refinement falls back, the solve costs about a third more than `ODLu`'s. `solve_t` solves
/// A^T x = b the same way, and `solve_many` several right-hand sides. A column of A x = b costs about 1.8 of `ODLu`'s
/// solves, so that past about 15 right-hand sides (at n = 100 and 200, measured) `ODLu` takes less time, while this x
/// stays the more accurate; a column of A^T x = b costs about what the scalar `ODLu::solve_t` does.
pub struct ODMixedLu {
    /// the order
    pub n: usize,
    /// the leading dimension, a multiple of 8
    pub ld: usize,
    /// A's parts, part q of entry (i, j) at a[q][j * ld + i]: the residuals read them, and `ODLu` factors them on a
    /// fall back
    a: [Vec<f64>; 8],
    /// A^T's parts as `a` holds A's, for `solve_t`'s residuals: transposed on first use
    at: std::sync::OnceLock<[Vec<f64>; 8]>,
    /// the quad-double LU, None where it had a zero pivot
    qd: Option<QDLu>,
    /// `ODLu`, factored on the first fall back
    od: std::sync::OnceLock<Result<ODLu, String>>,
    par: bool,
}

impl ODMixedLu {
    /// Borrow the original matrix passed to [`Self::factor`], including its padding.
    /// Part q of entry (i, j) is at `original_parts()[q][j * ld + i]`.
    pub fn original_parts(&self) -> &[Vec<f64>; 8] {
        &self.a
    }

    /// Factor the n x n matrix as `ODLu::factor` takes it (column-major, part q of entry (i, j) at c[q][j * ld + i],
    /// each entry's parts normalized), in quad-double: each entry rounded to quad-double, then `QDLu::factor`. par:
    /// update the trailing columns in parallel. Where that LU has a zero pivot, `ODLu` factors A at once, and a zero
    /// or non-finite pivot there is an error naming its column.
    pub fn factor(n: usize, ld: usize, c: [Vec<f64>; 8], par: bool) -> Result<ODMixedLu, String> {
        assert!(ld.is_multiple_of(8) && ld >= n && c.iter().all(|p| p.len() >= n * ld));
        let mut q: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0; ld * n]);
        for j in 0..n {
            for i in 0..n {
                let o = j * ld + i;
                let v = OD {
                    x: std::array::from_fn(|p| c[p][o]),
                }
                .to_qd();
                for (p, part) in q.iter_mut().enumerate() {
                    part[o] = v.x[p];
                }
            }
        }
        let lu = ODMixedLu {
            n,
            ld,
            a: c,
            at: std::sync::OnceLock::new(),
            qd: QDLu::factor(n, ld, q, par).ok(),
            od: std::sync::OnceLock::new(),
            par,
        };
        if lu.qd.is_none() {
            lu.od()?;
        }
        Ok(lu)
    }

    /// min and max |u_kk| (leading parts) of the quad-double LU, or of `ODLu` where the quad-double LU had a zero
    /// pivot. The quad-double LU's are the pivots of A rounded to quad-double.
    pub fn pivot_range(&self) -> (f64, f64) {
        match &self.qd {
            Some(qd) => qd.pivot_range(),
            // factor formed ODLu at once and returned its error, so it is here
            None => self.od().expect("factor kept ODLu").pivot_range(),
        }
    }

    /// `ODLu` of A, factored on first use
    fn od(&self) -> Result<&ODLu, String> {
        self.od
            .get_or_init(|| ODLu::factor(self.n, self.ld, self.a.clone(), self.par))
            .as_ref()
            .map_err(|e| e.clone())
    }

    /// A^T's parts, column-major with leading dimension ld and the padding rows zero, transposed on first use
    fn at(&self) -> &[Vec<f64>; 8] {
        self.at.get_or_init(|| {
            let (n, ld) = (self.n, self.ld);
            std::array::from_fn(|q| {
                let mut t = vec![0.0; ld * n];
                for j in 0..n {
                    for i in 0..n {
                        t[j * ld + i] = self.a[q][i * ld + j];
                    }
                }
                t
            })
        })
    }

    /// Solve A x = b in place (b: n values): x from the quad-double LU, then refined. Each step forms r = b - A x in
    /// octo-double from A's entries and x, 8 rows at a time on `ODotAcc` (b first, then the columns in order), solves A
    /// d = r with the quad-double LU and adds d to x. The LU's x errs by about cond(A) 2^-209 and a step multiplies the
    /// error by about that much again, so at cond(A) = 10^3 two steps take x to the accuracy of its octo-double
    /// rounding. Refinement stops when a correction is at most 2^-418 of x, or predicts the next one to be (itself
    /// times its ratio to the one before; `converged`), when it is more than half the one before or not finite, which
    /// is then left out, or after `max_steps` steps; 0 gives the quad-double LU's x. Past cond(A) of about 10^20 the
    /// corrections stop contracting at the octo-double residual's error times cond(A), which stays below `ODLu`'s
    /// error. x is `ODLu`'s solve instead (`fallback`) where the quad-double LU had a zero pivot, where the first
    /// correction is not finite or the second does not contract, or where, from the second step on, the ratio of the
    /// last two says that the steps left leave x above both 2^-418 and `ODLu`'s error, estimated as the first
    /// correction (the quad-double LU's error) times 2^-209 (the ratio of the precisions). So max_steps = 1 falls back
    /// only on a first correction that is not finite, and after two steps a correction that does not contract ends the
    /// refinement and keeps x. The same bits on every backend. An error is `ODLu::factor`'s, on a fall back.
    pub fn solve(&self, b: &mut [OD], max_steps: usize) -> Result<OdMixed, String> {
        self.solve_control(b, max_steps, OdMixedControl::None)
    }

    /// `solve` with a control (`OdMixedControl`; None is `solve`), on the same path
    pub fn solve_control(&self, b: &mut [OD], max_steps: usize, ctl: OdMixedControl) -> Result<OdMixed, String> {
        self.solve_dir(b, max_steps, ctl, false)
    }

    /// Solve A^T x = b in place as `solve` solves A x = b: x from the quad-double LU's `QDLu::solve_t`, each step's
    /// residual b - A^T x formed as `solve`'s from A^T's entries (A transposed once, on the first call), and
    /// `ODLu::solve_t` on a fall back. The same stopping rule, fall backs and report as `solve`.
    pub fn solve_t(&self, b: &mut [OD], max_steps: usize) -> Result<OdMixed, String> {
        self.solve_dir(b, max_steps, OdMixedControl::None, true)
    }

    /// `solve_t` with a control (`OdMixedControl`; None is `solve_t`), on the same path
    pub fn solve_t_control(&self, b: &mut [OD], max_steps: usize, ctl: OdMixedControl) -> Result<OdMixed, String> {
        self.solve_dir(b, max_steps, ctl, true)
    }

    /// Solve several right-hand sides in place (A^T x = b where transpose), each column as `solve` (`solve_t`) solves
    /// it, except that once a column falls back to `ODLu` the columns after it take `ODLu`'s solve at once: a fall
    /// back comes from how fast the corrections contract, which A's condition sets and not b, so their steps would
    /// fail as well (each column's about 7% to 10% of `ODLu`'s factorization at n = 100 to 200, measured). Returns
    /// each column's report; a column solved at once reports no steps and a fall back.
    pub fn solve_many<'c>(
        &self,
        cols: impl IntoIterator<Item = &'c mut [OD]>,
        max_steps: usize,
        transpose: bool,
    ) -> Result<Vec<OdMixed>, String> {
        self.solve_many_control(cols, max_steps, OdMixedControl::None, transpose)
    }

    /// `solve_many` with a control (`OdMixedControl`; None is `solve_many`), on the same path
    pub fn solve_many_control<'c>(
        &self,
        cols: impl IntoIterator<Item = &'c mut [OD]>,
        max_steps: usize,
        ctl: OdMixedControl,
        transpose: bool,
    ) -> Result<Vec<OdMixed>, String> {
        let mut reps = Vec::new();
        let mut od = false;
        for b in cols {
            let r = if od {
                let lu = self.od()?;
                if transpose {
                    lu.solve_t(b);
                } else {
                    lu.solve(b);
                }
                OdMixed {
                    steps: 0,
                    converged: false,
                    correction: 0.0,
                    fallback: true,
                }
            } else {
                self.solve_dir(b, max_steps, ctl, transpose)?
            };
            od = r.fallback;
            reps.push(r);
        }
        Ok(reps)
    }

    /// `solve_control` (A x = b) or `solve_t_control` (A^T x = b, where t)
    fn solve_dir(&self, b: &mut [OD], max_steps: usize, ctl: OdMixedControl, t: bool) -> Result<OdMixed, String> {
        let r = match &self.qd {
            Some(qd) => simd::dispatch(SolveMixedOd {
                qd,
                a: if t { self.at() } else { &self.a },
                ld: self.ld,
                n: self.n,
                b: &mut *b,
                max_steps,
                ctl,
                t,
            }),
            None => OdMixed {
                steps: 0,
                converged: false,
                correction: 0.0,
                fallback: true,
            },
        };
        if r.fallback {
            let lu = self.od()?;
            if t {
                lu.solve_t(b);
            } else {
                lu.solve(b);
            }
        }
        Ok(r)
    }
}

impl SolveMixedOd<'_> {
    /// `solve`'s refinement on the backend S (`solve_t`'s, with A^T's parts in a, where t): b keeps its values on a
    /// fall back
    #[inline(always)]
    fn refine_on<S: Simd>(self) -> OdMixed {
        let SolveMixedOd {
            qd,
            a,
            ld,
            n,
            b,
            max_steps,
            ctl,
            t,
        } = self;
        S::vectorize(
            #[inline(always)]
            move || {
                assert!(b.len() >= n);
                // the quad-double LU's solve of A d = r, or of A^T d = r where t
                let qsolve = |d: &mut [QD]| {
                    if t {
                        qd.solve_t(d);
                    } else {
                        qd.solve_on::<S>(d);
                    }
                };
                let rhs = b[..n].to_vec();
                let mut d: Vec<QD> = rhs.iter().map(|v| v.to_qd()).collect();
                qsolve(&mut d);
                let mut x: Vec<OD> = d.iter().map(|&v| OD::from_qd(v)).collect();
                let (mut steps, mut converged, mut correction, mut fallback) = (0, n == 0, 0.0, false);
                let (mut prev, mut first) = (f64::INFINITY, 0.0);
                while !converged && steps < max_steps {
                    match ctl {
                        OdMixedControl::ResidQd => resid_mixed_qd::<S>(ld, a, &rhs, &x, &mut d),
                        _ => resid_mixed::<S>(ld, a, &rhs, &x, &mut d),
                    }
                    qsolve(&mut d);
                    let max_abs = |v: &mut dyn Iterator<Item = f64>| v.fold(0.0f64, |m, t| m.max(t.abs()));
                    let fin = d.iter().all(|v| v.x.iter().all(|p| p.is_finite()));
                    let dm = max_abs(&mut d.iter().map(|v| v.x[0]));
                    let c = match (fin, dm) {
                        (false, _) => f64::INFINITY,
                        (true, 0.0) => 0.0,
                        (true, _) => dm / max_abs(&mut x.iter().map(|v| v.x[0])),
                    };
                    // a correction that does not contract, or is not finite, is left out; before two corrections
                    // have shown a contraction, ODLu solves instead
                    if c > prev / 2.0 || c == f64::INFINITY {
                        fallback = steps < 2 && ctl == OdMixedControl::None;
                        break;
                    }
                    for (xi, di) in x.iter_mut().zip(&d) {
                        *xi = *xi + OD::from_qd(*di);
                    }
                    steps += 1;
                    correction = c;
                    if steps == 1 {
                        first = c;
                    }
                    // the next correction, at the contraction c / prev, is about c (c / prev)
                    let rho = c / prev;
                    converged = c <= OD::EPS || (prev.is_finite() && c * rho <= OD::EPS);
                    if !converged && prev.is_finite() && ctl == OdMixedControl::None {
                        // ODLu's error: the quad-double LU's (the first correction) times the ratio of the precisions
                        let goal = OD::EPS.max(first * (OD::EPS / QD::EPS));
                        // x's error after the steps left at that contraction, which only falls (rho <= 1/2)
                        let (mut e, mut k) = (c * rho, steps);
                        while e > goal && k < max_steps {
                            e *= rho;
                            k += 1;
                        }
                        if e > goal {
                            fallback = true;
                            break;
                        }
                    }
                    prev = c;
                }
                if !fallback {
                    b[..n].copy_from_slice(&x);
                }
                OdMixed {
                    steps,
                    converged,
                    correction,
                    fallback,
                }
            },
        )
    }
}

/// 8 rows of an octo-double vector of n entries from row i on, as lanes, zero past n
#[inline(always)]
fn od_rows<S: Simd>(v: &[OD], i: usize) -> OV<S> {
    OV::from_lanes(&std::array::from_fn(|t| v.get(i + t).copied().unwrap_or(OD::ZERO)))
}

/// out_i = b_i - sum_k a_ik x_k for the n rows of A, in octo-double and rounded to quad-double: 8 rows at a time on
/// `ODotAcc`, b first and then the columns in order, skipping 8 rows of a column that are zero (A's parts
/// column-major with leading dimension ld, the padding rows zero)
#[inline(always)]
pub(super) fn resid_mixed<S: Simd>(ld: usize, a: &[Vec<f64>; 8], b: &[OD], x: &[OD], out: &mut [QD]) {
    let n = b.len();
    let nx: Vec<OV<S>> = x.iter().map(|&v| OV::splat(-v)).collect();
    for i in (0..n).step_by(8) {
        let mut acc = ODotAcc::<S>::zero().add(od_rows(b, i));
        for (k, xk) in nx.iter().enumerate() {
            let o = k * ld;
            if zero_rows(&a[0][o + i..o + i + 8]) {
                continue;
            }
            acc.add_prod_mut(&load_ov::<S>(std::array::from_fn(|q| &a[q][o..]), i), xk);
        }
        let v = acc.finish();
        for t in 0..8.min(n - i) {
            out[i + t] = v.lane(t).to_qd();
        }
    }
}

/// `resid_mixed` in quad-double, A and x rounded to it: the control `OdMixedControl::ResidQd`
#[inline(always)]
fn resid_mixed_qd<S: Simd>(ld: usize, a: &[Vec<f64>; 8], b: &[OD], x: &[OD], out: &mut [QD]) {
    let n = b.len();
    let nx: Vec<QV<S>> = x.iter().map(|&v| QV::splat(-v.to_qd())).collect();
    for i in (0..n).step_by(8) {
        let mut acc = QDotAcc::<S>::zero().add(od_rows(b, i).to_qv());
        for (k, xk) in nx.iter().enumerate() {
            let o = k * ld;
            acc.add_prod_mut(&load_ov::<S>(std::array::from_fn(|q| &a[q][o..]), i).to_qv(), xk);
        }
        let v = acc.finish();
        for t in 0..8.min(n - i) {
            out[i + t] = v.lane(t);
        }
    }
}

struct SolveMixedOd<'a> {
    qd: &'a QDLu,
    /// A's parts, or A^T's where t
    a: &'a [Vec<f64>; 8],
    ld: usize,
    n: usize,
    b: &'a mut [OD],
    max_steps: usize,
    ctl: OdMixedControl,
    /// solve A^T x = b
    t: bool,
}

impl Kernel for SolveMixedOd<'_> {
    type Output = OdMixed;
    /// ODMixedLu's refinement on the backend S
    #[inline(always)]
    fn run<S: Simd>(self) -> OdMixed {
        self.refine_on::<S>()
    }
}
