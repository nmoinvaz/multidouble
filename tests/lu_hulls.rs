//! The row hulls of the blocked LUs on staircase matrices, where most interchanges and updates touch only zeros.
//!
//! Pass criteria, fixed before the first run: on block-bidiagonal matrices bordered by a row block on the first and
//! last block columns, with and without negative zeros among the structural zeros, the blocked double-double factors
//! equal the unblocked ones as numbers in every entry, serial and parallel factors are bitwise equal, and the
//! double-double, quad-double and f64 solves have backward errors below 1e-28, 1e-28 and 1e-12 (the quad-double
//! factors of double-double data, and serial and parallel quad-double factors bitwise equal too). The same holds for
//! a matrix whose first pivot lies far below its panel (`far_pivot`). The control (`hull_control`, feature `mutate`)
//! leaves the hulls ungrown by the updates; it must break the equality (or the factorization) and push every backward
//! error above 1e-6 on the staircase, and the double-double and f64 ones on `far_pivot`.
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::linalg::{DDLu, QDLu};
use multidouble::qd::QD;

/// a staircase matrix of k blocks of m columns (n = k m, ld a multiple of 8): block row i on block columns i and
/// i + 1, the last on block columns 0 and k - 1; where neg, every fifth structural zero of the block row two below a
/// block column a negative zero (which widens the column's hull)
fn staircase(m: usize, k: usize, seed: u64, neg: bool) -> (usize, usize, Vec<f64>, Vec<f64>) {
    let n = m * k;
    let ld = n.next_multiple_of(8);
    let mut r = Rng(seed);
    let (mut hi, mut lo) = (vec![0.0f64; ld * n], vec![0.0f64; ld * n]);
    let mut z = 0;
    for j in 0..n {
        for i in 0..n {
            let (bi, bj) = (i / m, j / m);
            let on = if bi + 1 < k {
                bj == bi || bj == bi + 1
            } else {
                bj == 0 || bj == k - 1
            };
            if on {
                let d = r.dd(2);
                (hi[j * ld + i], lo[j * ld + i]) = (d.hi, d.lo);
            } else {
                z += 1;
                if neg && bi == bj + 2 && z % 5 == 0 {
                    hi[j * ld + i] = -0.0;
                }
            }
        }
    }
    (n, ld, hi, lo)
}

/// the matrix of order 128 with ones on the diagonal but A[70][70] = 2, and A[100][0] = 10, A[0][40] = 0.5 and
/// A[40][70] = 1: the first pivot, row 100, lies far below its panel, and its interchange moves column 40's entry from
/// row 0 to row 100, an unaligned row past that column's hull, whose multiplier the second panel's trailing update
/// must still apply
fn far_pivot() -> (usize, usize, Vec<f64>, Vec<f64>) {
    let (n, ld) = (128, 128);
    let mut hi = vec![0.0f64; ld * n];
    for i in 0..n {
        hi[i * ld + i] = 1.0;
    }
    hi[100] = 10.0;
    hi[40 * ld] = 0.5;
    hi[70 * ld + 40] = 1.0;
    hi[70 * ld + 70] = 2.0;
    (n, ld, hi, vec![0.0; ld * n])
}

fn entry(hi: &[f64], lo: &[f64], ld: usize, i: usize, j: usize) -> DD {
    DD::new(hi[j * ld + i], lo[j * ld + i])
}

/// max_i |A x - b|_i / (|A| |x| + |b|)_i, in f64
fn backward(n: usize, ld: usize, hi: &[f64], lo: &[f64], x: &[DD], b: &[DD]) -> f64 {
    (0..n)
        .map(|i| {
            let (mut s, mut d) = (DD::ZERO - b[i], b[i].hi.abs());
            for (j, &xj) in x.iter().enumerate().take(n) {
                let a = entry(hi, lo, ld, i, j);
                s = s + a * xj;
                d += (a.hi * xj.hi).abs();
            }
            s.hi.abs() / d
        })
        .fold(0.0, f64::max)
}

fn factors(lu: &DDLu) -> Vec<u64> {
    lu.hi.iter().chain(&lu.lo).map(|x| x.to_bits()).collect()
}

/// the quad-double backward error of the factors of (hi, lo) as quad-double data, and that par gives the same bits;
/// infinite when the factorization fails
fn check_qd(n: usize, ld: usize, hi: &[f64], lo: &[f64], b: &[DD], par_too: bool) -> f64 {
    let c = || [hi.to_vec(), lo.to_vec(), vec![0.0; hi.len()], vec![0.0; hi.len()]];
    let Ok(lu) = QDLu::factor(n, ld, c(), false) else {
        return f64::INFINITY;
    };
    if par_too {
        let p = QDLu::factor(n, ld, c(), true).unwrap();
        assert!(p.c == lu.c && p.perm == lu.perm, "qd: par and serial differ");
    }
    let q = |d: DD| QD {
        x: [d.hi, d.lo, 0.0, 0.0],
    };
    let mut x: Vec<QD> = b.iter().map(|&d| q(d)).collect();
    lu.solve(&mut x);
    (0..n)
        .map(|i| {
            let (mut s, mut d) = (-q(b[i]), b[i].hi.abs());
            for (j, &xj) in x.iter().enumerate().take(n) {
                let a = q(entry(hi, lo, ld, i, j));
                s = s + a * xj;
                d += (a.x[0] * xj.x[0]).abs();
            }
            s.x[0].abs() / d
        })
        .fold(0.0, f64::max)
}

/// (blocked equals unblocked as numbers, dd backward error, f64 backward error, qd backward error), and that par
/// gives the same bits
fn check(m: usize, k: usize, seed: u64, neg: bool) -> (bool, f64, f64, f64) {
    let (n, ld, hi, lo) = staircase(m, k, seed, neg);
    check_on(n, ld, &hi, &lo)
}

/// `check` on the matrix (hi, lo) of order n
fn check_on(n: usize, ld: usize, hi: &[f64], lo: &[f64]) -> (bool, f64, f64, f64) {
    let b: Vec<DD> = (0..n).map(|i| DD::new((i % 7) as f64 - 3.0, 0.0)).collect();
    let (Ok(blocked), Ok(f)) = (
        DDLu::factor(n, ld, hi.to_vec(), lo.to_vec(), false),
        DDLu::factor_f64(n, ld, hi.to_vec(), false),
    ) else {
        return (false, f64::INFINITY, f64::INFINITY, f64::INFINITY);
    };
    let unblocked = DDLu::factor_unblocked(n, ld, hi.to_vec(), lo.to_vec(), false).unwrap();
    let same = blocked.perm == unblocked.perm
        && blocked.hi.iter().zip(&unblocked.hi).all(|(u, v)| u == v)
        && blocked.lo.iter().zip(&unblocked.lo).all(|(u, v)| u == v);
    let mut x = b.clone();
    blocked.solve(&mut x);
    let dd = backward(n, ld, hi, lo, &x, &b);
    let mut y = b.clone();
    f.solve(&mut y);
    let f64e = backward(n, ld, hi, &vec![0.0; lo.len()], &y, &b);
    let par_too = !cfg!(feature = "mutate") || !multidouble_hulls_broken();
    let qd = check_qd(n, ld, hi, lo, &b, par_too);
    if par_too {
        let p = DDLu::factor(n, ld, hi.to_vec(), lo.to_vec(), true).unwrap();
        assert_eq!(factors(&p), factors(&blocked), "dd: par and serial differ");
        let pf = DDLu::factor_f64(n, ld, hi.to_vec(), true).unwrap();
        assert_eq!(factors(&pf), factors(&f), "f64: par and serial differ");
    }
    (same, dd, f64e, qd)
}

#[cfg(feature = "mutate")]
fn multidouble_hulls_broken() -> bool {
    BROKEN.with(|b| b.get())
}
#[cfg(not(feature = "mutate"))]
fn multidouble_hulls_broken() -> bool {
    false
}
#[cfg(feature = "mutate")]
thread_local!(static BROKEN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });

#[test]
fn staircase_factors_skip_only_zeros() {
    for (m, k, seed, neg) in [
        (13, 15, 1, false),
        (13, 15, 1, true),
        (16, 12, 2, true),
        (9, 30, 3, false),
        (24, 9, 4, true),
    ] {
        let (same, dd, f, q) = check(m, k, seed, neg);
        assert!(same, "m {m} k {k}: blocked and unblocked factors differ");
        assert!(q < 1e-28, "m {m} k {k}: qd backward error {q:e}");
        assert!(dd < 1e-28, "m {m} k {k}: dd backward error {dd:e}");
        assert!(f < 1e-12, "m {m} k {k}: f64 backward error {f:e}");
    }
}

#[cfg(feature = "mutate")]
#[test]
fn staircase_control_fires() {
    use multidouble::linalg::hull_control;
    BROKEN.with(|b| b.set(true));
    hull_control::set(true);
    let (same, dd, f, q) = check(13, 15, 1, false);
    hull_control::set(false);
    BROKEN.with(|b| b.set(false));
    assert!(!same, "the control left the factors equal");
    assert!(
        dd > 1e-6 && f > 1e-6 && q > 1e-6,
        "the control left the backward errors at {dd:e}, {f:e} and {q:e}"
    );
}

#[test]
fn far_pivot_reaches_an_unaligned_row() {
    let (n, ld, hi, lo) = far_pivot();
    let (same, dd, f, q) = check_on(n, ld, &hi, &lo);
    assert!(same, "blocked and unblocked factors differ");
    assert!(q < 1e-28, "qd backward error {q:e}");
    assert!(dd < 1e-28, "dd backward error {dd:e}");
    assert!(f < 1e-12, "f64 backward error {f:e}");
}

#[cfg(feature = "mutate")]
#[test]
fn far_pivot_control_fires() {
    use multidouble::linalg::hull_control;
    let (n, ld, hi, lo) = far_pivot();
    BROKEN.with(|b| b.set(true));
    hull_control::set(true);
    let (same, dd, f, _) = check_on(n, ld, &hi, &lo);
    hull_control::set(false);
    BROKEN.with(|b| b.set(false));
    assert!(!same, "the control left the factors equal");
    assert!(
        dd > 1e-6 && f > 1e-6,
        "the control left the backward errors at {dd:e} and {f:e}"
    );
}
