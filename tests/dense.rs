//! `dense::inv`, `dense::solve`, `dense::lstsq` and `dense::eigh` on planted problems whose answers are known exactly,
//! the symmetric Pascal matrices P_n (p_ij = C(i + j, i)) at cond(P_n) = 2.8e15, 4.2e16 and 6.4e17 for n = 15, 16,
//! 17: integers with integer inverses and eigenvalues in reciprocal pairs, and D P_n for a diagonal D. Each routine
//! also gives the same bits on every backend this CPU has, and those bits are pinned, so that CI checks them on every
//! target. Each check has a control: the routine's breakage (`InvControl::ResidDd`, `QrControl::TauSign`,
//! `EighControl::SkipPair`) must fail it.
#![allow(clippy::needless_range_loop)]
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::dense::{self, DdMat, EighControl, InvControl, QrControl};
use multidouble::qd::{QdAcc, QD};
use multidouble::simd::{self, Kernel, Simd};

/// the larger of two errors, NaN if either is: a result that is not a number fails every bound (`f64::max` would drop
/// it)
fn worst(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else {
        a.max(b)
    }
}

/// C(n, k) exactly
fn comb(n: u64, k: u64) -> u64 {
    (0..k).fold(1u64, |c, i| c * (n - i) / (i + 1))
}

/// the symmetric Pascal matrix of order n, exact in f64 for n <= 28
fn pascal(n: usize) -> DdMat {
    DdMat::from_fn(n, n, |i, j| DD::from_f64(comb((i + j) as u64, i as u64) as f64))
}

/// P_n^-1 exactly, as P_n = L L^T with l_ij = C(i, j): (L^-1)_ij = (-1)^(i+j) C(i, j), P^-1 = L^-T L^-1
fn pascal_inv(n: usize) -> Vec<Vec<i128>> {
    let li = |i: usize, j: usize| -> i128 {
        if j > i {
            0
        } else {
            let c = comb(i as u64, j as u64) as i128;
            if (i + j).is_multiple_of(2) {
                c
            } else {
                -c
            }
        }
    };
    (0..n)
        .map(|i| (0..n).map(|j| (0..n).map(|k| li(k, i) * li(k, j)).sum()).collect())
        .collect()
}

/// a random rows x cols matrix with double-double entries in [-1, 1)
fn random(rows: usize, cols: usize, r: &mut Rng) -> DdMat {
    DdMat::from_fn(rows, cols, |_, _| DD::new(r.sym(), r.sym() * 1e-17))
}

/// |x - e| / |e| for an exact integer e (|e| < 2^106, so that it and the difference are exact in double-double)
fn rel_to_int(x: DD, e: i128) -> f64 {
    let eh = e as f64;
    let ed = DD::new(eh, (e - eh as i128) as f64);
    ((x - ed).to_f64() / ed.to_f64()).abs()
}

#[test]
fn inverse_of_scaled_pascal_is_known() {
    // A = D P_n, d_i = 1 + i / 7 rounded to f64, is exact in double-double (each entry the product of an f64 and an
    // integer below 2^31), and A^-1 = P_n^-1 D^-1 has the entries (P_n^-1)_ij / d_j, none zero, formed here in
    // quad-double. Stated before the run: refinement to double-double puts every entry within 2^-104 of its value. The
    // control's double-double residual leaves about cond(A) 2^-104 of the largest entry, above that bound for each n.
    // (On P_n itself the control passes: with integer entries and an integer inverse the double-double residual of an
    // X near P_n^-1 is exact.)
    let mut control_misses = 0;
    for n in [15, 16, 17] {
        let d: Vec<f64> = (0..n).map(|i| 1.0 + i as f64 / 7.0).collect();
        let p = pascal(n);
        let a = DdMat::from_fn(n, n, |i, j| p.at(i, j) * DD::from_f64(d[i]));
        let pinv = pascal_inv(n);
        let want = |i: usize, j: usize| QD::from_f64(pinv[i][j] as f64) / QD::from_f64(d[j]);
        let err = |x: &DdMat| -> f64 {
            (0..n)
                .flat_map(|i| (0..n).map(move |j| (i, j)))
                .map(|(i, j)| ((QD::from_dd(x.at(i, j)) - want(i, j)) / want(i, j)).to_f64().abs())
                .fold(0.0, worst)
        };
        let got = dense::inv(&a, dense::MAX_STEPS).unwrap();
        let e = err(&got.x);
        println!(
            "D P_{n}: steps {}, converged {}, max relative entry error {e:.1e}",
            got.steps, got.converged
        );
        assert!(got.converged && e <= DD::EPS, "D P_{n}: {e:e}");
        let bad = dense::inv_control(&a, dense::MAX_STEPS, InvControl::ResidDd).unwrap();
        let be = err(&bad.x);
        println!("  control ResidDd: max relative entry error {be:.1e}");
        control_misses += (be > DD::EPS) as usize;
    }
    assert_eq!(control_misses, 3, "control: the double-double residual passed");
}

#[test]
fn inverse_of_pascal_is_the_integer_inverse() {
    // stated before the run: refinement puts every entry within 2^-104 of the integer it should be
    for n in [15, 16, 17] {
        let want = pascal_inv(n);
        let got = dense::inv(&pascal(n), dense::MAX_STEPS).unwrap();
        let e = (0..n)
            .flat_map(|i| (0..n).map(move |j| (i, j)))
            .map(|(i, j)| rel_to_int(got.x.at(i, j), want[i][j]))
            .fold(0.0, worst);
        println!("P_{n}: steps {}, max relative entry error {e:.1e}", got.steps);
        assert!(got.converged && e <= DD::EPS, "P_{n}: {e:e}");
    }
}

#[test]
fn inverse_rejects_singular_and_non_square() {
    let ones = DdMat::from_fn(3, 3, |_, _| DD::ONE);
    assert!(dense::inv(&ones, 4).is_err());
    assert!(dense::inv(&DdMat::zeros(3, 2), 4).is_err());
    let e = dense::inv(&DdMat::zeros(0, 0), 4).unwrap();
    assert!(e.converged && e.steps == 0 && e.x.rows == 0);
}

#[test]
fn solve_recovers_a_planted_solution() {
    // A = D P_n as in `inverse_of_scaled_pascal_is_known`, x_i = (-1)^i (i + 1) and b = A x, exact in double-double
    // (b_i the product of the f64 d_i and the integer (P_n x)_i, below 2^53). Stated before the run: refinement puts
    // every entry of x within 2^-104 of its integer. The LU's solution alone (max_steps = 0) and the control's
    // double-double residual leave about cond(A) 2^-104, above that bound for each n.
    let (mut lu_misses, mut control_misses) = (0, 0);
    for n in [15, 16, 17] {
        let d: Vec<f64> = (0..n).map(|i| 1.0 + i as f64 / 7.0).collect();
        let p = pascal(n);
        let a = DdMat::from_fn(n, n, |i, j| p.at(i, j) * DD::from_f64(d[i]));
        let want: Vec<i128> = (0..n)
            .map(|i| if i % 2 == 0 { i as i128 + 1 } else { -(i as i128) - 1 })
            .collect();
        let b: Vec<DD> = (0..n)
            .map(|i| {
                let pi: i128 = (0..n).map(|j| comb((i + j) as u64, i as u64) as i128 * want[j]).sum();
                assert!(pi.unsigned_abs() < 1 << 53);
                DD::from_f64(d[i]) * DD::from_f64(pi as f64)
            })
            .collect();
        let err = |x: &[DD]| (0..n).map(|i| rel_to_int(x[i], want[i])).fold(0.0, worst);
        let got = dense::solve(&a, &b, dense::MAX_STEPS).unwrap();
        let e = err(&got.x);
        println!(
            "D P_{n}: steps {}, converged {}, max relative entry error {e:.1e}",
            got.steps, got.converged
        );
        assert!(got.converged && e <= DD::EPS, "D P_{n}: {e:e}");
        let lu = dense::solve(&a, &b, 0).unwrap();
        let le = err(&lu.x);
        let bad = dense::solve_control(&a, &b, dense::MAX_STEPS, InvControl::ResidDd).unwrap();
        let be = err(&bad.x);
        println!("  the LU alone: {le:.1e}; control ResidDd: {be:.1e}");
        assert_eq!(lu.steps, 0);
        lu_misses += (le > DD::EPS) as usize;
        control_misses += (be > DD::EPS) as usize;
    }
    assert_eq!(
        lu_misses, 3,
        "the LU's solution alone met the bound, which then tests nothing"
    );
    assert_eq!(control_misses, 3, "control: the double-double residual passed");
}

#[test]
fn solve_rejects_singular_non_square_and_a_short_b() {
    let ones = DdMat::from_fn(3, 3, |_, _| DD::ONE);
    assert!(dense::solve(&ones, &[DD::ONE; 3], 4).is_err());
    assert!(dense::solve(&DdMat::zeros(3, 2), &[DD::ONE; 3], 4).is_err());
    assert!(dense::solve(&DdMat::eye(3), &[DD::ONE; 2], 4).is_err());
    let e = dense::solve(&DdMat::zeros(0, 0), &[], 4).unwrap();
    assert!(e.converged && e.steps == 0 && e.x.is_empty());
}

/// sum_k a_ik x_k - b_i in quad-double: exact for these integer problems up to quad-double rounding
fn resid(a: &DdMat, x: &[DD], b: &[DD]) -> Vec<QD> {
    (0..a.rows)
        .map(|i| {
            let mut s = QdAcc::zero().add(-QD::from_dd(b[i]));
            for k in 0..a.cols {
                s = s.add_prod(QD::from_dd(a.at(i, k)), QD::from_dd(x[k]));
            }
            s.finish()
        })
        .collect()
}

#[test]
fn least_squares_recovers_a_planted_solution() {
    // stated before the run: A = the first n columns of P_m, b = A x* for integer x*, so x* is the least-squares
    // solution with a zero residual; refinement puts each x_k within 2^-104 of x*_k and the residual within 2^-104 of
    // |b|. The control's reflectors with the wrong sign fail it.
    let mut control_misses = 0;
    for (m, n) in [(20, 12), (24, 14), (28, 16)] {
        let p = pascal(m);
        let a = DdMat::from_fn(m, n, |i, j| p.at(i, j));
        let xs: Vec<i128> = (0..n as i128).map(|k| (k % 5) - 2 + (k == 0) as i128).collect();
        let b: Vec<DD> = (0..m)
            .map(|i| {
                let s: i128 = (0..n).map(|k| a.at(i, k).hi as i128 * xs[k]).sum();
                DD::new(s as f64, (s - s as f64 as i128) as f64)
            })
            .collect();
        let bmax = b.iter().map(|v| v.hi.abs()).fold(0.0, worst);
        let check = |x: &[DD], r: &[DD]| -> (f64, f64) {
            let ex = (0..n)
                .map(|k| (x[k] - DD::from_f64(xs[k] as f64)).to_f64().abs())
                .fold(0.0, worst);
            let er = r.iter().map(|v| v.hi.abs()).fold(0.0, worst) / bmax;
            (ex, er)
        };
        let got = dense::lstsq(&a, &b, false, dense::MAX_STEPS).unwrap();
        let (ex, er) = check(&got.x, &got.resid);
        let q = resid(&a, &got.x, &b);
        let rr = q.iter().map(|v| v.to_f64().abs()).fold(0.0, worst) / bmax;
        println!(
            "P_{m}[:, :{n}]: steps {}, x error {ex:.1e}, residual {er:.1e} (b - A x in qd {rr:.1e})",
            got.steps
        );
        assert!(
            got.converged && ex <= DD::EPS && er <= DD::EPS && rr <= DD::EPS,
            "{m} x {n}"
        );
        let bad = dense::lstsq_control(&a, &b, false, dense::MAX_STEPS, QrControl::TauSign).unwrap();
        let (bx, br) = check(&bad.x, &bad.resid);
        println!("  control TauSign: x error {bx:.1e}, residual {br:.1e}");
        control_misses += (bx > DD::EPS || br > DD::EPS) as usize;
    }
    assert_eq!(control_misses, 3, "control: the wrong reflector sign passed");
}

#[test]
fn qr_rejects_wide_and_dependent() {
    assert!(dense::Qr::factor(&DdMat::zeros(2, 3)).is_err());
    let mut a = DdMat::zeros(4, 2);
    a.set(0, 0, DD::ONE);
    a.set(0, 1, DD::from_f64(2.0));
    assert!(dense::lstsq(&a, &[DD::ONE; 4], false, 4).is_err());
    assert!(dense::lstsq(&DdMat::eye(3), &[DD::ONE; 2], false, 4).is_err());
}

#[test]
fn eigenvalues_of_pascal_come_in_reciprocal_pairs() {
    // stated before the run: the Rayleigh quotients carry relative errors far below 2^-104, so each product
    // w_k w_(n-1-k) of the ascending eigenvalues is 1 within 2^-102 (two roundings to double-double and the product's),
    // and |A v - w v| is within n 2^-104 max|a_ij| of zero for each pair, and V^T V within n 2^-104 of I (Jacobi's
    // rotations are orthogonal to that), which rules out zero vectors and repeated ones. The control leaves the last pair unrotated, so
    // its two diagonal entries are not eigenvalues.
    let mut control_misses = 0;
    for n in [15, 16, 17] {
        let a = pascal(n);
        let amax = a.at(n - 1, n - 1).hi;
        let pairs = |e: &dense::Eigh| -> f64 {
            (0..n)
                .map(|k| (e.w[k] * e.w[n - 1 - k] - DD::ONE).to_f64().abs())
                .fold(0.0, worst)
        };
        let got = dense::eigh(&a, dense::MAX_SWEEPS).unwrap();
        let pe = pairs(&got);
        let (mut res, mut norm) = (0.0f64, 0.0f64);
        for k in 0..n {
            let v: Vec<DD> = (0..n).map(|i| got.v.at(i, k)).collect();
            // v_j^T v_k - [j == k] for every j: unit length and orthogonal to the others, so that n copies of one
            // eigenpair fail
            for j in 0..n {
                let vj = (0..n).fold(QdAcc::zero(), |s, i| {
                    s.add_prod(QD::from_dd(got.v.at(i, j)), QD::from_dd(v[i]))
                });
                let want = if j == k { QD::ONE } else { QD::ZERO };
                norm = worst(norm, (vj.finish() - want).to_f64().abs());
            }
            let wv: Vec<DD> = v.iter().map(|&x| got.w[k] * x).collect();
            res = worst(
                res,
                resid(&a, &v, &wv).iter().map(|q| q.to_f64().abs()).fold(0.0, worst),
            );
        }
        println!(
            "P_{n}: sweeps {}, w_0 {:.3e}, reciprocal pairs within {pe:.1e}, |A v - w v| {:.1e} of max|a|, \
             |V^T V - I| {norm:.1e}",
            got.sweeps,
            got.w[0].hi,
            res / amax
        );
        assert!(
            got.converged && pe <= 4.0 * DD::EPS && res <= n as f64 * DD::EPS * amax && norm <= n as f64 * DD::EPS,
            "P_{n}"
        );
        let bad = dense::eigh_control(&a, dense::MAX_SWEEPS, EighControl::SkipPair).unwrap();
        let bp = pairs(&bad);
        println!("  control SkipPair: reciprocal pairs within {bp:.1e}");
        control_misses += (bp > 4.0 * DD::EPS) as usize;
    }
    assert_eq!(control_misses, 3, "control: the skipped pair passed");
}

#[test]
fn eigh_handles_degenerate_matrices() {
    // a diagonal matrix needs no rotation; a zero diagonal and a rank-one matrix converge
    let d = DdMat::from_fn(4, 4, |i, j| {
        if i == j {
            DD::from_f64([3.0, -1.0, 2.0, 0.0][i])
        } else {
            DD::ZERO
        }
    });
    let e = dense::eigh(&d, dense::MAX_SWEEPS).unwrap();
    assert_eq!(e.sweeps, 1);
    assert_eq!(e.w.iter().map(|w| w.hi).collect::<Vec<_>>(), [-1.0, 0.0, 2.0, 3.0]);
    let swap = DdMat::from_fn(2, 2, |i, j| if i != j { DD::ONE } else { DD::ZERO });
    let e = dense::eigh(&swap, dense::MAX_SWEEPS).unwrap();
    assert!(e.converged && e.w[0] == -DD::ONE && e.w[1] == DD::ONE);
    let ones = DdMat::from_fn(5, 5, |_, _| DD::ONE);
    let e = dense::eigh(&ones, dense::MAX_SWEEPS).unwrap();
    assert!(e.converged && (e.w[4] - DD::from_f64(5.0)).to_f64().abs() <= 4.0 * DD::EPS);
    assert!(e.w[..4].iter().all(|w| w.hi.abs() <= 4.0 * DD::EPS));
    assert!(dense::eigh(&DdMat::zeros(2, 3), 4).is_err());
}

/// The three routines' outputs on fixed inputs, as bits (with the steps, sweeps and flags), on the backend S. nudge:
/// one input entry one ulp up, for the pins' control.
#[derive(Clone)]
struct Bits {
    nudge: bool,
}

impl Kernel for Bits {
    type Output = Vec<Vec<u64>>;
    fn run<S: Simd>(self) -> Vec<Vec<u64>> {
        let mut r = Rng(1166);
        let nudge = |m: &mut DdMat| {
            if self.nudge {
                m.hi[0] = m.hi[0].next_up();
            }
        };
        let dd = |w: &mut Vec<u64>, v: DD| w.extend([v.hi.to_bits(), v.lo.to_bits()]);
        let mat = |w: &mut Vec<u64>, m: &DdMat| w.extend(m.hi.iter().chain(&m.lo).map(|v| v.to_bits()));
        let mut out = vec![Vec::new(); 4];
        for n in [13, 17] {
            let mut a = if n == 17 { pascal(n) } else { random(n, n, &mut r) };
            nudge(&mut a);
            let x = dense::inv_on::<S>(&a, dense::MAX_STEPS, InvControl::None).unwrap();
            mat(&mut out[0], &x.x);
            out[0].extend([x.steps as u64, x.converged as u64, x.correction.to_bits()]);
        }
        for (m, n) in [(21, 7), (40, 13)] {
            let mut a = random(m, n, &mut r);
            nudge(&mut a);
            let b: Vec<DD> = (0..m).map(|_| DD::new(r.sym(), r.sym() * 1e-17)).collect();
            let l = dense::lstsq_on::<S>(&a, &b, true, dense::MAX_STEPS, QrControl::None).unwrap();
            for v in l.x.iter().chain(&l.resid) {
                dd(&mut out[1], *v);
            }
            mat(&mut out[1], &l.r);
            mat(&mut out[1], l.cov.as_ref().unwrap());
            out[1].extend([l.steps as u64, l.converged as u64, l.correction.to_bits()]);
        }
        for n in [12, 16] {
            let mut a = if n == 16 {
                pascal(n)
            } else {
                let g = random(n, n, &mut r);
                DdMat::from_fn(n, n, |i, j| g.at(i, j) + g.at(j, i))
            };
            nudge(&mut a);
            let e = dense::eigh_on::<S>(&a, dense::MAX_SWEEPS, EighControl::None).unwrap();
            for v in &e.w {
                dd(&mut out[2], *v);
            }
            mat(&mut out[2], &e.v);
            out[2].extend([e.sweeps as u64, e.converged as u64]);
        }
        for n in [13, 17] {
            let mut a = if n == 17 { pascal(n) } else { random(n, n, &mut r) };
            nudge(&mut a);
            let b: Vec<DD> = (0..n).map(|_| DD::new(r.sym(), r.sym() * 1e-17)).collect();
            let x = dense::solve_on::<S>(&a, &b, dense::MAX_STEPS, InvControl::None).unwrap();
            for v in &x.x {
                dd(&mut out[3], *v);
            }
            out[3].extend([x.steps as u64, x.converged as u64, x.correction.to_bits()]);
        }
        out
    }
}

/// Every backend this CPU has gives the same bits, and they are pinned (recorded on NEON; CI checks them on x86-64
/// with SSE2, AVX2 and AVX-512, on the portable backend and on every other target). Control (`assert_pinned`'s):
/// one ulp of one input changes each hash.
#[test]
fn dense_results_are_the_same_bits_everywhere() {
    let runs = simd::for_each_available(Bits { nudge: false });
    for (name, w) in &runs[1..] {
        assert!(*w == runs[0].1, "{name} differs from {}", runs[0].0);
    }
    println!("backends: {:?}", runs.iter().map(|(n, _)| *n).collect::<Vec<_>>());
    let nudged = simd::dispatch(Bits { nudge: true });
    common::assert_pinned(
        &["inv", "lstsq", "eigh", "solve"],
        &runs[0].1,
        &nudged,
        &[
            0x809f_afde_d013_2a7f,
            0xb8b9_50bf_1df2_84b7,
            0x51db_ac33_3ec7_2d7f,
            0x199f_c0d9_b976_b295,
        ],
    );
}

/// 2^k for a normal power, from its bits (`powi` may overflow on its way to a small one)
fn p2(k: i32) -> f64 {
    f64::from_bits(((1023 + k) as u64) << 52)
}

/// the n x n diagonal matrix of d
fn diag(d: &[f64]) -> DdMat {
    DdMat::from_fn(d.len(), d.len(), |i, j| DD::from_f64(if i == j { d[i] } else { 0.0 }))
}

#[test]
fn ranges_near_overflow_and_underflow() {
    // the inverse of 2^-1030 (the subnormal from its bits) is 2^1030, past f64's range: an error, not a non-finite
    // result reported converged
    let tiny = diag(&[f64::from_bits(1 << 44)]);
    assert!(dense::inv(&tiny, dense::MAX_STEPS).is_err());
    // [[M, M], [-M/2, M]], M = 1.5 2^1023: the LU's update overflows on A as it is, so inv falls back to A scaled
    let m = 1.5 * p2(1023);
    let big = DdMat::from_fn(2, 2, |i, j| DD::from_f64([[m, m], [-m / 2.0, m]][i][j]));
    let x = dense::inv(&big, dense::MAX_STEPS).unwrap();
    // A^-1 = [[1, -1], [1/2, 1]] / (1.5 M), within the subnormal range's precision
    let want = [[1.0, -1.0], [0.5, 1.0]];
    for i in 0..2 {
        for j in 0..2 {
            let e = (x.x.at(i, j).hi * 1.5 * m - want[i][j]).abs();
            assert!(e <= 1e-13, "({i}, {j}): {e:e}");
        }
    }
    // entries spanning most of the range, which a common scale would round to zero, run as they are
    let x = dense::inv(&diag(&[p2(1023), p2(-1000)]), dense::MAX_STEPS).unwrap();
    assert!(x.x.at(0, 0) == DD::from_f64(p2(-1022) / 2.0) && x.x.at(1, 1) == DD::from_f64(p2(1000)));
    let x = dense::inv(&diag(&[p2(500), p2(-540)]), dense::MAX_STEPS).unwrap();
    assert!(x.x.at(0, 0) == DD::from_f64(p2(-500)) && x.x.at(1, 1) == DD::from_f64(p2(540)));
    // a power of two scaling A scales A^-1 bit for bit where every part stays normal
    let p = pascal(15);
    let s = DdMat::from_fn(15, 15, |i, j| p.at(i, j).mul_pwr2(p2(400)));
    let (xp, xs) = (dense::inv(&p, 10).unwrap().x, dense::inv(&s, 10).unwrap().x);
    assert!((0..15).all(|i| (0..15).all(|j| xs.at(i, j) == xp.at(i, j).mul_pwr2(p2(-400)))));

    // the reflector of [2^1023, 2^1023]^T, whose x_0 - beta would overflow unscaled: x = 1 for b = A
    let col = DdMat::from_fn(2, 1, |_, _| DD::from_f64(p2(1023)));
    let l = dense::lstsq(&col, &[DD::from_f64(p2(1023)); 2], false, dense::MAX_STEPS).unwrap();
    assert!((l.x[0] - DD::ONE).to_f64().abs() <= DD::EPS, "{:?}", l.x);
    // the update of the trailing column [M, M/2] by the reflector of [0, 1] overflows unscaled; R = [[-1, -M/2], [0,
    // -M]] from the scaled factorization
    let a = DdMat::from_fn(2, 2, |i, j| DD::from_f64([[0.0, m], [1.0, m / 2.0]][i][j]));
    let r = dense::Qr::factor(&a).unwrap().r;
    assert!(
        r.at(0, 0).hi == -1.0 && r.at(0, 1).hi == -m / 2.0 && r.at(1, 1).hi == -m,
        "{r:?}"
    );
    // a residual entry far below b's largest: r = [0, 2^-1000] for A = [1, 0]^T, b = [2^1023, 2^-1000]
    let e1 = DdMat::from_fn(2, 1, |i, _| DD::from_f64(if i == 0 { 1.0 } else { 0.0 }));
    let l = dense::lstsq(&e1, &[DD::from_f64(p2(1023)), DD::from_f64(p2(-1000))], false, 10).unwrap();
    assert!(l.x == [DD::from_f64(p2(1023))] && l.resid == [DD::ZERO, DD::from_f64(p2(-1000))]);
    // (A^T A)^-1 = diag(2^-1000, 2^200) for A = diag(2^500, 2^-100)
    let l = dense::lstsq(&diag(&[p2(500), p2(-100)]), &[DD::ONE; 2], true, 10).unwrap();
    let c = l.cov.unwrap();
    assert!(
        c.at(0, 0).hi == p2(-1000) && c.at(1, 1).hi == p2(200) && c.at(0, 1).hi == 0.0,
        "{c:?}"
    );
    // x = [1, 2^-100] for A = 2^1023 I and b = [2^1023, 2^923], without a scale that would round 2^-100 away
    let l = dense::lstsq(
        &diag(&[p2(1023), p2(1023)]),
        &[DD::from_f64(p2(1023)), DD::from_f64(p2(923))],
        false,
        10,
    );
    assert_eq!(l.unwrap().x, [DD::ONE, DD::from_f64(p2(-100))]);

    // the rotation of [[0, M], [M, 0]], M = 2^1023, whose 2 a_pq would overflow: eigenvalues -M and M
    let mm = p2(1023);
    let e = DdMat::from_fn(2, 2, |i, j| DD::from_f64(if i == j { 0.0 } else { mm }));
    let r = dense::eigh(&e, dense::MAX_SWEEPS).unwrap();
    assert!(r.converged && r.v.is_finite());
    assert!((r.w[1].hi / mm - 1.0).abs() <= 4.0 * DD::EPS && (r.w[0].hi / mm + 1.0).abs() <= 4.0 * DD::EPS);
    // [[0, 2^-20], [2^-20, M]], whose theta = M / 2^-19 would overflow: eigenvalues M and about -2^-1063
    let e = DdMat::from_fn(2, 2, |i, j| DD::from_f64([[0.0, p2(-20)], [p2(-20), mm]][i][j]));
    let r = dense::eigh(&e, dense::MAX_SWEEPS).unwrap();
    assert!(
        r.converged && r.v.is_finite() && r.w[1].hi == mm && r.w[0].hi < 0.0,
        "{r:?}"
    );
    // theta = 2^1023 by the old formula, whose double would overflow
    let e = DdMat::from_fn(2, 2, |i, j| DD::from_f64([[0.0, 0.5], [0.5, mm]][i][j]));
    let r = dense::eigh(&e, dense::MAX_SWEEPS).unwrap();
    assert!(r.converged && r.w[1].hi == mm && r.w[0].hi < 0.0 && r.v.is_finite());

    // subnormal pairs, u the least: for [[-u, u], [u, u]] the halves of the diagonal difference would round to zero,
    // giving theta = 0 for 1 and a 45 degree rotation for 22.5; the eigenvectors of [[-1, 1], [1, 1]] are (-0.92388,
    // 0.38268) and (0.38268, 0.92388), and the eigenvalues -sqrt(2) u and sqrt(2) u round to -u and u
    let u = f64::from_bits(1);
    let e = DdMat::from_fn(2, 2, |i, j| DD::from_f64(if i + j == 0 { -u } else { u }));
    let r = dense::eigh(&e, dense::MAX_SWEEPS).unwrap();
    // cos(pi/8) = sqrt(2 + sqrt 2) / 2, in quad-double
    let two = QD::from_f64(2.0);
    let c = ((two + two.sqrt()).sqrt() * QD::from_f64(0.5)).to_f64();
    assert!(
        r.converged && (r.v.at(1, 1).hi - c).abs() <= 1e-15 && (r.v.at(0, 0).hi - c).abs() <= 1e-15,
        "{r:?}"
    );
    assert!(r.w[0].hi == -u && r.w[1].hi == u, "{r:?}");
    // [[0, u], [u, 0]]: the products of the Rayleigh quotient, about 0.707 u each, would round to u and give 2u
    let e = DdMat::from_fn(2, 2, |i, j| DD::from_f64(if i == j { 0.0 } else { u }));
    let r = dense::eigh(&e, dense::MAX_SWEEPS).unwrap();
    assert!(r.w[0].hi == -u && r.w[1].hi == u, "{r:?}");

    // sizes whose storage does not fit, and entries outside the matrix
    assert!(DdMat::from_rows(usize::MAX, 2, &[], &[]).is_err());
    // storage of more than isize::MAX bytes, the most a Vec holds: refused for its size before the arrays' lengths are
    // compared, as a 32-bit target with arrays of that length needs
    let err = DdMat::from_rows(8, isize::MAX as usize / 64 + 1, &[], &[]).unwrap_err();
    assert!(err.contains("do not fit"), "{err}");
    // empty matrices of a huge dimension: no work per row or column, and f is not called
    let huge = 1usize << (usize::BITS - 4);
    let z = DdMat::from_rows(huge, 0, &[], &[]).unwrap();
    assert!(z.rows == huge && z.to_rows().0.is_empty());
    let z = DdMat::from_fn(0, huge, |_, _| panic!("f called for an empty matrix"));
    assert!(z.cols == huge && z.hi.is_empty());
    let caught = std::panic::catch_unwind(|| DdMat::zeros(8, 1 << (usize::BITS - 3)));
    assert!(caught.is_err(), "zeros past usize");
    let caught = std::panic::catch_unwind(|| DdMat::eye(8).set(8, 0, DD::ONE));
    assert!(caught.is_err(), "set past the rows");
    let caught = std::panic::catch_unwind(|| DdMat::eye(7).at(7, 0));
    assert!(caught.is_err(), "at in the padding");
}
