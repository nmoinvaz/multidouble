//! `ODLu`, the dense octo-double LU: solves and transpose solves against planted solutions, with right-hand sides
//! formed in exact arithmetic (`exact::Dy`) and rounded to eight parts, and the exact residual; the error against the
//! condition number from 1 to 1e30 (A = H1 D H2, Householder reflectors and a graded diagonal), where the quad-double
//! LU of the same system misses; the componentwise backward error of badly scaled systems on the blocked path; the
//! lanes against the scalar updates and the parallel update against the serial one, bit for bit; zero, sparse, singular
//! and non-finite inputs; and the pinned bits of a solve. `ODMixedLu`, its quad-double LU refined in octo-double:
//! the error against A^-1 b and ODLu's, at conditions up to 1e40, and its fall back to ODLu. Each accuracy check has a
//! control.
#![allow(clippy::needless_range_loop)]
mod common;
use common::Rng;
use multidouble::exact::Dy;
use multidouble::linalg::{
    ld_for, ODLu, ODMixedLu, OdLuControl, OdMixed, OdMixedControl, QDLu, OD_BLOCKED_MIN, OD_REFINE_STEPS,
};
use multidouble::od::{OdAcc, OD};
use multidouble::qd::QD;

/// an octo-double h (1 + O(2^-53)) with all eight parts in use
fn od_of(r: &mut Rng, h: f64) -> OD {
    let mut x = [0.0; 8];
    x[0] = h;
    for i in 1..8 {
        x[i] = x[i - 1] * 2f64.powi(-53) * r.sym();
    }
    OD::new(x)
}

/// a random octo-double in [-1, 1) with all eight parts in use
fn rand_od(r: &mut Rng) -> OD {
    let h = r.sym();
    od_of(r, h)
}

/// a random n x n octo-double matrix in eight parts, column-major with leading dimension ld_for(n), made well
/// conditioned by a diagonal shift
fn matrix_od(n: usize, r: &mut Rng) -> (usize, [Vec<f64>; 8]) {
    let ld = ld_for(n);
    let mut c: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; ld * n]);
    for j in 0..n {
        for i in 0..n {
            let mut v = rand_od(r);
            if i == j {
                v = v + OD::from_f64(2.0 + (n as f64).sqrt());
            }
            for q in 0..8 {
                c[q][j * ld + i] = v.x[q];
            }
        }
    }
    (ld, c)
}

/// entry k (column-major) of a matrix in eight parts
fn entry(c: &[Vec<f64>; 8], k: usize) -> OD {
    OD {
        x: std::array::from_fn(|q| c[q][k]),
    }
}

/// eight parts of a dyadic by greedy round-to-nearest
fn greedy8(d: &Dy) -> OD {
    let mut r = d.clone();
    let mut x = [0.0; 8];
    for xi in x.iter_mut() {
        let c = r.to_f64();
        if c == 0.0 {
            break;
        }
        *xi = c;
        r = r.sub(&Dy::from_f64(c));
    }
    OD { x }
}

/// A x (or A^T x) exactly, and the sums of |A_ij x_j| per row
fn apply_exact(n: usize, ld: usize, c: &[Vec<f64>; 8], x: &[OD], transpose: bool) -> (Vec<Dy>, Vec<Dy>) {
    (0..n)
        .map(|i| {
            let (mut s, mut m) = (Dy::zero(), Dy::zero());
            for j in 0..n {
                let k = if transpose { i * ld + j } else { j * ld + i };
                let t = entry(c, k).exact().mul(&x[j].exact());
                m = m.add(&t.abs());
                s = s.add(&t);
            }
            (s, m)
        })
        .unzip()
}

/// max_i |x_i - y_i| / max_i |y_i|, exactly
fn max_rel_err(x: &[OD], y: &[OD]) -> f64 {
    let ym = y.iter().map(|v| v.exact().abs()).max_by(|a, b| a.cmp_abs(b)).unwrap();
    x.iter()
        .zip(y)
        .map(|(a, b)| a.exact().sub(&b.exact()).abs().ratio(&ym))
        .fold(0.0, f64::max)
}

/// the backward error of x: max_i |b_i - (A x)_i| / sum_j |A_ij x_j|, exactly
fn backward_err(n: usize, ld: usize, c: &[Vec<f64>; 8], x: &[OD], b: &[OD], transpose: bool) -> f64 {
    let (ax, m) = apply_exact(n, ld, c, x, transpose);
    (0..n)
        .map(|i| b[i].exact().sub(&ax[i]).abs().ratio(&m[i]))
        .fold(0.0, f64::max)
}

/// the forward and backward errors of ODLu's solve and transpose solve of a random well-conditioned system of order n
fn od_solve_errors(n: usize, seed: u64, par: bool, ctl: OdLuControl) -> (f64, f64) {
    let mut r = Rng(seed);
    let (ld, c) = matrix_od(n, &mut r);
    let x: Vec<OD> = (0..n).map(|_| rand_od(&mut r)).collect();
    let lu = ODLu::factor_control(n, ld, c.clone(), par, ctl).expect("factor");
    let (mut fwd, mut bwd) = (0.0f64, 0.0f64);
    for transpose in [false, true] {
        let b: Vec<OD> = apply_exact(n, ld, &c, &x, transpose).0.iter().map(greedy8).collect();
        let mut y = b.clone();
        if transpose {
            lu.solve_t(&mut y);
        } else {
            lu.solve(&mut y);
        }
        fwd = fwd.max(max_rel_err(&y, &x));
        bwd = bwd.max(backward_err(n, ld, &c, &y, &b, transpose));
    }
    (fwd, bwd)
}

/// Well-conditioned systems of order 1 to 130 (one row block, partial blocks, several; from `OD_BLOCKED_MIN` the
/// blocked order): the solve and the transpose solve recover the planted x within 1e-120 (about 2e-130 seen; the parts
/// hold 2^-424, about 2e-128), and their exact backward error is within n 2^-418 (partial pivoting is backward stable
/// with a small growth factor here).
#[test]
fn od_lu_solves_to_octo_double() {
    for &n in &[1usize, 5, 8, 37, 70, 130] {
        for &par in &[false, true] {
            let (f, b) = od_solve_errors(n, 61 + n as u64, par, OdLuControl::None);
            println!("ODLu n = {n}, par {par}: forward {f:.1e}, backward {b:.1e}");
            assert!(f < 1e-120, "n = {n}: forward {f:e}");
            assert!(b < n as f64 * OD::EPS, "n = {n}: backward {b:e}");
        }
    }
}

/// Control: the trailing update rounded to quad-double leaves the solve at quad-double accuracy, which the same
/// checks reject.
#[test]
fn control_od_lu_update_in_qd_is_caught() {
    let (f, b) = od_solve_errors(37, 125, false, OdLuControl::UpdateQd);
    println!("ODLu with the update in quad-double: forward {f:.1e}, backward {b:.1e}");
    assert!(f > 1e-90 && b > 1e-90, "{f:e} {b:e}");
}

/// Control: the blocked path's trailing products with a residue dropped from the CRT leave the solve with no correct
/// digit past quad-double, which the same checks reject.
#[test]
fn control_od_lu_dropped_modulus_is_caught() {
    let (f, b) = od_solve_errors(OD_BLOCKED_MIN, 126, false, OdLuControl::DropModulus);
    println!("ODLu with a residue dropped: forward {f:.1e}, backward {b:.1e}");
    assert!(f > 1e-90 && b > 1e-90, "{f:e} {b:e}");
}

/// The exact componentwise backward error max_i |b - A x|_i / (|A| |x|)_i (`backward_err`) of the solve of A = D1 R D2,
/// R as `matrix_od` and D1, D2 diagonal with entries 2^e, e uniform in -s..=s. L21's rows and U12's columns then mix
/// entries of widely different scales, where the Ozaki product's normwise error, 2^-435.9 max |l| sum |u|, can exceed
/// 2^-425.9 sum |l u| by up to about 2^(2 s / 5).
fn od_scaled_backward_error(n: usize, s: i32, seed: u64, ctl: OdLuControl) -> f64 {
    let mut r = Rng(seed);
    let (ld, mut c) = matrix_od(n, &mut r);
    let mut d = || 2f64.powi((r.next_u64() % (2 * s as u64 + 1)) as i32 - s);
    let (d1, d2): (Vec<f64>, Vec<f64>) = ((0..n).map(|_| d()).collect(), (0..n).map(|_| d()).collect());
    for j in 0..n {
        for i in 0..n {
            for part in c.iter_mut() {
                part[j * ld + i] *= d1[i] * d2[j];
            }
        }
    }
    let x: Vec<OD> = (0..n).map(|j| rand_od(&mut r).mul_pwr2(1.0 / d2[j])).collect();
    let b: Vec<OD> = apply_exact(n, ld, &c, &x, false).0.iter().map(greedy8).collect();
    let mut y = b.clone();
    ODLu::factor_control(n, ld, c.clone(), false, ctl)
        .unwrap()
        .solve(&mut y);
    let e = backward_err(n, ld, &c, &y, &b, false);
    assert!(e.is_finite(), "{e:e}");
    e
}

/// On the blocked path the entries whose Ozaki product could lose bits take the octo-double updates, so badly scaled
/// systems keep the componentwise backward error of getf2 (423 to 426 bits at 2^+-200 and 2^+-20, n = 96); the check
/// allows 2^-416.
#[test]
fn od_lu_badly_scaled_is_componentwise_stable() {
    for (s, seed) in [(20, 127), (200, 128)] {
        let e = od_scaled_backward_error(96, s, seed, OdLuControl::None);
        println!("ODLu, rows and columns scaled by 2^+-{s}: componentwise backward error {e:.1e}");
        assert!(e < 2f64.powi(-416), "s = {s}: {e:e}");
    }
}

/// Control: the blocked path with the Ozaki products kept on the flagged entries fails the same check at 2^+-200 (about
/// 2^-281).
#[test]
fn control_od_lu_without_fallback_is_caught() {
    let e = od_scaled_backward_error(96, 200, 128, OdLuControl::NoFallback);
    println!("ODLu without the octo-double fallback: componentwise backward error {e:.1e}");
    assert!(e > 2f64.powi(-416), "{e:e}");
}

/// An update that cancels to exactly zero takes getf2's order. A is the identity but for row and column 32, so that
/// entry (32, 32) is a - l u: l = (1/2, 1/2, 2^-450) and u = (1, -1, 1) with a = 0, whose Ozaki product is exactly 0
/// (scaled to 2^439, 2^-450 rounds to zero), and l = (1/2, 2^-450) and u = (1, 1) with a = 1/2, whose product rounds to
/// a. getf2's pivot there is -2^-450 in both. Control: without the fallback the blocked path finds a zero pivot.
#[test]
fn od_lu_cancelled_update_takes_getf2s_order() {
    // past the panels that end at column 32, on the blocked path
    let n = 64;
    assert!(n >= OD_BLOCKED_MIN);
    let tiny = 2f64.powi(-450);
    for (l, u, a) in [
        (&[0.5, 0.5, tiny][..], &[1.0, -1.0, 1.0][..], 0.0),
        (&[0.5, tiny][..], &[1.0, 1.0][..], 0.5),
    ] {
        let ld = ld_for(n);
        let mut c: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; ld * n]);
        for k in 0..n {
            c[0][k * ld + k] = 1.0;
        }
        for (h, (&lh, &uh)) in l.iter().zip(u).enumerate() {
            c[0][h * ld + 32] = lh; // A(32, h)
            c[0][32 * ld + h] = uh; // A(h, 32)
        }
        c[0][32 * ld + 32] = a;
        let blocked = ODLu::factor_blocked(n, ld, c.clone(), false).unwrap();
        let getf2 = ODLu::factor_unblocked(n, ld, c.clone(), false).unwrap();
        assert_eq!(getf2.at(32, 32).x[0], -tiny);
        assert_eq!(blocked.at(32, 32).x, getf2.at(32, 32).x);
        let kept = ODLu::factor_control(n, ld, c, false, OdLuControl::NoFallback);
        assert!(kept.is_err(), "{:?}", kept.map(|lu| lu.at(32, 32).x));
    }
}

/// the pivots and the bits of the factors
fn lu_bits(lu: &ODLu) -> (Vec<usize>, Vec<u64>) {
    (lu.perm.clone(), lu.c.iter().flatten().map(|v| v.to_bits()).collect())
}

/// The lanes' factorization in getf2's order and its solve are the scalar octo-double updates (`OdLuControl::Scalar`,
/// the same arithmetic entry by entry) bit for bit, and so the same on every backend; the parallel update is the serial
/// one bit for bit, in getf2's order and in the blocked one (n = 160). Control: a factorization of A with one part's
/// last bit flipped differs.
#[test]
fn od_lu_lanes_are_the_scalar_updates() {
    let mut r = Rng(62);
    let n = 45;
    let (ld, c) = matrix_od(n, &mut r);
    let lanes = ODLu::factor_unblocked(n, ld, c.clone(), false).unwrap();
    let scalar = ODLu::factor_control(n, ld, c.clone(), false, OdLuControl::Scalar).unwrap();
    let par = ODLu::factor_unblocked(n, ld, c.clone(), true).unwrap();
    assert_eq!(lu_bits(&lanes), lu_bits(&scalar));
    assert_eq!(lu_bits(&lanes), lu_bits(&par));
    let mut c2 = c.clone();
    c2[3][7 * ld + 9] = f64::from_bits(c2[3][7 * ld + 9].to_bits() ^ 1);
    assert_ne!(
        lu_bits(&ODLu::factor_unblocked(n, ld, c2, false).unwrap()),
        lu_bits(&lanes)
    );
    let par_large = 160;
    let (ld, c) = matrix_od(par_large, &mut r);
    let a = ODLu::factor(par_large, ld, c.clone(), false).unwrap();
    let b = ODLu::factor(par_large, ld, c, true).unwrap();
    assert_eq!(lu_bits(&a), lu_bits(&b), "n = {par_large}: parallel against serial");
}

/// a Householder reflector I - 2 v v^T / v^T v of order n in octo-double
fn reflector(r: &mut Rng, n: usize) -> Vec<Vec<OD>> {
    let v: Vec<OD> = (0..n).map(|_| rand_od(r)).collect();
    let vv = v.iter().fold(OdAcc::zero(), |a, &x| a.add_prod(x, x)).finish();
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| {
                    let e = if i == j { OD::ONE } else { OD::ZERO };
                    e - (v[i] * v[j]).mul_f(2.0) / vv
                })
                .collect()
        })
        .collect()
}

/// A = H1 D H2 with D = diag(10^(-p i / (n - 1))): condition number 10^p (the reflectors are orthogonal to about
/// 2^-418), column-major in eight parts
fn conditioned(r: &mut Rng, n: usize, p: f64) -> (usize, [Vec<f64>; 8]) {
    let ld = ld_for(n);
    let (h1, h2) = (reflector(r, n), reflector(r, n));
    let d: Vec<OD> = (0..n)
        .map(|k| OD::from_f64(10f64.powf(-p * k as f64 / (n - 1) as f64)))
        .collect();
    let mut c: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; ld * n]);
    for i in 0..n {
        for j in 0..n {
            let s = (0..n)
                .fold(OdAcc::zero(), |a, k| a.add_prod(h1[i][k] * d[k], h2[k][j]))
                .finish();
            for q in 0..8 {
                c[q][j * ld + i] = s.x[q];
            }
        }
    }
    (ld, c)
}

/// The error against the condition number: for A = H1 D H2 of order 40 with condition 1, 1e10, 1e20 and 1e30, the
/// solve's forward error is within cond(A) 2^-418 + 1e-120 of the planted x and its exact backward error within
/// n 2^-418. The error follows the condition: at cond 10^p it is at least 10^(p - 5) times the error at cond 1 (the
/// systems are as ill-conditioned as built; about 10^(p - 3.6) to 10^(p - 0.2) seen, from 1.3e-130 at cond 1 to
/// 3.5e-104 at 1e30), and it is at most 2^-190 times the quad-double LU's error on the same system (A and b rounded to
/// quad-double; the parts hold 2^-424 against 2^-212; about 2^-220 seen at every condition). Control: the quad-double LU misses the octo-double bound by
/// more than 1e40 at cond 1e30.
#[test]
fn od_lu_error_follows_the_condition() {
    let mut r = Rng(63);
    let n = 40;
    let mut f0 = 0.0;
    for p in [0.0, 10.0, 20.0, 30.0] {
        let cond = 10f64.powf(p);
        let (ld, c) = conditioned(&mut r, n, p);
        let x: Vec<OD> = (0..n).map(|_| rand_od(&mut r)).collect();
        let b: Vec<OD> = apply_exact(n, ld, &c, &x, false).0.iter().map(greedy8).collect();
        let mut y = b.clone();
        ODLu::factor(n, ld, c.clone(), false).unwrap().solve(&mut y);
        let (f, bw) = (max_rel_err(&y, &x), backward_err(n, ld, &c, &y, &b, false));
        let cq: [Vec<f64>; 4] = std::array::from_fn(|q| (0..ld * n).map(|k| entry(&c, k).to_qd().x[q]).collect());
        let mut yq: Vec<QD> = b.iter().map(|v| v.to_qd()).collect();
        QDLu::factor(n, ld, cq, false).unwrap().solve(&mut yq);
        let eq = max_rel_err(&yq.iter().map(|&v| OD::from_qd(v)).collect::<Vec<_>>(), &x);
        let bound = cond * OD::EPS + 1e-120;
        println!(
            "cond 1e{p}: ODLu forward {f:.1e}, backward {bw:.1e}; QDLu forward {eq:.1e}; ratio 2^{:.1}",
            (f / eq).log2()
        );
        assert!(f <= bound, "cond 1e{p}: forward {f:e}, bound {bound:e}");
        assert!(bw <= n as f64 * OD::EPS, "cond 1e{p}: backward {bw:e}");
        assert!(
            f <= eq * 2f64.powi(-190),
            "cond 1e{p}: {f:e} against quad-double's {eq:e}"
        );
        if p == 0.0 {
            f0 = f;
        } else {
            assert!(
                f >= f0 * 10f64.powf(p - 5.0),
                "cond 1e{p}: forward {f:e} does not follow the condition"
            );
        }
        if p == 30.0 {
            assert!(eq > 1e40 * bound, "control: the quad-double LU passes ({eq:e})");
        }
    }
}

/// A block-bidiagonal matrix (8 x 8 blocks, zero elsewhere): the skipped zero updates leave the solve exact to
/// octo-double. An exactly zero column, a NaN and an infinite entry are reported as errors naming the column.
#[test]
fn od_lu_sparse_singular_and_non_finite() {
    let mut r = Rng(64);
    let n = 48;
    let ld = ld_for(n);
    let mut c: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; ld * n]);
    for j in 0..n {
        for i in 0..n {
            let (bi, bj) = (i / 8, j / 8);
            if bi == bj || bi == bj + 1 {
                let mut v = rand_od(&mut r);
                if i == j {
                    v = v + OD::from_f64(4.0);
                }
                for q in 0..8 {
                    c[q][j * ld + i] = v.x[q];
                }
            }
        }
    }
    let x: Vec<OD> = (0..n).map(|_| rand_od(&mut r)).collect();
    let b: Vec<OD> = apply_exact(n, ld, &c, &x, false).0.iter().map(greedy8).collect();
    let mut y = b.clone();
    ODLu::factor(n, ld, c.clone(), false).unwrap().solve(&mut y);
    let e = max_rel_err(&y, &x);
    assert!(e < 1e-120, "sparse: {e:e}");
    let mut z = c.clone();
    for i in 0..n {
        for q in 0..8 {
            z[q][5 * ld + i] = 0.0;
        }
    }
    let err = ODLu::factor(n, ld, z, false).err().expect("a zero column is singular");
    assert!(err.contains("column 5"), "{err}");
    for bad in [f64::NAN, f64::INFINITY] {
        let mut z = c.clone();
        z[0][0] = bad;
        let err = ODLu::factor(n, ld, z, false)
            .err()
            .expect("a non-finite pivot is an error");
        assert!(err.contains("non-finite pivot at column 0"), "{err}");
    }
}

/// part q of entry (i, j) of the pinned system's matrix, or of entry i of b when j is None: small integers over powers
/// of two, exact in f64, so that the Python tests (`pinned_system` in python/tests/test_od_solve.py) build the same
/// system. The parts overlap, so `OD::new` renormalizes them, as the Python binding does.
fn pinned_part(i: usize, j: Option<usize>, q: usize) -> f64 {
    let scale = 2f64.powi(-7 - 53 * q as i32);
    let t = match j {
        Some(j) => {
            ((i * 37 + j * 101 + q * 53 + i * j * 7) % 211) as f64 - 105.0 + if q == 0 && i == j { 64.0 } else { 0.0 }
        }
        None => ((i * 29 + q * 71) % 199) as f64 - 99.0,
    };
    t * scale
}

/// FNV-1a over the bits of x's parts, part 0 of every entry first, then part 1, ... (as the Python tests hash them)
fn parts_hash(x: &[OD]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for q in 0..8 {
        for v in x {
            h ^= v.x[q].to_bits();
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    h
}

/// The pinned system's solutions of A x = b and A^T x = b by ODLu called directly (n = 37, so the last row block is
/// partial, with row swaps), each entry renormalized by `OD::new` as the Python binding does. The Python tests check
/// `od_solve` and `ODLu` against the same hashes, so the binding gives the Rust LU's bits; any change to the LU's bits
/// fails here. The solutions' exact backward errors are checked first. Control: the last bit of one entry's second
/// part flipped in b changes the hash.
#[test]
fn od_lu_pinned_bits() {
    let n = 37;
    let ld = ld_for(n);
    let mut c: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; ld * n]);
    for j in 0..n {
        for i in 0..n {
            let v = OD::new(std::array::from_fn(|q| pinned_part(i, Some(j), q)));
            for q in 0..8 {
                c[q][j * ld + i] = v.x[q];
            }
        }
    }
    let b: Vec<OD> = (0..n)
        .map(|i| OD::new(std::array::from_fn(|q| pinned_part(i, None, q))))
        .collect();
    let lu = ODLu::factor(n, ld, c.clone(), false).unwrap();
    assert!((0..n).any(|k| lu.perm[k] != k), "the pinned system should pivot");
    let mut x = b.clone();
    lu.solve(&mut x);
    let mut y = b.clone();
    lu.solve_t(&mut y);
    for (sol, t) in [(&x, false), (&y, true)] {
        let e = backward_err(n, ld, &c, sol, &b, t);
        println!("pinned system, transpose {t}: backward error {e:.1e}");
        assert!(e < n as f64 * OD::EPS, "{e:e}");
    }
    let (hx, hy) = (parts_hash(&x), parts_hash(&y));
    println!("pinned system: hashes {hx:#018x} {hy:#018x}");
    assert_eq!((hx, hy), (0x3e8d_fb86_8983_90d5, 0xc55a_29b8_3a0d_1d83));
    let mut z = b.clone();
    z[5].x[1] = f64::from_bits(z[5].x[1].to_bits() ^ 1);
    lu.solve(&mut z);
    assert_ne!(parts_hash(&z), hx);
}

/// x* = A^-1 b (A^-T b where t) as y + delta: y ODLu's solve and delta ODLu's solve of the exact residual b - A y
/// rounded to eight parts, which leaves x* within about cond(A)^2 2^-836 relative (far below the errors measured
/// against it)
fn solution(n: usize, ld: usize, c: &[Vec<f64>; 8], b: &[OD], t: bool) -> (Vec<OD>, Vec<OD>) {
    let lu = ODLu::factor(n, ld, c.clone(), false).expect("factor");
    let solve = |v: &mut [OD]| if t { lu.solve_t(v) } else { lu.solve(v) };
    let mut y = b.to_vec();
    solve(&mut y);
    let ay = apply_exact(n, ld, c, &y, t).0;
    let mut delta: Vec<OD> = (0..n).map(|i| greedy8(&b[i].exact().sub(&ay[i]))).collect();
    solve(&mut delta);
    (y, delta)
}

/// max_i |z_i - x*_i| / max_i |x*_i|, exactly, x* = y + delta as `solution` gives it
fn err_against(z: &[OD], (y, delta): &(Vec<OD>, Vec<OD>)) -> f64 {
    let xs: Vec<Dy> = y.iter().zip(delta).map(|(a, d)| a.exact().add(&d.exact())).collect();
    let m = xs.iter().map(|v| v.abs()).max_by(|a, b| a.cmp_abs(b)).unwrap();
    z.iter()
        .zip(&xs)
        .map(|(a, x)| a.exact().sub(x).abs().ratio(&m))
        .fold(0.0, f64::max)
}

/// ODMixedLu's solve of A x = b (A^T x = b where t) with a control, and its report
fn mixed_solve(n: usize, ld: usize, c: &[Vec<f64>; 8], b: &[OD], ctl: OdMixedControl, t: bool) -> (Vec<OD>, OdMixed) {
    let lu = ODMixedLu::factor(n, ld, c.clone(), false).expect("factor");
    let mut x = b.to_vec();
    let r = if t {
        lu.solve_t_control(&mut x, OD_REFINE_STEPS, ctl)
    } else {
        lu.solve_control(&mut x, OD_REFINE_STEPS, ctl)
    }
    .expect("solve");
    (x, r)
}

/// The pinned system (`od_lu_pinned_bits`) solved by ODMixedLu, A x = b and A^T x = b, refined without a fall back.
/// The Python tests check `od_solve_mixed` and `ODMixedLu` against the same hashes. Control: the last bit of one
/// entry's second part flipped in b changes each hash.
#[test]
fn od_mixed_pinned_bits() {
    let n = 37;
    let ld = ld_for(n);
    let mut c: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; ld * n]);
    for j in 0..n {
        for i in 0..n {
            let v = OD::new(std::array::from_fn(|q| pinned_part(i, Some(j), q)));
            for q in 0..8 {
                c[q][j * ld + i] = v.x[q];
            }
        }
    }
    let b: Vec<OD> = (0..n)
        .map(|i| OD::new(std::array::from_fn(|q| pinned_part(i, None, q))))
        .collect();
    let lu = ODMixedLu::factor(n, ld, c.clone(), false).unwrap();
    let mut x = b.clone();
    let rep = lu.solve(&mut x, OD_REFINE_STEPS).unwrap();
    let e = backward_err(n, ld, &c, &x, &b, false);
    let h = parts_hash(&x);
    println!("pinned system, mixed: {rep:?}, backward error {e:.1e}, hash {h:#018x}");
    assert!(rep.converged && !rep.fallback, "{rep:?}");
    assert!(e < n as f64 * OD::EPS, "{e:e}");
    assert_eq!(h, 0xd740_09c6_26e7_3ef4);
    let mut z = b.clone();
    z[5].x[1] = f64::from_bits(z[5].x[1].to_bits() ^ 1);
    lu.solve(&mut z, OD_REFINE_STEPS).unwrap();
    assert_ne!(parts_hash(&z), h);
    // A^T x = b, and its control
    let mut y = b.clone();
    let rep = lu.solve_t(&mut y, OD_REFINE_STEPS).unwrap();
    let (e, ht) = (backward_err(n, ld, &c, &y, &b, true), parts_hash(&y));
    println!("transposed: {rep:?}, backward error {e:.1e}, hash {ht:#018x}");
    assert!(rep.converged && !rep.fallback, "{rep:?}");
    assert!(e < n as f64 * OD::EPS, "{e:e}");
    assert_eq!(ht, 0x2712_cbfc_01d7_c169);
    let mut z = b.clone();
    z[5].x[1] = f64::from_bits(z[5].x[1].to_bits() ^ 1);
    lu.solve_t(&mut z, OD_REFINE_STEPS).unwrap();
    assert_ne!(parts_hash(&z), ht);
}

/// ODMixedLu on random well-conditioned systems of order 24, 48 and 100 (the quad-double LU's getf2 order and its
/// blocked order), errors against A^-1 b. Stated before the run: refinement converges within three steps to within
/// 2^-424 of A^-1 b relative to its largest entry, the accuracy of the octo-double rounding, and at most a quarter of
/// ODLu's error (whose factors round each update; about 1/50 to 1/700 seen in a prototype). max_steps = 0 gives the
/// quad-double LU's x, bit for bit. Control: residuals in quad-double leave x above the bound.
#[test]
fn od_mixed_solves_below_od_lu() {
    let mut r = Rng(71);
    let mut control_misses = 0;
    for n in [24, 48, 100] {
        let (ld, c) = matrix_od(n, &mut r);
        let b: Vec<OD> = (0..n).map(|_| rand_od(&mut r)).collect();
        let sol = solution(n, ld, &c, &b, false);
        let (x, rep) = mixed_solve(n, ld, &c, &b, OdMixedControl::None, false);
        let (e, eo) = (err_against(&x, &sol), err_against(&sol.0, &sol));
        let (z, _) = mixed_solve(n, ld, &c, &b, OdMixedControl::ResidQd, false);
        let ez = err_against(&z, &sol);
        println!(
            "n = {n}: steps {}, converged {}, error {e:.1e}; ODLu {eo:.1e}; control ResidQd {ez:.1e}",
            rep.steps, rep.converged
        );
        assert!(rep.converged && !rep.fallback && rep.steps <= 3, "n = {n}: {rep:?}");
        assert!(e <= 2f64.powi(-424), "n = {n}: {e:e}");
        assert!(e <= eo, "n = {n}: {e:e} against ODLu's {eo:e}");
        control_misses += (ez > 2f64.powi(-424)) as usize;
        // max_steps = 0: the quad-double LU's x
        let cq: [Vec<f64>; 4] = std::array::from_fn(|q| (0..ld * n).map(|k| entry(&c, k).to_qd().x[q]).collect());
        let mut yq: Vec<QD> = b.iter().map(|v| v.to_qd()).collect();
        QDLu::factor(n, ld, cq, false).unwrap().solve(&mut yq);
        let mut y = b.clone();
        let r0 = ODMixedLu::factor(n, ld, c.clone(), false)
            .unwrap()
            .solve(&mut y, 0)
            .unwrap();
        assert!(r0.steps == 0 && !r0.converged && !r0.fallback);
        assert!(
            y.iter().zip(&yq).all(|(a, q)| a.x == OD::from_qd(*q).x),
            "n = {n}: max_steps = 0 is not the quad-double LU's bits"
        );
    }
    assert_eq!(control_misses, 3, "control: the quad-double residual passed");
}

/// ODMixedLu at cond(A) = 1e10, 1e20, 1e30, 1e40, 1e50 and 1e58 (A = H1 D H2 of order 40): no fall back, and x
/// within ODLu's error of A^-1 b. Stated before the run: refinement converges at 1e10, and above that its corrections
/// stop contracting where the octo-double residual's error, about 2^-424 sum |a_ij x_j| at most, meets cond(A); that
/// floor stays below ODLu's error, which grows as cond(A) 2^-424 (in the prototype 1e-121 against 1e-111 at about
/// 1e22). At 1e58 (1e-9 a step) ten steps take x below ODLu's error (1.7e-88 against 7.5e-77 seen).
#[test]
fn od_mixed_follows_the_condition() {
    let mut r = Rng(73);
    let n = 40;
    for p in [10.0, 20.0, 30.0, 40.0, 50.0, 58.0] {
        let (ld, c) = conditioned(&mut r, n, p);
        let b: Vec<OD> = (0..n).map(|_| rand_od(&mut r)).collect();
        let sol = solution(n, ld, &c, &b, false);
        let (x, rep) = mixed_solve(n, ld, &c, &b, OdMixedControl::None, false);
        let (e, eo) = (err_against(&x, &sol), err_against(&sol.0, &sol));
        println!(
            "cond 1e{p}: steps {}, converged {}, correction {:.1e}, error {e:.1e}; ODLu {eo:.1e}",
            rep.steps, rep.converged, rep.correction
        );
        assert!(!rep.fallback, "cond 1e{p}: {rep:?}");
        assert!(p > 10.0 || rep.converged, "cond 1e{p}: {rep:?}");
        assert!(e <= eo, "cond 1e{p}: {e:e} against ODLu's {eo:e}");
    }
}

/// Past the refinement's reach, ODMixedLu is ODLu, bit for bit. A = H1 D H2 of order 40, where a step contracted the
/// error by about 1e-9 at cond 1e58: at cond 1e65 (stated before the run: about 1e-2 a step) two corrections predict x
/// above ODLu's error after max_steps, and at cond 1e70 the second correction does not contract. Also where the
/// quad-double LU has a zero pivot (A singular once rounded to quad-double, not in octo-double). Control: without the
/// fall back, x misses A^-1 b by more than 1e6 times ODLu's error at both conditions.
#[test]
fn od_mixed_falls_back_to_od_lu() {
    let mut r = Rng(79);
    let n = 40;
    for p in [65.0, 70.0] {
        let (ld, c) = conditioned(&mut r, n, p);
        let b: Vec<OD> = (0..n).map(|_| rand_od(&mut r)).collect();
        let sol = solution(n, ld, &c, &b, false);
        let (x, rep) = mixed_solve(n, ld, &c, &b, OdMixedControl::None, false);
        let (z, rz) = mixed_solve(n, ld, &c, &b, OdMixedControl::NoFallback, false);
        let (ez, eo) = (err_against(&z, &sol), err_against(&sol.0, &sol));
        println!("cond 1e{p}: {rep:?}; control NoFallback: {rz:?}, error {ez:.1e}; ODLu {eo:.1e}");
        assert!(rep.fallback, "cond 1e{p}: {rep:?}");
        assert!(
            x.iter().zip(&sol.0).all(|(a, y)| a.x == y.x),
            "cond 1e{p}: the fall back is not ODLu's bits"
        );
        assert!(
            ez > 1e6 * eo,
            "control at cond 1e{p}: without the fall back x is within {ez:e}"
        );
    }
    // [[a, a], [a, a + 2^-400]], a = 1 + 2^-60 + 2^-120 + 2^-180: singular once rounded to quad-double, whose fourth
    // part takes a's last and leaves no room for 2^-400
    let (n, ld) = (2, 8);
    let a = [1.0, 2f64.powi(-60), 2f64.powi(-120), 2f64.powi(-180)];
    let mut c: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; ld * n]);
    for o in [0, 1, ld, ld + 1] {
        for q in 0..4 {
            c[q][o] = a[q];
        }
    }
    c[4][ld + 1] = 2f64.powi(-400);
    let cq: [Vec<f64>; 4] = std::array::from_fn(|q| (0..ld * n).map(|k| entry(&c, k).to_qd().x[q]).collect());
    assert!(
        QDLu::factor(n, ld, cq, false).is_err(),
        "A is not singular in quad-double"
    );
    let b = [OD::from_f64(1.0), OD::from_f64(2.0)];
    let (x, rep) = mixed_solve(n, ld, &c, &b, OdMixedControl::None, false);
    let mut y = b.to_vec();
    ODLu::factor(n, ld, c.clone(), false).unwrap().solve(&mut y);
    assert!(rep.fallback && x.iter().zip(&y).all(|(a, w)| a.x == w.x), "{rep:?}");
}

/// ODMixedLu::pivot_range: the quad-double LU's pivots, bit for bit QDLu's of A rounded to quad-double, their leading
/// parts within an ulp of ODLu's; and ODLu's where the quad-double LU had a zero pivot. Stated before the run: the
/// 2 x 2 matrix of `od_mixed_falls_back_to_od_lu` has pivots |a| and 2^-400, which no quad-double LU of it can give.
#[test]
fn od_mixed_pivot_range() {
    let mut r = Rng(83);
    for (n, par) in [(7, false), (40, false), (40, true)] {
        let (ld, c) = matrix_od(n, &mut r);
        let cq: [Vec<f64>; 4] = std::array::from_fn(|q| (0..ld * n).map(|k| entry(&c, k).to_qd().x[q]).collect());
        let got = ODMixedLu::factor(n, ld, c.clone(), par).unwrap().pivot_range();
        let qd = QDLu::factor(n, ld, cq, par).unwrap().pivot_range();
        let od = ODLu::factor(n, ld, c, par).unwrap().pivot_range();
        assert!(
            got.0.to_bits() == qd.0.to_bits() && got.1.to_bits() == qd.1.to_bits(),
            "n = {n}: {got:?} {qd:?}"
        );
        let near = |a: f64, b: f64| (a - b).abs() <= f64::EPSILON * b.abs();
        assert!(
            near(got.0, od.0) && near(got.1, od.1),
            "n = {n}: {got:?} against ODLu's {od:?}"
        );
    }
    let (n, ld) = (2, 8);
    let a = [1.0, 2f64.powi(-60), 2f64.powi(-120), 2f64.powi(-180)];
    let mut c: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; ld * n]);
    for o in [0, 1, ld, ld + 1] {
        for q in 0..4 {
            c[q][o] = a[q];
        }
    }
    c[4][ld + 1] = 2f64.powi(-400);
    let got = ODMixedLu::factor(n, ld, c.clone(), false).unwrap().pivot_range();
    let od = ODLu::factor(n, ld, c, false).unwrap().pivot_range();
    assert!(
        got.0.to_bits() == od.0.to_bits() && got.1.to_bits() == od.1.to_bits(),
        "{got:?} {od:?}"
    );
    assert!(got == (2f64.powi(-400), 1.0), "{got:?}");
}

/// ODMixedLu::solve_t on the systems of `od_mixed_solves_below_od_lu`, A^T x = b. Stated before the run: the bounds of
/// A x = b, converged within three steps to within 2^-424 of A^-T b relative to its largest entry and within
/// ODLu::solve_t's error. Control: residuals in quad-double leave x above the bound.
#[test]
fn od_mixed_transpose_solves_below_od_lu() {
    let mut r = Rng(71);
    let mut control_misses = 0;
    for n in [24, 48, 100] {
        let (ld, c) = matrix_od(n, &mut r);
        let b: Vec<OD> = (0..n).map(|_| rand_od(&mut r)).collect();
        let sol = solution(n, ld, &c, &b, true);
        let (x, rep) = mixed_solve(n, ld, &c, &b, OdMixedControl::None, true);
        let (e, eo) = (err_against(&x, &sol), err_against(&sol.0, &sol));
        let (z, _) = mixed_solve(n, ld, &c, &b, OdMixedControl::ResidQd, true);
        let ez = err_against(&z, &sol);
        println!(
            "n = {n}: steps {}, converged {}, error {e:.1e}; ODLu {eo:.1e}; control ResidQd {ez:.1e}",
            rep.steps, rep.converged
        );
        assert!(rep.converged && !rep.fallback && rep.steps <= 3, "n = {n}: {rep:?}");
        assert!(e <= 2f64.powi(-424), "n = {n}: {e:e}");
        assert!(e <= eo, "n = {n}: {e:e} against ODLu's {eo:e}");
        control_misses += (ez > 2f64.powi(-424)) as usize;
    }
    assert_eq!(control_misses, 3, "control: the quad-double residual passed");
}

/// ODMixedLu::solve_many on three columns, both directions. At cond(A) = 1e65 and 1e70 (as
/// `od_mixed_falls_back_to_od_lu`) the first column refines and falls back, and the two after it take ODLu's solve at
/// once: no steps, and every column has the bits of ODLu's solve (solve_t's where transposed). Controls: solved one at
/// a time the later columns take steps before they fall back, and without the fall back the first column is not ODLu's
/// bits. On a well-conditioned A no column falls back and each is its own solve, bit for bit.
#[test]
fn od_mixed_many_skips_steps_after_a_fall_back() {
    let mut r = Rng(83);
    let n = 40;
    let cols = |r: &mut Rng| -> Vec<Vec<OD>> { (0..3).map(|_| (0..n).map(|_| rand_od(r)).collect()).collect() };
    let many = |lu: &ODMixedLu, b: &[Vec<OD>], ctl: OdMixedControl, t: bool| {
        let mut x = b.to_vec();
        let reps = lu
            .solve_many_control(x.iter_mut().map(|v| v.as_mut_slice()), OD_REFINE_STEPS, ctl, t)
            .unwrap();
        (x, reps)
    };
    let one = |lu: &ODMixedLu, b: &[OD], t: bool| {
        let mut x = b.to_vec();
        let rep = if t {
            lu.solve_t(&mut x, OD_REFINE_STEPS)
        } else {
            lu.solve(&mut x, OD_REFINE_STEPS)
        }
        .unwrap();
        (x, rep)
    };
    for p in [65.0, 70.0] {
        let (ld, c) = conditioned(&mut r, n, p);
        let b = cols(&mut r);
        let lu = ODMixedLu::factor(n, ld, c.clone(), false).unwrap();
        let od = ODLu::factor(n, ld, c.clone(), false).unwrap();
        for t in [false, true] {
            let (x, reps) = many(&lu, &b, OdMixedControl::None, t);
            let singles: Vec<OdMixed> = b.iter().map(|v| one(&lu, v, t).1).collect();
            println!("cond 1e{p}, transposed {t}: {reps:?}; one at a time: {singles:?}");
            assert!(
                reps[0].fallback && reps[0].steps >= 1,
                "cond 1e{p}, t {t}: {:?}",
                reps[0]
            );
            assert!(
                reps[1..].iter().all(|r| r.fallback && r.steps == 0),
                "cond 1e{p}, t {t}: {reps:?}"
            );
            let od_bits = |v: &[OD]| {
                let mut y = v.to_vec();
                if t {
                    od.solve_t(&mut y);
                } else {
                    od.solve(&mut y);
                }
                y
            };
            for (xj, bj) in x.iter().zip(&b) {
                assert!(
                    xj.iter().zip(&od_bits(bj)).all(|(a, w)| a.x == w.x),
                    "cond 1e{p}, t {t}: not ODLu's bits"
                );
            }
            assert!(
                singles[1..].iter().all(|r| r.fallback && r.steps >= 1),
                "control at cond 1e{p}, t {t}: one at a time took no steps"
            );
            let (z, _) = many(&lu, &b, OdMixedControl::NoFallback, t);
            assert!(
                z[0].iter().zip(&od_bits(&b[0])).any(|(a, w)| a.x != w.x),
                "control at cond 1e{p}, t {t}: without the fall back the first column is ODLu's bits"
            );
        }
    }
    let (ld, c) = matrix_od(n, &mut r);
    let b = cols(&mut r);
    let lu = ODMixedLu::factor(n, ld, c, false).unwrap();
    for t in [false, true] {
        let (x, reps) = many(&lu, &b, OdMixedControl::None, t);
        assert!(reps.iter().all(|r| r.converged && !r.fallback), "t {t}: {reps:?}");
        for (xj, bj) in x.iter().zip(&b) {
            assert!(
                xj.iter().zip(&one(&lu, bj, t).0).all(|(a, w)| a.x == w.x),
                "t {t}: not each column's own solve"
            );
        }
    }
}

/// cargo test --release --test odlu bench_od_lu -- --ignored --nocapture: seconds per factorization of a random
/// well-conditioned matrix of order 64, 256 and 800 (OD_LU_BENCH_N overrides, comma-separated), the trailing updates
/// in scalar octo-double (`OdLuControl::Scalar`) and on the 8-row lanes, serial and parallel, and QDLu's for scale;
/// the minimum of OD_LU_BENCH_REPS runs (default 3, one at n >= 500)
#[test]
#[ignore]
fn bench_od_lu() {
    use std::time::Instant;
    let sizes: Vec<usize> = std::env::var("OD_LU_BENCH_N")
        .map(|v| v.split(',').map(|t| t.trim().parse().unwrap()).collect())
        .unwrap_or_else(|_| vec![64, 256, 800]);
    let reps: usize = std::env::var("OD_LU_BENCH_REPS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(3);
    println!(
        "isa {}, threads {}: seconds per factorization (min of runs)",
        multidouble::simd::isa(),
        rayon::current_num_threads()
    );
    println!(
        "{:>5} {:>12} {:>12} {:>12} {:>12} {:>12}",
        "n", "od scalar", "od lanes", "od lanes par", "qd lanes", "qd par"
    );
    for n in sizes {
        let mut r = Rng(90 + n as u64);
        let (ld, c) = matrix_od(n, &mut r);
        let cq: [Vec<f64>; 4] = std::array::from_fn(|q| (0..ld * n).map(|k| entry(&c, k).to_qd().x[q]).collect());
        let reps = if n >= 500 { 1 } else { reps };
        let time = |f: &dyn Fn()| {
            (0..reps)
                .map(|_| {
                    let t = Instant::now();
                    f();
                    t.elapsed().as_secs_f64()
                })
                .fold(f64::INFINITY, f64::min)
        };
        let scalar = time(&|| drop(ODLu::factor_control(n, ld, c.clone(), false, OdLuControl::Scalar).unwrap()));
        let lanes = time(&|| drop(ODLu::factor(n, ld, c.clone(), false).unwrap()));
        let par = time(&|| drop(ODLu::factor(n, ld, c.clone(), true).unwrap()));
        let qd = time(&|| drop(QDLu::factor(n, ld, cq.clone(), false).unwrap()));
        let qdp = time(&|| drop(QDLu::factor(n, ld, cq.clone(), true).unwrap()));
        println!("{n:>5} {scalar:>12.4} {lanes:>12.4} {par:>12.4} {qd:>12.4} {qdp:>12.4}");
    }
}

#[test]
fn od_mixed_borrows_original_parts() {
    let n = 7;
    let (ld, mut c) = matrix_od(n, &mut Rng(93));
    c[7][n] = -0.0;
    let pointers = c.each_ref().map(|p| p.as_ptr());
    let bits = c.each_ref().map(|p| p.iter().map(|x| x.to_bits()).collect::<Vec<_>>());
    let lu = ODMixedLu::factor(n, ld, c, false).unwrap();
    let mut b = vec![OD::ONE; n];
    lu.solve_t(&mut b, OD_REFINE_STEPS).unwrap();
    for (q, p) in lu.original_parts().iter().enumerate() {
        assert_eq!(p.as_ptr(), pointers[q]);
        assert!(p.iter().map(|x| x.to_bits()).eq(bits[q].iter().copied()));
    }
}
