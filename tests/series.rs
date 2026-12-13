//! Series products (`series`): the exact product `mullow` against the naive sums of the same terms formed in
//! octo-double, on double-, quad- and octo-double lanes, and the relaxed products (`Relaxed`) of online recurrences
//! against their planted solutions and their naive online sums.
//!
//! Pass, fixed before the first run. `mullow` on every planted case (below) at n = 128, 251 and 512 is within
//! 1e-30 (DV), 1e-60 (QV) and 1e-120 (OV) of the octo-double reference relative to sum |a_i| |b_(k-i)|, with every
//! inverse transform's value within 1/4 of its integer and no fallback; on small integers it is exact. Controls, which
//! must fail: the slope and the blocks removed on the cases spanning 10^+-60; the last block pair dropped; the output
//! unscaled with a wrong slope; a NaN in an output, and in an input (which also makes `max_frac` infinite).
//!
//! The relaxed products: on recurrences whose solutions are dyadic integers (exact in every precision), the online
//! solution equals the planted one bit for bit, for one factor known (a series quotient) and both online (a square
//! root), with squares from side 4 and with the lanes' own `BLOCK_MIN`; on full-precision coefficients the online
//! solutions with relaxed and with naive sums agree to 1e-28 (DV), 1e-58 (QV), 1e-118 (OV) relative to each
//! coefficient. Controls: the first square dropped (`RELAXED_MUT_DROP`) must break both. Without squares (`with_min`
//! 0) `sum` is bitwise `cs_range`.
//!
//! Under emulation (`common::emulated`) the planted cases stop at n = 251, the lanes' own squares are QV's alone,
//! and the relaxed accuracy runs to n = 300 rather than 700.
//!
//! Planted cases (8 lanes, random signs, all parts random, each lane its own offsets): `flat`, |a_i| ~ 2^(-0.7 i) and
//! |b_i| ~ 2^(-0.4 i), each times 2^(+-4) at random; `ramp`, log10 |a_i| from -60 to +60 and log10 |b_i| from +60 to
//! -60, each +-1 at random; `bumpy`, log10 |a_i| = 60 sin(2 pi 1.3 i / n + phase), log10 |b_i| = 60 cos(...);
//! `holes`, `flat` with a third of the coefficients and one whole lane zero; `ints`, integers in [-1000, 1000].
#![allow(clippy::needless_range_loop)]
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::dual::Lane;
use multidouble::field::{cs_range, Fl};
use multidouble::native::{Du, Dun, Ou, Oun, Qu, Qun, DV, OV, QV, V8};
use multidouble::od::OD;
use multidouble::qd::QD;
use multidouble::series::{
    fft_twiddles, mullow, mullow_naive, mullow_pow2, Cfg, Expansion, Relaxed, Stats, MUT_CHUNK_TOP, MUT_DROP_PAIR,
    MUT_DROP_TILE, MUT_E2_PLAIN, MUT_E2_PRESCALE, MUT_E2_SPLIT_ALWAYS, MUT_FFT_TWIDDLE, MUT_NO_NTT, MUT_NO_TILE,
    MUT_NTT_EDGE, MUT_NTT_GARNER, MUT_NTT_TILE, MUT_NTT_TWIDDLE, MUT_SLOPE, MUT_STALE_X, MUT_ZERO_LANE,
    RELAXED_MUT_DROP,
};
use multidouble::simd::Native;

/// RN(2^e) for an integral e, from its bits (0 below 2^-1074, infinite above 2^1023): the same on every platform,
/// which libm's exp2 need not be
fn exp2i(e: f64) -> f64 {
    assert_eq!(e, e.trunc());
    match e {
        e if e < -1074.0 => 0.0,
        e if e > 1023.0 => f64::INFINITY,
        e if e >= -1022.0 => f64::from_bits(((e as i64 + 1023) as u64) << 52),
        e => f64::from_bits(1u64 << (e as i64 + 1074)),
    }
}

const L10: f64 = std::f64::consts::LOG2_10;

/// a random octo-double of magnitude 2^e (within a factor 2), random sign, all eight parts in use
fn rand_od(r: &mut Rng, e: f64) -> OD {
    let sign = if r.next_u64() & 1 == 0 { 1.0 } else { -1.0 };
    let e0 = e.floor();
    let mut x = [0.0f64; 8];
    x[0] = sign * (1.0 + r.unit()) * exp2i(e0 - 1.0);
    for j in 1..8 {
        x[j] = (r.unit() - 0.5) * x[j - 1].abs() * exp2i(-52.0f64);
    }
    OD::new(x)
}

/// an expansion with lane l the first NP parts of lanes\[l\]
fn make<E: Expansion<Native>>(lanes: &[OD; 8]) -> E {
    let p: Vec<V8> = (0..E::NP)
        .map(|q| V8::from_array(std::array::from_fn(|l| lanes[l].x[q])))
        .collect();
    E::from_parts(&p)
}

/// lane l of x as an octo-double, exactly
fn od_lane<E: Expansion<Native>>(x: &E, l: usize) -> OD {
    OD::new(std::array::from_fn(|q| {
        if q < E::NP {
            x.part(q).to_array()[l]
        } else {
            0.0
        }
    }))
}

/// x as octo-double lanes, exactly
fn promote<E: Expansion<Native>>(x: &E) -> OV {
    OV::from_lanes(&std::array::from_fn(|l| od_lane(x, l)))
}

/// a series of n coefficients, log2 |coefficient i| on lane l given by lg(i, l), zero where zero(i, l)
fn series<E: Expansion<Native>>(
    r: &mut Rng,
    n: usize,
    lg: impl Fn(usize, usize, &mut Rng) -> f64,
    zero: impl Fn(usize, usize) -> bool,
) -> Vec<E> {
    (0..n)
        .map(|i| {
            let lanes: [OD; 8] = std::array::from_fn(|l| {
                if zero(i, l) {
                    OD::ZERO
                } else {
                    let e = lg(i, l, r);
                    rand_od(r, e)
                }
            });
            make(&lanes)
        })
        .collect()
}

/// the planted pair (a, b) of a case
fn case<E: Expansion<Native>>(name: &str, n: usize, seed: u64) -> (Vec<E>, Vec<E>) {
    let mut r = Rng(seed);
    let nf = n as f64;
    let no = |_: usize, _: usize| false;
    match name {
        "flat" | "holes" => {
            let holes = name == "holes";
            let z = move |i: usize, l: usize| holes && (l == 5 || (i * 7 + l).is_multiple_of(3));
            let a = series(
                &mut r,
                n,
                |i, l, r| -0.7 * i as f64 + l as f64 + 8.0 * (r.unit() - 0.5),
                z,
            );
            let b = series(
                &mut r,
                n,
                |i, l, r| -0.4 * i as f64 - l as f64 + 8.0 * (r.unit() - 0.5),
                z,
            );
            (a, b)
        }
        "ramp" => {
            let ramp = |i: usize| 120.0 * i as f64 / (nf - 1.0);
            let a = series(
                &mut r,
                n,
                |i, l, r| L10 * (-60.0 + ramp(i) + 2.0 * (r.unit() - 0.5)) + l as f64,
                no,
            );
            let b = series(
                &mut r,
                n,
                |i, l, r| L10 * (60.0 - ramp(i) + 2.0 * (r.unit() - 0.5)) - l as f64,
                no,
            );
            (a, b)
        }
        "bumpy" => {
            let tp = 2.0 * std::f64::consts::PI;
            let a = series(
                &mut r,
                n,
                |i, l, _| L10 * 60.0 * (tp * 1.3 * i as f64 / nf + 0.3 * l as f64).sin(),
                no,
            );
            let b = series(
                &mut r,
                n,
                |i, l, _| L10 * 60.0 * (tp * 0.8 * i as f64 / nf + 0.2 * l as f64).cos(),
                no,
            );
            (a, b)
        }
        "ints" => {
            let int = |r: &mut Rng| -> Vec<E> {
                (0..n)
                    .map(|_| {
                        make(&std::array::from_fn(|_| {
                            OD::from_f64((r.next_u64() % 2001) as f64 - 1000.0)
                        }))
                    })
                    .collect()
            };
            let a = int(&mut r);
            let b = int(&mut r);
            (a, b)
        }
        _ => panic!("case {name}"),
    }
}

/// the fast product into fresh accumulators
fn fast<E: Expansion<Native>>(a: &[E], b: &[E], n: usize, cfg: &Cfg) -> (Vec<E>, Stats) {
    let mut acc = vec![E::acc_zero(); n];
    let st = mullow(a, b, n, cfg, &mut acc);
    (acc.iter().map(E::acc_fin).collect(), st)
}

/// the reference: the naive sums of the terms promoted to octo-double
fn reference<E: Expansion<Native>>(a: &[E], b: &[E], n: usize) -> Vec<OV> {
    let (ao, bo): (Vec<OV>, Vec<OV>) = (a.iter().map(promote).collect(), b.iter().map(promote).collect());
    mullow_naive(&ao, &bo, n)
}

/// max over k and lanes of |x - y| / sum_i |a_i| |b_(k-i)| and of |x - y| / |y| (y nonzero), the difference in
/// octo-double, both infinite where a part of x or y is not finite; and the number of coefficients that differ from y
/// (y rounded to x's parts) in any bit
fn compare<E: Expansion<Native>>(x: &[E], y: &[OV], a: &[E], b: &[E]) -> (f64, f64, usize) {
    let ah: Vec<[f64; 8]> = a.iter().map(|v| v.part(0).to_array().map(f64::abs)).collect();
    let bh: Vec<[f64; 8]> = b.iter().map(|v| v.part(0).to_array().map(f64::abs)).collect();
    let (mut ra, mut rc, mut differ) = (0.0f64, 0.0f64, 0);
    for k in 0..y.len() {
        let yl = y[k].lanes();
        for l in 0..8 {
            let xl = od_lane(&x[k], l);
            let d = (xl - yl[l]).to_f64().abs();
            if xl.x.iter().chain(yl[l].x.iter()).any(|p| !p.is_finite()) || !d.is_finite() {
                (ra, rc, differ) = (f64::INFINITY, f64::INFINITY, differ + 1);
                continue;
            }
            let ab: f64 = (0..=k)
                .filter(|&i| i < ah.len() && k - i < bh.len())
                .map(|i| ah[i][l] * bh[k - i][l])
                .sum();
            if ab > 0.0 {
                ra = ra.max(d / ab);
            } else if d > 0.0 {
                ra = f64::INFINITY;
            }
            let yv = yl[l].to_f64().abs();
            if yv > 0.0 {
                rc = rc.max(d / yv);
            }
            if d != 0.0 {
                differ += 1;
            }
        }
    }
    (ra, rc, differ)
}

/// the bound of each expansion's checks, relative to sum |a_i| |b_(k-i)|
fn bound<E: Expansion<Native>>() -> f64 {
    match E::NP {
        2 => 1e-30,
        4 => 1e-60,
        _ => 1e-120,
    }
}

/// every planted case at n = 128, 251, 512 (128 and 251 under emulation) within the bound with max_frac < 1/4 and no
/// fallback, the integers exact, and the controls failing; the report of each case on stdout
fn planted<E: Expansion<Native>>(name: &str) -> bool {
    let cfg = Cfg::default();
    let tol = bound::<E>();
    let mut ok = true;
    let ns: &[usize] = if common::emulated() {
        &[128, 251]
    } else {
        &[128, 251, 512]
    };
    for &n in ns {
        for (ci, case_name) in ["flat", "holes", "ramp", "bumpy", "ints"].iter().enumerate() {
            let (a, b) = case::<E>(case_name, n, 1000 + 17 * n as u64 + ci as u64);
            let rf = reference(&a, &b, n);
            let (fx, st) = fast(&a, &b, n, &cfg);
            let (ra, rc, differ) = compare(&fx, &rf, &a, &b);
            let (na, _, _) = compare(&mullow_naive(&a, &b, n), &rf, &a, &b);
            let pass = ra <= tol && st.max_frac < 0.25 && st.fallback == 0 && (*case_name != "ints" || differ == 0);
            // the controls: the slope and blocks off on the wide cases; the last convolved pair dropped where there
            // are two or more; a wrong slope where the slope is not zero
            let wide = *case_name == "ramp" || *case_name == "bumpy";
            let (c0, _, _) = compare(
                &fast(
                    &a,
                    &b,
                    n,
                    &Cfg {
                        scale: false,
                        blocks: false,
                        ..cfg
                    },
                )
                .0,
                &rf,
                &a,
                &b,
            );
            let (c1, _, _) = compare(
                &fast(
                    &a,
                    &b,
                    n,
                    &Cfg {
                        mutate: MUT_DROP_PAIR,
                        ..cfg
                    },
                )
                .0,
                &rf,
                &a,
                &b,
            );
            let (c2, _, _) = compare(
                &fast(
                    &a,
                    &b,
                    n,
                    &Cfg {
                        mutate: MUT_SLOPE,
                        ..cfg
                    },
                )
                .0,
                &rf,
                &a,
                &b,
            );
            let ctrl = (!wide || c0 > tol) && c1 > tol && (*case_name == "ints" || c2 > tol);
            ok &= pass && ctrl;
            println!(
                "{name} {case_name:5} {n:3}: blocks {:2}x{:<2} pairs {:3} digits {:2} max_frac {:.1e} rel|a||b| \
                 {ra:.2e} (naive {na:.2e}) rel|c| {rc:.2e} differ {differ:4} | controls {c0:.1e} {c1:.1e} {c2:.1e} \
                 {}",
                st.blocks.0,
                st.blocks.1,
                st.pairs,
                st.digits,
                st.max_frac,
                if pass && ctrl { "PASS" } else { "FAIL" }
            );
        }
    }
    // NaN controls: one in an output coefficient (compare fails), one in an input (max_frac infinite, and the NaN
    // reaches the sums)
    let (a, b) = case::<E>("flat", 128, 77);
    let rf = reference(&a, &b, 128);
    let (mut fx, _) = fast(&a, &b, 128, &cfg);
    let mut lanes: [OD; 8] = std::array::from_fn(|l| od_lane(&fx[40], l));
    lanes[3].x[1] = f64::NAN;
    fx[40] = make(&lanes);
    let (r1, _, _) = compare(&fx, &rf, &a, &b);
    let mut a2 = a.clone();
    let mut lanes: [OD; 8] = std::array::from_fn(|l| od_lane(&a2[17], l));
    lanes[5].x[0] = f64::NAN;
    a2[17] = make(&lanes);
    let (fx2, st2) = fast(&a2, &b, 128, &cfg);
    let (r2, _, _) = compare(&fx2, &reference(&a2, &b, 128), &a2, &b);
    // the NaN of a_17 lane 5 reaches c_17 lane 5 itself, and lane 4 stays finite
    let reached = od_lane(&fx2[17], 5).x[0].is_nan() && od_lane(&fx2[17], 4).x.iter().all(|p| p.is_finite());
    // a NaN compares false, so each must not pass its bound
    let passes = |v: f64, b: f64| v <= b;
    let fired = !passes(r1, tol) && !passes(st2.max_frac, 0.2499) && !passes(r2, tol) && reached;
    println!(
        "{name} NaN controls: output {r1:.1e}, input max_frac {:.1e} rel {r2:.1e}: fired {fired}",
        st2.max_frac
    );
    ok && fired
}

#[test]
fn mullow_planted_dv() {
    assert!(planted::<DV>("DV"));
}

#[test]
fn mullow_planted_qv() {
    assert!(planted::<QV>("QV"));
}

#[test]
fn mullow_planted_ov() {
    assert!(planted::<OV>("OV"));
}

/// the digits of a coefficient against its value, sum_r d_r 2^(16 r) - x 2^k per lane in octo-double, within 8; the
/// control, one digit one off, must miss it
fn digit_check<E: Expansion<Native>>(mutate: bool) -> f64 {
    let mut r = Rng(5);
    let mut worst = 0.0f64;
    for it in 0..2000 {
        let e = (r.unit() * 40.0) as i32 - 20;
        let lanes: [OD; 8] = std::array::from_fn(|_| rand_od(&mut r, e as f64));
        let x: E = make(&lanes);
        let t = 28;
        let w = 16 * t as i32 - 2;
        let k: [i32; 8] = std::array::from_fn(|_| w - e - 1 - (it % 7));
        let mut dv = vec![V8::zero(); t];
        multidouble::series::digits(&x, &k, t, &mut dv);
        let mut d: Vec<[f64; 8]> = dv.iter().map(|v| v.to_array()).collect();
        if mutate && it == 0 {
            d[3][2] += 1.0;
        }
        for l in 0..8 {
            let mut acc = OD::ZERO;
            for (q, dq) in d.iter().enumerate() {
                acc = acc + OD::from_f64(dq[l]).mul_pwr2(exp2i(16.0 * q as f64));
            }
            let xv = od_lane(&x, l).mul_pwr2(exp2i(k[l] as f64));
            let diff = (acc - xv).to_f64().abs();
            worst = if diff.is_finite() {
                worst.max(diff)
            } else {
                f64::INFINITY
            };
        }
    }
    worst
}

#[test]
fn digits_exact() {
    for (name, w, wm) in [
        ("DV", digit_check::<DV>(false), digit_check::<DV>(true)),
        ("QV", digit_check::<QV>(false), digit_check::<QV>(true)),
        ("OV", digit_check::<OV>(false), digit_check::<OV>(true)),
    ] {
        println!("digits {name}: worst {w:.2e}, control {wm:.2e}");
        assert!(w <= 8.0, "{name} digits");
        assert!(wm > 8.0, "{name} digit control did not fail");
    }
}

/// splat of an f64 as an expansion
fn splat<E: Expansion<Native>>(x: f64) -> E {
    make(&[OD::from_f64(x); 8])
}

/// exactly v on every lane, its lower parts zero
fn exact<E: Expansion<Native>>(c: &[E], v: f64) -> bool {
    c.iter()
        .all(|x| (0..8).all(|l| od_lane(x, l).x[0] == v && od_lane(x, l).x[1..].iter().all(|&p| p == 0.0)))
}

/// The edge cases under a control (`Cfg::mutate`, 0 off), each against the reference or its exact value: a product
/// past the FFT tables (8193 ones times one); a lane whose planned scale lies outside f64's range (lane 0 of a =
/// 2^800, 2^-802, 0 and b zero; MUT_ZERO_LANE fails it); 2^e2 on the long route at the ends of the range, 8193
/// copies of 2^-600 times 2^-600 at e2 1200 and of 2^1023 times 2^-1000 at e2 1, exactly 1 and 2^24 (MUT_E2_PLAIN
/// fails it); 2^-1074 and 2^-537 squared; a block too wide for the digits (1 and 2^-1024 squared, spread 1024, no
/// slope); the direct route at e2 = 0 on 2^1023 and 2^-900 (MUT_E2_SPLIT_ALWAYS fails it); and at e2 != 0 on 2^900,
/// 2^-900 at e2 1 and 2^1000, 2^-900 times 2^-100 at e2 100 (MUT_E2_PRESCALE fails it)
fn edges<E: Expansion<Native>>(mutate: u8) -> bool {
    let cfg = Cfg {
        mutate,
        ..Cfg::default()
    };
    let tol = bound::<E>();
    let one: E = splat(1.0);
    let long: Vec<E> = vec![one; 8193];
    let (fx, st) = fast(&long, &[one], 8193, &cfg);
    let (r1, _, _) = compare(&fx, &reference(&long, &[one], 8193), &long, &[one]);
    let lane0 = |x: [f64; 3]| -> Vec<E> {
        x.iter()
            .map(|&v| {
                let mut l = [OD::from_f64(1.0); 8];
                l[0] = OD::from_f64(v);
                make(&l)
            })
            .collect()
    };
    let a = lane0([exp2i(800f64), exp2i(-802f64), 0.0]);
    let b = lane0([0.0, 0.0, 0.0]);
    let (fx2, st2) = fast(&a, &b, 3, &cfg);
    let (r2, _, _) = compare(&fx2, &reference(&a, &b, 3), &a, &b);
    let e2case = |x: f64, y: f64, e2: i32, want: f64| -> bool {
        let xs: Vec<E> = vec![splat(x); 8193];
        let mut acc = vec![E::acc_zero(); 8193];
        let st = mullow_pow2(&xs, &[splat::<E>(y)], 8193, &cfg, e2, &mut acc);
        let c: Vec<E> = acc.iter().map(E::acc_fin).collect();
        st.max_frac < 0.25 && exact(&c, want)
    };
    let e2a = e2case(exp2i(-600f64), exp2i(-600f64), 1200, 1.0);
    let e2b = e2case(exp2i(1023f64), exp2i(-1000f64), 1, exp2i(24f64));
    let tiny = |x: f64| -> f64 {
        let v: Vec<E> = vec![splat(x)];
        let (c, st) = fast(&v, &v, 1, &cfg);
        let (r, _, _) = compare(&c, &reference(&v, &v, 1), &v, &v);
        if st.max_frac < 0.25 {
            r
        } else {
            f64::INFINITY
        }
    };
    let (u1, u2) = (tiny(exp2i(-1074f64)), tiny(exp2i(-537f64)));
    let wide = Cfg {
        scale: false,
        spread: 1024,
        ..cfg
    };
    let w2: Vec<E> = vec![one, splat(exp2i(-1024f64))];
    let mut accw = vec![E::acc_zero(); 2];
    let stw = mullow(&w2, &w2, 2, &wide, &mut accw);
    let cw: Vec<E> = accw.iter().map(E::acc_fin).collect();
    let (rw, _, _) = compare(&cw, &reference(&w2, &w2, 2), &w2, &w2);
    let wide_ok = exact(&cw[..1], 1.0) && rw <= tol && stw.direct > 0;
    let flat = Cfg {
        scale: false,
        blocks: false,
        spread: 2048,
        ..cfg
    };
    let w3: Vec<E> = vec![splat(exp2i(1023f64)), splat(exp2i(-900f64))];
    let mut acc3 = vec![E::acc_zero(); 2];
    let st3 = mullow(&w3, &[one], 2, &flat, &mut acc3);
    let c3: Vec<E> = acc3.iter().map(E::acc_fin).collect();
    let wide0_ok = exact(&c3[..1], exp2i(1023f64)) && exact(&c3[1..], exp2i(-900f64)) && st3.direct > 0;
    let wide_e2 = |a: [f64; 2], b: f64, e2: i32, want: [f64; 2]| -> bool {
        let x: Vec<E> = vec![splat(exp2i(a[0])), splat(exp2i(a[1]))];
        let mut acc = vec![E::acc_zero(); 2];
        let st = mullow_pow2(&x, &[splat::<E>(exp2i(b))], 2, &flat, e2, &mut acc);
        let c: Vec<E> = acc.iter().map(E::acc_fin).collect();
        st.direct > 0 && exact(&c[..1], exp2i(want[0])) && exact(&c[1..], exp2i(want[1]))
    };
    let we1 = wide_e2([900.0, -900.0], 0.0, 1, [901.0, -899.0]);
    let we2 = wide_e2([1000.0, -900.0], -100.0, 100, [1000.0, -900.0]);
    let ok = r1 <= tol
        && r2 <= tol
        && st.max_frac < 0.25
        && st2.max_frac < 0.25
        && e2a
        && e2b
        && u1 <= tol
        && u2 <= tol
        && wide_ok
        && wide0_ok
        && we1
        && we2;
    println!(
        "edges {} (mutate {mutate}): {r1:.1e} {r2:.1e} {e2a} {e2b} {u1:.1e} {u2:.1e} {wide_ok} {wide0_ok} {we1} {we2}",
        E::NP
    );
    ok
}

/// the edge cases and their controls; the zero-lane control only where the case goes by convolution (`zero_lane`):
/// the double- and quad-double cost models form that 3-term pair term by term, where no lane is scaled
fn edges_all<E: Expansion<Native>>(zero_lane: bool) {
    assert!(edges::<E>(0), "edge cases");
    if zero_lane {
        assert!(!edges::<E>(MUT_ZERO_LANE), "the zero-lane control did not fail");
    }
    assert!(!edges::<E>(MUT_E2_PLAIN), "the e2 control did not fail");
    assert!(
        !edges::<E>(MUT_E2_SPLIT_ALWAYS),
        "the e2 = 0 split control did not fail"
    );
    assert!(!edges::<E>(MUT_E2_PRESCALE), "the e2 prescale control did not fail");
}

#[test]
fn mullow_edges() {
    edges_all::<DV>(false);
    edges_all::<QV>(false);
    edges_all::<OV>(true);
}

/// Products at the top of f64's range: f64::MAX times 1 at c_0, the other terms small, by the convolution route
/// (n = 64, so that the pair is convolved): c_0 exactly f64::MAX and the rest within the bound. Control: with
/// MUT_CHUNK_TOP the double- and quad-double outputs are read in chunks there too, and c_0 must come out wrong
fn top_of_range<E: Expansion<Native>>(mutate: u8) -> bool {
    let n = 64;
    let a: Vec<E> = (0..n)
        .map(|i| {
            if i == 0 {
                splat(f64::MAX)
            } else {
                splat(exp2i(-(i as f64)))
            }
        })
        .collect();
    let b: Vec<E> = (0..n)
        .map(|i| {
            if i == 0 {
                splat(1.0)
            } else {
                splat(exp2i(-(2.0 * i as f64)))
            }
        })
        .collect();
    let (fx, st) = fast(
        &a,
        &b,
        n,
        &Cfg {
            mutate,
            ..Cfg::default()
        },
    );
    let (ra, _, _) = compare(&fx, &reference(&a, &b, n), &a, &b);
    let top = exact(&fx[..1], f64::MAX);
    println!(
        "top of range {}: c_0 exactly f64::MAX {top}, rel {ra:.1e}, pairs {} direct {}",
        E::NP,
        st.pairs,
        st.direct
    );
    top && ra <= bound::<E>() && st.pairs > st.direct
}

#[test]
fn mullow_top_of_range() {
    assert!(top_of_range::<DV>(0), "DV");
    assert!(top_of_range::<QV>(0), "QV");
    assert!(top_of_range::<OV>(0), "OV");
    assert!(!top_of_range::<DV>(MUT_CHUNK_TOP), "the DV chunk control did not fail");
    assert!(!top_of_range::<QV>(MUT_CHUNK_TOP), "the QV chunk control did not fail");
}

/// A product of fields with no lane vectors steps and sums without squares or panics
#[test]
fn relaxed_zero_width() {
    let x: Vec<Fl<DV, 0>> = vec![Fl([]); 8];
    let mut p = Relaxed::<DV, 0>::with_min(8, 1);
    for k in 0..8 {
        let _ = p.sum(&x, &x, k, 0, k);
        p.step(&x, &x, k);
    }
    assert_eq!(p.squares, 0);
}

#[test]
fn mullow_empty() {
    let (a, _) = case::<QV>("flat", 16, 3);
    let none: Vec<QV> = Vec::new();
    for (x, y) in [(&none, &a), (&a, &none), (&none, &none)] {
        let (fx, _) = fast(x, y, 16, &Cfg::default());
        assert!(fx.len() == 16 && exact(&fx, 0.0), "empty factors give zeros");
    }
}

// ---- relaxed products

const B: usize = 2;

/// a field series from per-index point values and tangents: coefficient i, point p = 8 b + l. Tangent k of a lane with
/// several (`Lane::NTD`) takes t at point p + k, wrapping, so that each tangent differs from the others.
fn field_series<T: Lane<S = Native>>(
    n: usize,
    v: impl Fn(usize, usize) -> DD,
    t: impl Fn(usize, usize) -> DD,
) -> Vec<Fl<T, B>> {
    let load = |f: &dyn Fn(usize) -> DD| -> Fl<DV, B> {
        let (h, l): (Vec<f64>, Vec<f64>) = (0..8 * B).map(|p| (f(p).hi, f(p).lo)).unzip();
        Fl::load(&h, &l)
    };
    (0..n)
        .map(|i| {
            let fv = load(&|p| v(i, p));
            let ft: Vec<Fl<DV, B>> = (0..T::NTD.max(1)).map(|k| load(&|p| t(i, (p + k) % (8 * B)))).collect();
            Fl(std::array::from_fn(|b| {
                let tb: Vec<DV> = ft.iter().map(|f| f.0[b]).collect();
                T::from_vt_n(fv.0[b], &tb)
            }))
        })
        .collect()
}

/// u and v bit for bit: every lane vector's value and tangents in octo-double
fn same<T: Lane<S = Native>>(u: &[Fl<T, B>], v: &[Fl<T, B>]) -> bool {
    let bits = |x: OV| x.c.map(|p| p.to_array().map(f64::to_bits));
    let coefs = 0..=T::NTD.max(1);
    u.len() == v.len()
        && u.iter().zip(v).all(|(p, q)| {
            (0..B).all(|b| {
                coefs
                    .clone()
                    .all(|c| bits(p.0[b].coef_od(c)) == bits(q.0[b].coef_od(c)))
            })
        })
}

/// The planted quotient y = r / a solved online, y_k = r_k - sum_(i=1..=k) a_i y_(k-i) (a_0 = 1), by the relaxed
/// product of a and y with squares from side s0 (0: none, the naive sums), and the planted square root x of r = x^2,
/// x_k = r_k - sum_(i=1..k-1) x_i x_(k-i) (x_0 = 1/2). Their coefficients and tangents are integers in [-1000, 1000]
/// times 2^-floor(i/4) (a_0 and x_0 without tangents), so every sum is exact and the solutions are the planted ones bit
/// for bit. Returns whether both are.
fn relaxed_exact<T: Lane<S = Native>>(n: usize, s0: usize, mutate: u8) -> bool {
    relaxed_run::<T>(n, s0, mutate, false).0
}

/// `relaxed_exact`, with each order released (`release_below`) once read when `release`: whether both planted
/// solutions are recovered, and the most orders either product held at any step
fn relaxed_run<T: Lane<S = Native>>(n: usize, s0: usize, mutate: u8, release: bool) -> (bool, usize) {
    let mut r = Rng(11);
    let tab: Vec<Vec<f64>> = (0..6)
        .map(|_| (0..n * 8 * B).map(|_| (r.next_u64() % 2001) as f64 - 1000.0).collect())
        .collect();
    let g = |t: usize, i: usize, p: usize| DD::from_f64(tab[t][i * 8 * B + p] * exp2i(-((i / 4) as f64)));
    let a = field_series::<T>(
        n,
        |i, p| if i == 0 { DD::ONE } else { g(0, i, p) },
        |i, p| if i == 0 { DD::ZERO } else { g(1, i, p) },
    );
    let y = field_series::<T>(n, |i, p| g(2, i, p), |i, p| g(3, i, p));
    let x = field_series::<T>(
        n,
        |i, p| if i == 0 { DD::from_f64(0.5) } else { g(4, i, p) },
        |i, p| if i == 0 { DD::ZERO } else { g(5, i, p) },
    );
    let ry: Vec<Fl<T, B>> = (0..n).map(|k| cs_range(&a, &y, k, 0, k)).collect();
    let rx: Vec<Fl<T, B>> = (0..n).map(|k| cs_range(&x, &x, k, 0, k)).collect();
    let mut pa = Relaxed::<T, B>::with_min(n, s0);
    let mut px = Relaxed::<T, B>::with_min(n, s0);
    pa.mutate = mutate;
    px.mutate = mutate;
    let mut ys = vec![Fl::<T, B>::zero(); n];
    let mut xs = vec![Fl::<T, B>::zero(); n];
    let mut held = 0;
    for k in 0..n {
        ys[k] = if k == 0 {
            ry[0]
        } else {
            ry[k] - pa.sum(&a, &ys, k, 1, k)
        };
        xs[k] = match k {
            0 => x[0],
            1 => rx[1],
            _ => rx[k] - px.sum(&xs, &xs, k, 1, k - 1),
        };
        pa.step(&a, &ys, k);
        px.step(&xs, &xs, k);
        if release {
            pa.release_below(k + 1);
            px.release_below(k + 1);
        }
        held = held.max(pa.held()).max(px.held());
    }
    (same(&ys, &y) && same(&xs, &x), held)
}

#[test]
fn relaxed_planted_exact() {
    let run = |n: usize, s: [usize; 4], m: u8| -> [bool; 4] {
        [
            relaxed_exact::<DV>(n, s[0], m),
            relaxed_exact::<QV>(n, s[1], m),
            relaxed_exact::<OV>(n, s[2], m),
            relaxed_exact::<Du>(n, s[3], m),
        ]
    };
    for (n, s) in [(300usize, [4usize; 4]), (300, [16; 4])] {
        let ok = run(n, s, 0);
        println!("relaxed exact n {n}, squares from {s:?}: DV QV OV Du {ok:?}");
        assert!(ok.iter().all(|&o| o), "planted solutions not recovered");
        let ctl = run(n, s, RELAXED_MUT_DROP);
        println!("  control, the first square dropped: {ctl:?} (must be all false)");
        assert!(ctl.iter().all(|&o| !o), "the dropped-square control did not fail");
    }
    // the lanes' own smallest squares, at n with two sides or more of them: 2100 for DV and Du (512), 600 for QV (64)
    // and OV (16); under emulation QV's alone, OV's side being that of the second run above
    let full = !common::emulated();
    let own = [
        full.then(|| {
            (
                relaxed_exact::<DV>(2100, DV::BLOCK_MIN, 0),
                relaxed_exact::<DV>(2100, DV::BLOCK_MIN, RELAXED_MUT_DROP),
            )
        }),
        Some((
            relaxed_exact::<QV>(600, QV::BLOCK_MIN, 0),
            relaxed_exact::<QV>(600, QV::BLOCK_MIN, RELAXED_MUT_DROP),
        )),
        full.then(|| {
            (
                relaxed_exact::<OV>(600, OV::BLOCK_MIN, 0),
                relaxed_exact::<OV>(600, OV::BLOCK_MIN, RELAXED_MUT_DROP),
            )
        }),
        full.then(|| {
            (
                relaxed_exact::<Du>(2100, Du::BLOCK_MIN, 0),
                relaxed_exact::<Du>(2100, Du::BLOCK_MIN, RELAXED_MUT_DROP),
            )
        }),
    ];
    println!("relaxed exact, the lanes' own squares: DV QV OV Du (recovered, control recovered) {own:?}");
    assert!(own.iter().flatten().all(|&(o, c)| o && !c), "the lanes' own squares");
}

/// Releasing the orders read leaves every sum bitwise as it was, and the product holds about 0.6 of its orders
fn release_case<T: Lane<S = Native>>(name: &str, n: usize) {
    let (plain, rel) = (relaxed_run::<T>(n, 8, 0, false), relaxed_run::<T>(n, 8, 0, true));
    let ctl = relaxed_run::<T>(n, 8, RELAXED_MUT_DROP, true);
    println!(
        "relaxed release {name}: n {n}, recovered {} / {}, held {} / {}, control {}",
        plain.0, rel.0, plain.1, rel.1, ctl.0
    );
    assert!(plain.0 && rel.0, "{name}: the planted solutions are not recovered");
    // the plain product's holdings are what the bound must reject, or the bound checks nothing
    assert!(
        plain.1 <= n && plain.1 * 4 >= 3 * n,
        "{name}: the plain product holds {} of {n} orders",
        plain.1
    );
    assert!(
        rel.1 * 4 < 3 * n,
        "{name}: the released product holds {} of {n} orders",
        rel.1
    );
    assert!(!ctl.0, "{name}: the dropped-square control did not fail");
}

#[test]
fn relaxed_release_below() {
    release_case::<DV>("DV", 2048);
    release_case::<QV>("QV", 2048);
}

/// A product refuses a read of a released order, and a square that starts below it
#[test]
#[should_panic(expected = "below the released")]
fn relaxed_release_refuses_read() {
    let z = vec![Fl::<DV, B>::zero(); 64];
    let mut p = Relaxed::<DV, B>::with_min(64, 4);
    for e in 0..40 {
        p.step(&z, &z, e);
    }
    p.release_below(30);
    let _ = p.sum(&z, &z, 30, 1, 29); // not released: fine
    let _ = p.sum(&z, &z, 29, 1, 28);
}

#[test]
#[should_panic(expected = "a square at order")]
fn relaxed_release_refuses_square() {
    let z = vec![Fl::<DV, B>::zero(); 256];
    let mut p = Relaxed::<DV, B>::with_min(256, 4);
    for e in 0..41 {
        p.step(&z, &z, e);
    }
    p.release_below(100);
    p.step(&z, &z, 41);
}

/// Without squares `sum` is bitwise `cs_range`, on a lane with squares (DV) and on one without (F8)
#[test]
fn relaxed_without_squares_is_cs_range() {
    use multidouble::native::F8;
    let mut r = Rng(3);
    let tab: Vec<DD> = (0..40 * 8 * B).map(|_| DD::new(r.sym(), r.sym() * 1e-17)).collect();
    let x = field_series::<DV>(40, |i, p| tab[i * 8 * B + p], |_, _| DD::ZERO);
    let p = Relaxed::<DV, B>::with_min(40, 0);
    let pf = Relaxed::<F8, B>::new(40);
    let xf: Vec<Fl<F8, B>> = x.iter().map(|f| Fl(f.0.map(F8::cst))).collect();
    for k in 0..40 {
        assert!(
            same(&[p.sum(&x, &x, k, 1, k)], &[cs_range(&x, &x, k, 1, k)]),
            "DV order {k}"
        );
        let (u, w) = (pf.sum(&xf, &xf, k, 0, k), cs_range(&xf, &xf, k, 0, k));
        assert!(
            (0..B).all(|b| u.0[b].val().hi.to_array() == w.0[b].val().hi.to_array()),
            "F8 order {k}"
        );
    }
}

/// `sum_lane` is lane vector b of `sum`, bit for bit, on the ranges of a Cauchy product's online use (0..=k, 1..=k and
/// 0..=k-1), with squares from side s0, each order released once read when `release`. Returns whether every lane
/// vector is, and whether the other lane's `sum_lane` (the control) differs somewhere.
fn relaxed_sum_lane<T: Lane<S = Native>>(n: usize, s0: usize, release: bool) -> (bool, bool) {
    let mut r = Rng(11);
    let tab: Vec<DD> = (0..4 * n * 8 * B).map(|_| DD::new(r.sym(), r.sym() * 1e-17)).collect();
    let tab = &tab;
    let at = |a: usize| move |i: usize, p: usize| tab[(a * n + i) * 8 * B + p];
    let x = field_series::<T>(n, at(0), at(1));
    let y = field_series::<T>(n, at(2), at(3));
    let mut pr = Relaxed::<T, B>::with_min(n, s0);
    let (mut ok, mut differs) = (true, false);
    for k in 0..n {
        let mut ranges = vec![(0, k)];
        if k >= 1 {
            ranges.extend([(1, k), (0, k - 1)]);
        }
        for (lo, hi) in ranges {
            let want = [pr.sum(&x, &y, k, lo, hi)];
            let got = [Fl::<T, B>(std::array::from_fn(|b| pr.sum_lane(b, &x, &y, k, lo, hi)))];
            let other = [Fl::<T, B>(std::array::from_fn(|b| {
                pr.sum_lane((b + 1) % B, &x, &y, k, lo, hi)
            }))];
            ok &= same(&want, &got);
            differs |= !same(&want, &other);
        }
        pr.step(&x, &y, k);
        if release {
            pr.release_below(k + 1);
        }
    }
    (ok, differs)
}

#[test]
fn relaxed_sum_lane_is_sum() {
    let all = [
        relaxed_sum_lane::<DV>(150, 4, false),
        relaxed_sum_lane::<QV>(150, 4, false),
        relaxed_sum_lane::<OV>(150, 4, false),
        relaxed_sum_lane::<Du>(150, 4, false),
        relaxed_sum_lane::<QV>(600, QV::BLOCK_MIN, false),
        relaxed_sum_lane::<OV>(600, OV::BLOCK_MIN, false),
    ];
    println!("relaxed sum_lane, (equal, control differs) for DV QV OV Du, QV and OV own squares: {all:?}");
    assert!(all.iter().all(|&(ok, _)| ok), "sum_lane is not lane vector b of sum");
    assert!(all.iter().all(|&(_, d)| d), "the other-lane control did not differ");
}

/// A relaxed product's sums with the shared factors' transforms kept (`keep_max` by default) and without (`keep_max`
/// 0), bit for bit at every order, on random series of length n with the lane's own squares. Returns whether they
/// agree, and whether a product of other series (the control) differs from the kept one somewhere.
fn relaxed_kept_same<T: Lane<S = Native>>(n: usize) -> (bool, bool) {
    let mut r = Rng(29);
    let tab: Vec<DD> = (0..6 * n * 8 * B).map(|_| DD::new(r.sym(), r.sym() * 1e-17)).collect();
    let tab = &tab;
    let at = |a: usize| move |i: usize, p: usize| tab[(a * n + i) * 8 * B + p];
    let x = field_series::<T>(n, at(0), at(1));
    let y = field_series::<T>(n, at(2), at(3));
    let z = field_series::<T>(n, at(4), at(5));
    let (mut pk, mut p0, mut pz) = (
        Relaxed::<T, B>::new(n),
        Relaxed::<T, B>::new(n),
        Relaxed::<T, B>::new(n),
    );
    p0.keep_max = 0;
    let (mut ok, mut differs) = (true, false);
    for k in 0..n {
        let want = [p0.sum(&x, &y, k, 0, k)];
        let got = [pk.sum(&x, &y, k, 0, k)];
        ok &= same(&want, &got);
        differs |= !same(&got, &[pz.sum(&x, &z, k, 0, k)]);
        pk.step(&x, &y, k);
        p0.step(&x, &y, k);
        pz.step(&x, &z, k);
    }
    (ok, differs)
}

#[test]
fn relaxed_kept_transforms_keep_the_bits() {
    let all = [
        relaxed_kept_same::<OV>(1200),
        relaxed_kept_same::<QV>(1200),
        relaxed_kept_same::<DV>(2600),
        relaxed_kept_same::<Ou>(1200),
        relaxed_kept_same::<Qu>(1200),
        relaxed_kept_same::<Qun<2>>(1200),
        relaxed_kept_same::<Oun<2>>(1200),
        relaxed_kept_same::<Du>(2600),
        relaxed_kept_same::<Dun<2>>(2600),
    ];
    println!(
        "relaxed kept against not kept, (equal, control differs) for OV QV DV Ou Qu Qun<2> Oun<2> Du Dun<2>: {all:?}"
    );
    assert!(all.iter().all(|&(ok, _)| ok), "a kept transform changed a sum");
    assert!(all.iter().all(|&(_, d)| d), "the other-series control did not differ");
}

/// `sum_lane` on a product that releases each order once read, so that its sums are drained from the front (past 128
/// orders): still lane vector b of `sum`
#[test]
fn relaxed_sum_lane_after_release() {
    let all = [
        relaxed_sum_lane::<DV>(300, 4, true),
        relaxed_sum_lane::<QV>(300, 4, true),
        relaxed_sum_lane::<OV>(300, 4, true),
        relaxed_sum_lane::<Du>(300, 4, true),
    ];
    println!("relaxed sum_lane after release, (equal, control differs) for DV QV OV Du: {all:?}");
    assert!(
        all.iter().all(|&(ok, _)| ok),
        "sum_lane after release is not lane vector b of sum"
    );
    assert!(all.iter().all(|&(_, d)| d), "the other-lane control did not differ");
}

/// `sum_lane` refuses a read of a released order, as `sum` does (`relaxed_release_refuses_read`)
#[test]
#[should_panic(expected = "below the released")]
fn relaxed_sum_lane_refuses_released_read() {
    let z = vec![Fl::<DV, B>::zero(); 64];
    let mut p = Relaxed::<DV, B>::with_min(64, 4);
    for e in 0..40 {
        p.step(&z, &z, e);
    }
    p.release_below(30);
    let _ = p.sum_lane(0, &z, &z, 30, 1, 29); // not released: fine
    let _ = p.sum_lane(0, &z, &z, 29, 1, 28);
}

/// The planted quotient on full-precision coefficients: a_0 = 1, |a_i| ~ 2^(-2i - 3), |y_i| ~ 2^-0.5i, r = a y in
/// octo-double rounded to the lane; y solved online with relaxed sums (squares from s0) and with naive sums. Returns
/// max_k max_lanes |y_relaxed - y_naive| / sum_i |a_i| |y_(k-i)|.
fn relaxed_accuracy<E: Expansion<Native> + Lane<S = Native>>(n: usize, s0: usize, mutate: u8) -> f64 {
    let mut r = Rng(29);
    let sr = |r: &mut Rng, g: f64, c: f64| -> Vec<Fl<E, B>> {
        (0..n)
            .map(|i| {
                Fl(std::array::from_fn(|_| {
                    make::<E>(&std::array::from_fn(|_| {
                        let e = -g * i as f64 - c + 2.0 * (r.unit() - 0.5);
                        rand_od(r, e)
                    }))
                }))
            })
            .collect()
    };
    let mut a = sr(&mut r, 2.0, 3.0);
    a[0] = Fl::splat(DD::ONE);
    let y = sr(&mut r, 0.5, 0.0);
    let ab = |b: usize| -> (Vec<OV>, Vec<OV>) {
        (
            a.iter().map(|f| promote(&f.0[b])).collect(),
            y.iter().map(|f| promote(&f.0[b])).collect(),
        )
    };
    // r in octo-double, rounded to E
    let rr: Vec<Fl<E, B>> = {
        let per: Vec<Vec<OV>> = (0..B)
            .map(|b| {
                let (x, z) = ab(b);
                mullow_naive(&x, &z, n)
            })
            .collect();
        (0..n)
            .map(|k| Fl(std::array::from_fn(|b| make::<E>(&per[b][k].lanes()))))
            .collect()
    };
    let solve = |s: Option<usize>| -> Vec<Fl<E, B>> {
        let mut p = Relaxed::<E, B>::with_min(n, s.unwrap_or(0));
        p.mutate = mutate;
        let mut ys = vec![Fl::<E, B>::zero(); n];
        for k in 0..n {
            ys[k] = if k == 0 { rr[0] } else { rr[k] - p.sum(&a, &ys, k, 1, k) };
            p.step(&a, &ys, k);
        }
        ys
    };
    let (yr, yn) = (solve(Some(s0)), solve(None));
    let mut worst = 0.0f64;
    for b in 0..B {
        let ah: Vec<[f64; 8]> = a.iter().map(|f| f.0[b].part(0).to_array().map(f64::abs)).collect();
        let yh: Vec<[f64; 8]> = yn.iter().map(|f| f.0[b].part(0).to_array().map(f64::abs)).collect();
        for k in 0..n {
            for l in 0..8 {
                let d = (od_lane(&yr[k].0[b], l) - od_lane(&yn[k].0[b], l)).to_f64().abs();
                let sc: f64 = (0..=k).map(|i| ah[i][l] * yh[k - i][l]).sum();
                worst = if d.is_finite() {
                    worst.max(d / sc)
                } else {
                    f64::INFINITY
                };
            }
        }
    }
    worst
}

#[test]
fn relaxed_accuracy_against_naive() {
    let t = |np: usize| match np {
        2 => 1e-28,
        4 => 1e-58,
        _ => 1e-118,
    };
    let n = if common::emulated() { 300 } else { 700 };
    for (name, s0, w, wc, tol) in [
        (
            "DV",
            16,
            relaxed_accuracy::<DV>(n, 16, 0),
            relaxed_accuracy::<DV>(n, 16, RELAXED_MUT_DROP),
            t(2),
        ),
        (
            "QV",
            16,
            relaxed_accuracy::<QV>(n, 16, 0),
            relaxed_accuracy::<QV>(n, 16, RELAXED_MUT_DROP),
            t(4),
        ),
        (
            "OV",
            16,
            relaxed_accuracy::<OV>(n, 16, 0),
            relaxed_accuracy::<OV>(n, 16, RELAXED_MUT_DROP),
            t(8),
        ),
    ] {
        println!("relaxed accuracy {name} (squares from {s0}, n {n}): {w:.2e}, control {wc:.2e} (bound {tol:.0e})");
        assert!(w <= tol, "{name} relaxed against naive");
        assert!(wc > tol, "{name} dropped-square control did not fail");
    }
}

/// log2 |coefficient i| on lane l: -rate (1 + 0.05 l) i, plus noise of half-width 1 (the shape of the decay of the
/// D 50000 series)
fn decay<E: Expansion<Native>>(r: &mut Rng, rate: f64, len: usize) -> Vec<E> {
    series(
        r,
        len,
        |i, l, r| -rate * (1.0 + 0.05 * l as f64) * i as f64 + 2.0 * (r.unit() - 0.5),
        |_, _| false,
    )
}

/// c_k of the factors promoted to octo-double, summed in octo-double
fn sum_at_od(ao: &[OV], bo: &[OV], k: usize) -> OV {
    let mut acc = <OV as Expansion<Native>>::acc_zero();
    for i in k.saturating_sub(bo.len() - 1)..ao.len().min(k + 1) {
        <OV as Expansion<Native>>::acc_prod(&mut acc, &ao[i], &bo[k - i]);
    }
    <OV as Expansion<Native>>::acc_fin(&acc)
}

/// c_k summed in the expansion itself, as the term-by-term route does
fn sum_at<E: Expansion<Native>>(a: &[E], b: &[E], k: usize) -> E {
    let mut acc = E::acc_zero();
    for i in k.saturating_sub(b.len() - 1)..a.len().min(k + 1) {
        E::acc_prod(&mut acc, &a[i], &b[k - i]);
    }
    E::acc_fin(&acc)
}

/// the outputs to check of a la x lb product to n: around the multiples of 4096 (where the f64 tiles meet; of top / 16
/// rounded up to a power of two, where that is more, and 65536 is one, where the NTT tiles meet), the last, and six
/// more at random
fn sample_ks(la: usize, lb: usize, n: usize, seed: u64) -> Vec<usize> {
    let top = n.min(la + lb - 1);
    let seam = (top / 16).next_power_of_two().max(4096);
    let mut ks: Vec<usize> = vec![0, 1, top - 1];
    for m in 1..=top / seam + 1 {
        ks.extend([seam * m - 1, seam * m, seam * m + 1]);
    }
    let mut r = Rng(seed);
    ks.extend((0..6).map(|_| (r.next_u64() % top as u64) as usize));
    ks.retain(|&k| k < top);
    ks.sort_unstable();
    ks.dedup();
    ks
}

/// What `sampled` found
struct Sampled {
    /// the largest |x_k - c_k| / sum_i |a_i| |b_(k-i)| over the lanes, c_k the sum in octo-double
    fast: f64,
    /// the same for the sum formed in the expansion itself (the term-by-term route's)
    naive: f64,
    /// the same for |x_k - the sum in the expansion|
    apart: f64,
    /// the lanes whose parts differ in any bit from the sum in the expansion, of all lanes sampled
    differ: usize,
    lanes: usize,
}

/// `Sampled` over the sampled outputs ks
fn sampled<E: Expansion<Native>>(x: &[E], ks: &[usize], a: &[E], b: &[E]) -> Sampled {
    let (ao, bo): (Vec<OV>, Vec<OV>) = (a.iter().map(promote).collect(), b.iter().map(promote).collect());
    let ah: Vec<[f64; 8]> = a.iter().map(|v| v.part(0).to_array().map(f64::abs)).collect();
    let bh: Vec<[f64; 8]> = b.iter().map(|v| v.part(0).to_array().map(f64::abs)).collect();
    let mut out = Sampled {
        fast: 0.0,
        naive: 0.0,
        apart: 0.0,
        differ: 0,
        lanes: 8 * ks.len(),
    };
    let rel = |d: f64, ab: f64, w: f64| {
        if d.is_finite() && ab > 0.0 {
            w.max(d / ab)
        } else {
            f64::INFINITY
        }
    };
    for &k in ks {
        let (yo, ye) = (sum_at_od(&ao, &bo, k).lanes(), sum_at::<E>(a, b, k));
        for l in 0..8 {
            let xl = od_lane(&x[k], l);
            let ab: f64 = (k.saturating_sub(b.len() - 1)..a.len().min(k + 1))
                .map(|i| ah[i][l] * bh[k - i][l])
                .sum();
            let yl = od_lane(&ye, l);
            out.fast = rel((xl - yo[l]).to_f64().abs(), ab, out.fast);
            out.naive = rel((yl - yo[l]).to_f64().abs(), ab, out.naive);
            out.apart = rel((xl - yl).to_f64().abs(), ab, out.apart);
            if xl.x != yl.x {
                out.differ += 1;
            }
        }
    }
    out
}

/// One planted pair of factors la x lb terms with decay rates (ra, rb), to n outputs, by `mullow` under a control
/// (0 none): the stats, and `sampled`
fn tiled_case<E: Expansion<Native>>(
    (ra, rb): (f64, f64),
    (la, lb): (usize, usize),
    n: usize,
    mutate: u8,
) -> (Stats, Sampled) {
    let mut r = Rng(31 + la as u64 + 7 * lb as u64);
    let a: Vec<E> = decay(&mut r, ra, la);
    let b: Vec<E> = decay(&mut r, rb, lb);
    let cfg = Cfg {
        mutate,
        ..Cfg::default()
    };
    let (x, st) = fast(&a, &b, n, &cfg);
    let ks = sample_ks(la, lb, n, 5);
    (st, sampled(&x, &ks, &a, &b))
}

/// A tiled case: decay rates of a and b, their lengths, and the outputs
type Tcase = ((f64, f64), (usize, usize), usize);

/// The cases: the D 50000 square of side 8192 at ks 27918 (decay 0.02, 11535 outputs of the 16383); a flat series;
/// mismatched rates, both ways (blocks of unequal lengths); unequal lengths cut short by n
const TILED: [Tcase; 5] = [
    ((0.02, 0.02), (8192, 8192), 11535),
    ((0.0, 0.0), (8192, 8192), 16383),
    ((0.02, 0.007), (8192, 8192), 16383),
    ((0.007, 0.02), (8193, 8192), 16384),
    ((0.01, 0.01), (9000, 5000), 12000),
];

/// the smallest case, a pair of 8193 terms (4097 x 4097, 2 tiles of each factor), for the controls that are slow by
/// the old route
const TILED_SMALL: Tcase = ((0.0, 0.0), (4097, 4097), 8193);

/// the smallest case whose first tile of a meets two tile pairs of one length (4096 x 4096 and 4096 x 2 terms, both
/// transforms of 8192 rows), so that the second takes the first's transform of x; TILED_SMALL's tile pairs (8192,
/// 4096, 4096 and 1 rows) share none
const TILED_REUSE: Tcase = ((0.0, 0.0), (4097, 4098), 8194);

/// Pairs of more than 2^13 terms (past the f64 FFT tables) by the route `flag` selects (MUT_NO_NTT: the f64 FFT's tiles;
/// 0: the NTT, tiled past 2^20 terms; MUT_NTT_TILE: the NTT, tiled past 2^17 terms): at the sampled outputs within the bound of the octo-double sums relative to
/// sum |a_i| |b_(k-i)|, every pair convolved (none term by term, none missing the 1/4 check), by the route asked for;
/// by the tiles, but in TILED_SMALL, a tile of a transformed once for the tiles of b it meets. Reported: the error of
/// the sums formed in the expansion itself (the old route's), and how far the product lies from them
fn tiled_ok<E: Expansion<Native>>(cases: &[Tcase], flag: u8) -> bool {
    let tol = bound::<E>();
    let mut ok = true;
    for &(rates, len, n) in cases {
        let (st, sm) = tiled_case::<E>(rates, len, n, flag);
        println!(
            "{} {} rates {rates:?} {len:?} n {n}: error {:.1e} (bound {tol:.0e}), of the sums in the expansion \
             {:.1e}, apart {:.1e} with {} of {} lanes differing in a bit; pairs {} tiles {} ntt {} reused {} direct {} \
             fallback {} blocks {:?} max_frac {:.3} digits {}",
            if flag & MUT_NO_NTT == 0 { "ntt" } else { "tiled" },
            E::NP,
            sm.fast,
            sm.naive,
            sm.apart,
            sm.differ,
            sm.lanes,
            st.pairs,
            st.tiles,
            st.ntt,
            st.reused,
            st.direct,
            st.fallback,
            st.blocks,
            st.max_frac,
            st.digits
        );
        let route = if flag & MUT_NO_NTT == 0 {
            // one pair (blocks 1 x 1) of more than 2^20 terms (2^17 under MUT_NTT_TILE) is in NTT tiles, any other pair
            // is one transform; the planner may also cut a decaying case into blocks whose pairs are all within the
            // f64 FFT's tables
            let one = st.blocks == (1, 1);
            // a flat pair has no decay to cut it into blocks: it is formed by the NTT
            let flat = rates == (0.0, 0.0);
            if st.ntt == 0 {
                !flat && !one && st.tiles == 0
            } else {
                let lmax = if flag & MUT_NTT_TILE != 0 { 17 } else { 20 };
                (st.tiles > 0) == (one && len.0.min(n) + len.1.min(n) - 1 > 1 << lmax)
            }
        } else {
            st.tiles > 0 && st.ntt == 0 && (st.reused > 0 || (rates, len, n) == TILED_SMALL) && st.max_frac < 0.25
        };
        ok &= sm.fast <= tol && route && st.direct == 0 && st.fallback == 0;
    }
    ok
}

/// The pair just short of the tables, 4096 x 4096 (8191 terms, one convolution), the route the tiles' pairs take: its
/// error is the one the tiles' should match, and no tile is formed
fn untiled_ok<E: Expansion<Native>>() -> bool {
    let (rates, len, n) = ((0.0, 0.0), (4096, 4096), 8191);
    let (st, sm) = tiled_case::<E>(rates, len, n, 0);
    println!(
        "untiled {} {len:?} n {n}: error {:.1e}, of the sums in the expansion {:.1e}; pairs {} tiles {} direct {}",
        E::NP,
        sm.fast,
        sm.naive,
        st.pairs,
        st.tiles,
        st.direct
    );
    sm.fast <= bound::<E>() && st.tiles == 0 && st.ntt == 0 && st.direct == 0 && st.fallback == 0
}

/// the controls of the f64 tiles (MUT_NO_NTT): the first tile dropped, or a's first tile's transform taken for its
/// second (MUT_STALE_X, a reuse keyed on t and L alone), puts the result past the bound; the old route (MUT_NO_TILE)
/// forms the pair term by term, so `direct` and no tiles, which `tiled_ok` fails (not for octo-double, where it takes
/// half a minute)
fn tiled_controls<E: Expansion<Native>>(old_route: bool) {
    let tol = bound::<E>();
    let (rates, len, n) = TILED_SMALL;
    let (st, sm) = tiled_case::<E>(rates, len, n, MUT_NO_NTT | MUT_DROP_TILE);
    println!("tiled {} dropped tile: error {:.1e} tiles {}", E::NP, sm.fast, st.tiles);
    assert!(sm.fast > tol, "{} the dropped-tile control did not fail", E::NP);
    let (st, sm) = tiled_case::<E>(rates, len, n, MUT_NO_NTT | MUT_STALE_X);
    println!("tiled {} stale x: error {:.1e} reused {}", E::NP, sm.fast, st.reused);
    assert!(sm.fast > tol, "{} the stale-x control did not fail", E::NP);
    if old_route {
        let (st, sm) = tiled_case::<E>(rates, len, n, MUT_NO_NTT | MUT_NO_TILE);
        println!(
            "tiled {} old route: error {:.1e} direct {} tiles {}",
            E::NP,
            sm.fast,
            st.direct,
            st.tiles
        );
        assert!(sm.fast <= tol, "{} the old route is within the bound", E::NP);
        assert!(
            st.direct > 0 && st.tiles == 0,
            "{} the old-route control did not fail",
            E::NP
        );
    }
}

#[test]
fn mullow_tiled() {
    // under emulation only the smallest cases, and not octo-double
    let cases: &[Tcase] = if common::emulated() {
        &[TILED_SMALL, TILED_REUSE]
    } else {
        &TILED
    };
    assert!(
        untiled_ok::<DV>() && untiled_ok::<QV>() && untiled_ok::<OV>(),
        "the untiled pair"
    );
    assert!(tiled_ok::<DV>(cases, MUT_NO_NTT), "DV");
    assert!(tiled_ok::<QV>(cases, MUT_NO_NTT), "QV");
    if !common::emulated() {
        assert!(tiled_ok::<OV>(cases, MUT_NO_NTT), "OV");
    }
    tiled_controls::<DV>(true);
    tiled_controls::<QV>(true);
    if !common::emulated() {
        tiled_controls::<OV>(false);
    }
}

/// the bits of every part of every lane of the outputs
fn words<E: Expansion<Native>>(x: &[E]) -> Vec<u64> {
    x.iter()
        .flat_map(|v| (0..E::NP).flat_map(move |i| v.part(i).to_array()))
        .map(f64::to_bits)
        .collect()
}

/// one case of `mullow_outputs_are_pinned`: the outputs' bits, a's first input nudged (the last bit of lane 0's first
/// part flipped) or not. The coefficients' exponents fall as v |i - len/2| (two slopes, which split the series into
/// blocks) within 2^+-1; `route` checks the stats show the route the case is for.
fn pinned_case<E: Expansion<Native>>(
    seed: u64,
    v: f64,
    (la, lb): (usize, usize),
    n: usize,
    nudged: bool,
    mutate: u8,
    route: impl Fn(&Stats) -> bool,
) -> Vec<u64> {
    let mut r = Rng(seed);
    let vee = |len: usize| {
        move |i: usize, _: usize, r: &mut Rng| -v * (i as f64 - (len / 2) as f64).abs() + 2.0 * (r.unit() - 0.5)
    };
    let mut a: Vec<E> = series(&mut r, la, vee(la), |_, _| false);
    let b: Vec<E> = series(&mut r, lb, vee(lb), |_, _| false);
    if nudged {
        let mut p: Vec<V8> = (0..E::NP).map(|i| a[0].part(i)).collect();
        let mut l0 = p[0].to_array();
        l0[0] = f64::from_bits(l0[0].to_bits() ^ 1);
        p[0] = V8::from_array(l0);
        a[0] = E::from_parts(&p);
    }
    let cfg = Cfg {
        mutate,
        ..Cfg::default()
    };
    let (x, st) = fast(&a, &b, n, &cfg);
    assert!(route(&st) && st.direct == 0 && st.fallback == 0, "{st:?}");
    words(&x)
}

fn mullow_outputs(nudged: bool) -> Vec<Vec<u64>> {
    vec![
        pinned_case::<OV>(1, 0.0, (600, 600), 1199, nudged, 0, |st| st.pairs == 1),
        pinned_case::<QV>(2, 0.8, (1200, 1000), 2199, nudged, 0, |st| st.pairs > 1),
        pinned_case::<DV>(3, 0.0, (4097, 4097), 8193, nudged, MUT_NO_NTT, |st| {
            st.tiles == 4 && st.ntt == 0
        }),
        pinned_case::<DV>(3, 0.0, (4097, 4097), 8193, nudged, 0, |st| st.ntt == 1 && st.tiles == 0),
    ]
}

/// `mullow`'s outputs pinned bit for bit on fixed inputs, against hashes recorded with 6.2.1 (the NTT's, when it came), so that a change of
/// the transforms' order or layout that changes a bit fails: one octo-double pair of 1199 terms (transforms of 2048
/// rows), quad-double series in 7 x 7 blocks, and a double-double pair past the FFT tables by the f64 tiles (four
/// tile pairs, MUT_NO_NTT) and by the NTT (one transform). Every backend gives these bits. Control (`assert_pinned`'s): one bit of one input changes each hash.
#[test]
fn mullow_outputs_are_pinned() {
    let names = ["OV pair", "QV blocks", "DV tiles", "DV ntt"];
    let want: [u64; 4] = [
        0x4946_bd7e_18b7_d5bc,
        0xbfdd_5659_f3f3_1124,
        0xf7e5_82e0_000c_7cbc,
        0xb315_abe0_f581_3865,
    ];
    common::assert_pinned(&names, &mullow_outputs(false), &mullow_outputs(true), &want);
}

/// The NTT cases: blocks of 2^12 terms in 16 pairs (decay 0.01: at 0.02 the last outputs lie near 2^-884, where the
/// lowest part of a quad-double is below f64's range and the f64 tiles show the same error), then transforms of 2^17
/// rows, and a pair of 2^17 + 1 terms: one transform of 2^18 rows, and under MUT_NTT_TILE four NTT tiles (one of
/// 65536 x 65536 terms, three with the single last term of a factor)
const NTT_CASES: [Tcase; 3] = [
    ((0.01, 0.01), (16384, 16384), 32767),
    ((0.0, 0.0), (65536, 65536), 131071),
    ((0.0, 0.0), (65537, 65537), 131073),
];

/// A pair of 2^18 - 1 terms (D 190000's size), double and quad-double lanes: one transform of 2^18 rows, and under
/// MUT_NTT_TILE four NTT tiles of 65536 x 65536 terms
const NTT_HUGE: [Tcase; 1] = [((0.0, 0.0), (131072, 131072), 262143)];

/// The pairs past 2^13 terms by the NTT, at the D 50000 shapes and larger: within the same bound as the tiles, with
/// every pair formed by the NTT (none by the f64 FFT, none term by term, no fallback). Controls, each of which must
/// fail the bound: a wrong twiddle, Garner's second term dropped, the first NTT tile dropped; and the flag MUT_NO_NTT
/// must fail the route (no NTT pair).
fn ntt_controls<E: Expansion<Native>>() {
    let tol = bound::<E>();
    let (rates, len, n) = TILED_SMALL;
    for (name, code) in [("twiddle", MUT_NTT_TWIDDLE), ("garner", MUT_NTT_GARNER)] {
        let (st, sm) = tiled_case::<E>(rates, len, n, code);
        println!("ntt {} {name} control: error {:.1e} ntt {}", E::NP, sm.fast, st.ntt);
        assert!(st.ntt > 0 && sm.fast > tol, "{} the {name} control did not fail", E::NP);
    }
    let (st, sm) = tiled_case::<E>(rates, len, n, MUT_NO_NTT);
    assert!(st.ntt == 0 && sm.fast <= tol, "{} the NTT flag control", E::NP);
    // the edge table: quad-double's entry moved to 2^16 sends the pair to the f64 tiles, the others' entries stay
    let (st, sm) = tiled_case::<E>(rates, len, n, MUT_NTT_EDGE);
    assert!(
        (st.ntt == 0) == (E::NP == 4) && (st.tiles > 0) == (E::NP == 4) && sm.fast <= tol,
        "{} the edge control: ntt {} tiles {}",
        E::NP,
        st.ntt,
        st.tiles
    );
    if !common::small_ntt() {
        let (rates, len, n) = NTT_CASES[2];
        let (st, sm) = tiled_case::<E>(rates, len, n, MUT_DROP_TILE | MUT_NTT_TILE);
        println!(
            "ntt {} dropped tile: error {:.1e} tiles {} ntt {}",
            E::NP,
            sm.fast,
            st.tiles,
            st.ntt
        );
        assert!(
            st.tiles > 0 && sm.fast > tol,
            "{} the dropped NTT tile control did not fail",
            E::NP
        );
    }
}

/// The exponent range of the wide case, bits. It is above 256, so that only the planner's limit of 16 times the spread
/// (512 bits) holds it in one block. The most each expansion has, with its lowest part of 53 NP bits under it, for a
/// product whose parts stay normal: the output of 2 range + 53 NP + 30 bits at most 1074 (a part under 2^-1074
/// is lost in the reference as it is in the result), so 460, 416 and 310 bits.
fn wide_range<E: Expansion<Native>>() -> f64 {
    ((1074 - 30 - 53 * E::NP as i64) / 2).min(460) as f64
}

/// One pair of series of `side` terms whose coefficients' exponents are uniform over `wide_range` bits with no trend
/// (cut at the spread of 128 into blocks of a few terms), to the full product: the planner's cheapest plan is one block
/// each and one NTT pair of the widest digits. The stats and `sampled`.
fn wide_case<E: Expansion<Native>>(side: usize, mutate: u8) -> (Stats, Sampled) {
    let range = wide_range::<E>();
    let mut r = Rng(0xb10c + E::NP as u64);
    let mut one = || series(&mut r, side, |_, l, r| -range * r.unit() + l as f64, |_, _| false);
    let (a, b): (Vec<E>, Vec<E>) = (one(), one());
    let n = 2 * side - 1;
    let cfg = Cfg {
        mutate,
        ..Cfg::default()
    };
    let (x, st) = fast(&a, &b, n, &cfg);
    (st, sampled(&x, &sample_ks(side, side, n, 5), &a, &b))
}

/// A block of the planner's widest spread (more than 256 of 512 bits) by one NTT pair: within the bound, with the digits
/// that spread needs (at most 24 bits each, so at least ceil((prec + range + 7) / 24)), none term by term. Controls: a
/// wrong twiddle and Garner's second term dropped fail the bound in the same plan. The random digits only: the digits
/// of the worst case at these counts and bit widths are `exact_at_the_widest_spread` in `ntt.rs`. `mutate` 0 is the
/// check and the two controls are `MUT_NTT_TWIDDLE` and `MUT_NTT_GARNER`; each is its own test, so that the harness
/// runs them side by side.
fn wide_part<E: Expansion<Native>>(side: usize, mutate: u8) {
    let tol = bound::<E>();
    let (st, sm) = wide_case::<E>(side, mutate);
    if mutate != 0 {
        let name = if mutate == MUT_NTT_TWIDDLE { "twiddle" } else { "garner" };
        println!("wide {} {name} control: error {:.1e} ntt {}", E::NP, sm.fast, st.ntt);
        assert!(
            st.ntt == 1 && sm.fast > tol,
            "{} the wide {name} control did not fail",
            E::NP
        );
        return;
    }
    let digits = (53 * E::NP + wide_range::<E>() as usize + 7).div_ceil(24);
    println!(
        "wide {} side {side} range {}: error {:.1e} (bound {tol:.0e}) pairs {} ntt {} tiles {} direct {} fallback {} blocks {:?} \
         digits {} (at least {digits})",
        E::NP,
        wide_range::<E>(),
        sm.fast,
        st.pairs,
        st.ntt,
        st.tiles,
        st.direct,
        st.fallback,
        st.blocks,
        st.digits
    );
    let mut ok = sm.fast <= tol && st.blocks == (1, 1) && st.ntt == 1 && st.tiles == 0 && st.direct == 0;
    ok &= st.fallback == 0 && st.digits >= digits;
    assert!(ok, "{} wide", E::NP);
}

fn wide<E: Expansion<Native>>(mutate: u8, octo: bool) {
    // under emulation and on 32-bit targets a pair of 4097 terms (the least whose product is past the tables), and
    // not octo-double
    if !common::small_ntt() {
        wide_part::<E>(8192, mutate);
    } else if !octo {
        wide_part::<E>(4097, mutate);
    }
}

macro_rules! wide_tests {
    ($($name:ident: $e:ty, $mutate:expr, $octo:expr;)*) => {$(
        #[test]
        fn $name() {
            wide::<$e>($mutate, $octo);
        }
    )*};
}

wide_tests! {
    mullow_ntt_wide_dv: DV, 0, false;
    mullow_ntt_wide_dv_twiddle: DV, MUT_NTT_TWIDDLE, false;
    mullow_ntt_wide_dv_garner: DV, MUT_NTT_GARNER, false;
    mullow_ntt_wide_qv: QV, 0, false;
    mullow_ntt_wide_qv_twiddle: QV, MUT_NTT_TWIDDLE, false;
    mullow_ntt_wide_qv_garner: QV, MUT_NTT_GARNER, false;
    mullow_ntt_wide_ov: OV, 0, true;
    mullow_ntt_wide_ov_twiddle: OV, MUT_NTT_TWIDDLE, true;
    mullow_ntt_wide_ov_garner: OV, MUT_NTT_GARNER, true;
}

#[test]
fn mullow_ntt() {
    // under emulation and on 32-bit targets the smallest cases only, and not octo-double
    let small: &[Tcase] = if common::small_ntt() { &[TILED_SMALL] } else { &TILED };
    assert!(tiled_ok::<DV>(small, 0), "DV small");
    assert!(tiled_ok::<QV>(small, 0), "QV small");
    if !common::small_ntt() {
        assert!(tiled_ok::<OV>(small, 0), "OV small");
        for flag in [0, MUT_NTT_TILE] {
            assert!(tiled_ok::<DV>(&NTT_CASES, flag), "DV long, flag {flag:#x}");
            assert!(tiled_ok::<QV>(&NTT_CASES, flag), "QV long, flag {flag:#x}");
            assert!(tiled_ok::<OV>(&NTT_CASES, flag), "OV long, flag {flag:#x}");
            assert!(tiled_ok::<DV>(&NTT_HUGE, flag), "DV 2^18, flag {flag:#x}");
            assert!(tiled_ok::<QV>(&NTT_HUGE, flag), "QV 2^18, flag {flag:#x}");
        }
    }
    ntt_controls::<DV>();
    ntt_controls::<QV>();
    if !common::small_ntt() {
        ntt_controls::<OV>();
    }
}

/// The tables of the f64 FFT's twiddles, lengths 2^0 to 2^13, under the control `mutate` of `Cfg`
fn twiddle_tables(mutate: u8) -> Vec<&'static [(f64, f64)]> {
    let cfg = Cfg {
        mutate,
        ..Cfg::default()
    };
    (0..=13).map(|m| fft_twiddles(m, &cfg)).collect()
}

/// The structure of a table of length L = 2^m that holds whatever the platform's libm: the angles 0 and pi/2 are exact,
/// and the circle's symmetries hold bit for bit (a quarter turn more multiplies by -i; the reflection about pi/4 swaps
/// the cosine and the sine), the angle pi/4 having equal parts
fn twiddles_have_structure(m: usize, tw: &[(f64, f64)]) -> bool {
    let l = 1usize << m;
    if tw.len() != l / 2 {
        return false;
    }
    let mut ok = l < 2 || tw[0] == (1.0, 0.0);
    ok &= l < 4 || tw[l / 4] == (0.0, -1.0);
    ok &= l < 8 || tw[l / 8].0 == -tw[l / 8].1;
    for k in 0..l / 4 {
        let (x, y) = tw[k];
        ok &= tw[k + l / 4] == (y, -x);
        ok &= k == 0 || tw[l / 4 - k] == (-y, -x);
    }
    ok
}

/// Every entry of a table of length L = 2^m lies within 1e-15 of the cosine and sine of its angle -2 pi k / L, both
/// in quad-double
fn twiddles_near_exact(m: usize, tw: &[(f64, f64)]) -> bool {
    let l = (1usize << m) as f64;
    tw.iter().enumerate().all(|(k, &(c, s))| {
        let (qs, qc) = (QD::PI * QD::from_f64(-2.0 * k as f64 / l)).sin_cos();
        (c - qc.to_f64()).abs() < 1e-15 && (s - qs.to_f64()).abs() < 1e-15
    })
}

/// The twiddles are the platform's own arithmetic and nothing of its libm: every table has its structure exactly and
/// lies within 1e-15 of the quad-double cosines and sines. Controls: the table of `MUT_FFT_TWIDDLE`, one entry of which
/// is one ulp off, loses its structure at the angle pi/4 in every table that has one; and a copy of each table with the
/// last entry's cosine, or its sine, moved by 2e-15 or by 1e-12 is not within 1e-15 of them. The one ulp, 1.1e-16,
/// is below that tolerance.
#[test]
fn fft_twiddles_have_their_structure() {
    let (tables, planted) = (twiddle_tables(0), twiddle_tables(MUT_FFT_TWIDDLE));
    for m in 0..=13 {
        assert!(twiddles_have_structure(m, tables[m]), "m {m}");
        assert!(twiddles_near_exact(m, tables[m]), "m {m}");
        assert_eq!(twiddles_have_structure(m, planted[m]), m < 3, "control, m {m}");
        if let Some(last) = tables[m].len().checked_sub(1) {
            for off in [2e-15, 1e-12] {
                for part in 0..2 {
                    let mut moved = tables[m].to_vec();
                    match part {
                        0 => moved[last].0 += off,
                        _ => moved[last].1 += off,
                    }
                    assert!(
                        !twiddles_near_exact(m, &moved),
                        "control, m {m} part {part} off {off:e}"
                    );
                }
            }
        }
    }
}

/// The control's table differs from the table in one entry of each table from length 8, the cosine at the angle pi/4,
/// by one ulp up
#[test]
fn fft_twiddle_control_is_one_ulp() {
    let (tables, planted) = (twiddle_tables(0), twiddle_tables(MUT_FFT_TWIDDLE));
    for m in 0..=13 {
        let diff: Vec<usize> = (0..tables[m].len())
            .filter(|&k| tables[m][k] != planted[m][k])
            .collect();
        if m < 3 {
            assert!(diff.is_empty(), "m {m}: {diff:?}");
            continue;
        }
        let k = (1 << m) / 8;
        assert_eq!(diff, [k], "m {m}");
        assert_eq!(planted[m][k].0.to_bits(), tables[m][k].0.to_bits() + 1, "m {m}");
        assert_eq!(planted[m][k].1, tables[m][k].1, "m {m}");
    }
}

/// The twiddles pinned bit for bit, against the digest of the tables formed from mpmath at 400 bits alone, each part
/// the real value rounded once to nearest (`scripts/fft_twiddles.py` forms them and compares this digest and the
/// baseline's). libm's `cos` and `sin` of the f64 angle are not those values everywhere, and not the same on every
/// platform. Control (`assert_pinned`'s): the table of `MUT_FFT_TWIDDLE` hashes otherwise.
#[test]
fn fft_twiddles_are_pinned() {
    let words = |mutate: u8| -> Vec<u64> {
        twiddle_tables(mutate)
            .iter()
            .flat_map(|t| t.iter().flat_map(|&(c, s)| [c.to_bits(), s.to_bits()]))
            .collect()
    };
    common::assert_pinned(
        &["twiddles"],
        &[words(0)],
        &[words(MUT_FFT_TWIDDLE)],
        &[0x76ef_d2b1_e51f_fd71],
    );
}

/// A table one ulp off in one entry (`MUT_FFT_TWIDDLE`) leaves the products bit for bit as they are, because each
/// transform value is rounded to an integer, and moves the largest distance of a value from an integer. The second
/// is the control: the planted table reaches the transforms.
#[test]
fn fft_products_do_not_see_a_twiddle_ulp() {
    let mut r = Rng(5);
    let lg = |_: usize, _: usize, r: &mut Rng| 2.0 * (r.unit() - 0.5);
    let a: Vec<DV> = series(&mut r, 1500, lg, |_, _| false);
    let b: Vec<DV> = series(&mut r, 1500, lg, |_, _| false);
    let run = |mutate: u8| {
        fast(
            &a,
            &b,
            1500,
            &Cfg {
                mutate,
                ..Cfg::default()
            },
        )
    };
    let ((x, st), (y, planted)) = (run(0), run(MUT_FFT_TWIDDLE));
    for s in [&st, &planted] {
        assert!(
            s.pairs > 0 && s.direct == 0 && s.tiles == 0 && s.ntt == 0 && s.fallback == 0,
            "{s:?}"
        );
    }
    assert!(words(&x) == words(&y), "the planted twiddle changed a product's bits");
    assert!(
        st.max_frac != planted.max_frac,
        "max_frac {:e} with the planted twiddle, the same without",
        planted.max_frac
    );
}
