//! `powr`, the rational power x^(p/q): the scalars `DD::powr`, `QD::powr` and `OD::powr` against exact powers and an
//! octo-double reference, and the vectors' lanes against the scalars.
//!
//! ```text
//! cargo test --release --test lanes_powr
//! ```
#![allow(clippy::needless_range_loop)]
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::dv::DV;
use multidouble::od::OD;
use multidouble::ov::OV;
use multidouble::qd::QD;
use multidouble::qv::QV;
use multidouble::simd::{self, Kernel, Simd};

/// the exponents p/q of the checks: a power above 1, roots, negative powers, a power reducible to an integer (4/2)
/// and one reducible to a root (6/4)
const PQ: [(i32, u32); 8] = [(13, 10), (-1, 2), (1, 3), (-7, 5), (3, 8), (5, 1), (4, 2), (6, 4)];

/// |a - b| / |b| in octo-double, rounded to f64; infinite where it is NaN, so that a NaN error survives `f64::max`
fn rel(a: OD, b: OD) -> f64 {
    let e = ((a - b) / b).to_f64().abs();
    if e.is_nan() {
        f64::INFINITY
    } else {
        e
    }
}

/// x^(p/q) in octo-double by e^((p/q) ln x), the reference of the double- and quad-double powers: its error is a few
/// units of 2^-424 times |ln x|, far below theirs
fn reference(x: OD, p: i32, q: u32) -> OD {
    (x.ln() * OD::from_ratio(p as i64, q as u64)).exp()
}

/// c^n in octo-double for an integer n, exactly where c^|n| fits (the planted powers), the reciprocal for n < 0
fn od_pow(c: OD, n: i32) -> OD {
    let mut y = OD::from_f64(1.0);
    for _ in 0..n.unsigned_abs() {
        y = y * c;
    }
    if n < 0 {
        OD::from_f64(1.0) / y
    } else {
        y
    }
}

/// the bases of the planted powers: x = c^q is exact in f64 for every q of `PQ`, and so is c^p for p > 0
const BASES: [f64; 4] = [3.0, 1.25, 0.109375, 1.5];

/// the planted bases b = c 2^t: c of `BASES` with t = 0 and +-60, which put x = b^q and y = b^p as far as 2^+-800,
/// and 3 2^t with |t| = 1000 / max(q, |p|), which puts x or y near 2^-1000, where a double-double's low part is
/// subnormal
fn planted_bases(p: i32, q: u32) -> Vec<f64> {
    let tiny = -(1000 / (q as i32).max(p.abs()));
    let mut b: Vec<f64> = BASES
        .iter()
        .flat_map(|&c| [0, 60, -60].map(|t| c * 2f64.powi(t)))
        .collect();
    b.push(3.0 * 2f64.powi(tiny));
    b
}

/// the largest relative error over the planted powers (x = b^q, y = b^p for the bases of `planted_bases`: exact
/// inputs, references exact or the octo-double reciprocal) of `f`, a scalar power rounded to octo-double
fn planted_error(f: impl Fn(f64, i32, u32) -> OD) -> f64 {
    let mut e = 0.0f64;
    for &(p, q) in &PQ {
        for c in planted_bases(p, q) {
            let x = c.powi(q as i32);
            assert_eq!(
                OD::from_f64(x),
                od_pow(OD::from_f64(c), q as i32),
                "{c}^{q} is not exact"
            );
            assert!(
                x.is_normal() && c.powi(p).is_normal(),
                "{c}^{q} or {c}^{p} is not normal"
            );
            e = e.max(rel(f(x, p, q), od_pow(OD::from_f64(c), p)));
        }
    }
    e
}

/// 2000 positive double-doubles with full low parts over 2^-1000 ... 2^1000, by lane of 8
fn random_inputs() -> Vec<DD> {
    let mut r = Rng(0x9c3f_00d1);
    (0..2000)
        .map(|_| {
            let e = (r.next_u64() % 2001) as i32 - 1000;
            let hi = (1.0 + r.unit()) * 2f64.powi(e);
            DD::new(hi, r.sym() * hi * 2f64.powi(-54))
        })
        .collect()
}

/// the largest relative error of `f` over `random_inputs()` and the exponents of `PQ` against `reference`, where the
/// reference power is a normal f64 (no overflow or underflow of the result)
fn random_error(f: impl Fn(DD, i32, u32) -> OD) -> f64 {
    let mut e = 0.0f64;
    for &x in &random_inputs() {
        for &(p, q) in &PQ {
            let want = reference(OD::from_dd(x), p, q);
            let w = want.to_f64().abs();
            if w > 1e-290 && w < 1e290 {
                e = e.max(rel(f(x, p, q), want));
            }
        }
    }
    e
}

/// Pass, written before the first run: over the planted powers (x = b^q exact, b of `planted_bases`, p/q in `PQ`) the
/// double-, quad- and octo-double powers lie within 2^-100, 2^-200 and 2^-400 of b^p, relative, and over 2000 random
/// double-doubles from 2^-1000 to 2^1000 (results normal) the double- and quad-double powers lie within 2^-100 and
/// 2^-200 of the octo-double reference e^((p/q) ln x). The control: the double-double e^((p/q) ln x), the power
/// without the scaling and the root's Newton step, misses 2^-100 over the random inputs, whose |ln x| reaches 693.
#[test]
fn scalar_powers_meet_the_planted_and_the_reference() {
    let dd = planted_error(|x, p, q| OD::from_dd(DD::from_f64(x).powr(p, q)));
    let qd = planted_error(|x, p, q| OD::from_qd(QD::from_f64(x).powr(p, q)));
    let od = planted_error(|x, p, q| OD::from_f64(x).powr(p, q));
    println!("planted: dd {dd:.3e}, qd {qd:.3e}, od {od:.3e}");
    assert!(dd <= 2f64.powi(-100) && qd <= 2f64.powi(-200) && od <= 2f64.powi(-400));
    let dd = random_error(|x, p, q| OD::from_dd(x.powr(p, q)));
    let qd = random_error(|x, p, q| OD::from_qd(QD::from_dd(x).powr(p, q)));
    let naive = random_error(|x, p, q| OD::from_dd((x.ln() * DD::from_ratio(p as i64, q as u64)).exp()));
    println!("random: dd {dd:.3e}, qd {qd:.3e}; control, dd e^((p/q) ln x) {naive:.3e}");
    assert!(dd <= 2f64.powi(-100) && qd <= 2f64.powi(-200));
    assert!(naive > 2f64.powi(-100), "control did not fire");
}

/// whether two double-doubles are the same bits, NaNs as NaNs
fn same(a: DD, b: DD) -> bool {
    (a.hi.to_bits() == b.hi.to_bits() && a.lo.to_bits() == b.lo.to_bits()) || (a.hi.is_nan() && b.hi.is_nan())
}

/// Pass, written before the first run: x^0 is 1 for every x, NaN included; a NaN or negative x gives NaN; +0 and -0
/// give +0 for p > 0 and +inf for p < 0; +inf gives +inf for p > 0 and +0 for p < 0; in double-, quad- and
/// octo-double alike. The control: (-0)^(-1/2) taken as -inf fails the table.
#[test]
fn special_values() {
    let (nan, inf) = (f64::NAN, f64::INFINITY);
    let table: [(f64, i32, f64); 12] = [
        (nan, 0, 1.0),
        (-2.0, 0, 1.0),
        (nan, 3, nan),
        (-2.0, 1, nan),
        (-inf, -1, nan),
        (0.0, 3, 0.0),
        (-0.0, 3, 0.0),
        (0.0, -1, inf),
        (-0.0, -1, inf),
        (inf, 1, inf),
        (inf, -3, 0.0),
        (4.0, 1, 2.0),
    ];
    let check = |wrong: bool| {
        table.iter().all(|&(x, p, want)| {
            let want = if wrong && x == 0.0 && x.is_sign_negative() && p < 0 {
                -inf
            } else {
                want
            };
            let ok = |y: f64| (y.is_nan() && want.is_nan()) || y.to_bits() == want.to_bits();
            ok(DD::from_f64(x).powr(p, 2).hi)
                && ok(QD::from_f64(x).powr(p, 2).to_f64())
                && ok(OD::from_f64(x).powr(p, 2).to_f64())
        })
    };
    assert!(check(false));
    assert!(!check(true), "control did not fire");
}

/// 8 lanes of inputs: random positive values with full low parts, and the special values
fn lane_inputs() -> Vec<[DD; 8]> {
    let mut r = Rng(0x1a2e_5c0f);
    let special = [
        0.0,
        -0.0,
        -1.0,
        f64::INFINITY,
        f64::NAN,
        f64::MIN_POSITIVE,
        f64::from_bits(1),
        1.0,
    ];
    (0..500)
        .map(|i| {
            std::array::from_fn(|_| {
                if i % 4 == 0 && r.next_u64().is_multiple_of(2) {
                    DD::from_f64(special[(r.next_u64() % 8) as usize])
                } else {
                    r.dd(300).abs()
                }
            })
        })
        .collect()
}

fn dv_of<S: Simd>(x: &[DD; 8]) -> DV<S> {
    let (h, l): (Vec<f64>, Vec<f64>) = x.iter().map(|d| (d.hi, d.lo)).unzip();
    DV::load(&h, &l)
}

/// per backend, the count of lanes of `DV::powr`, `QV::powr`, `OV::powr` and `V8::powr` that differ from the scalar
/// power of their value (bit for bit, NaNs as NaNs), and the count for the vectors' power p + 1 against p
#[derive(Clone)]
struct VecVsScalar(Vec<[DD; 8]>);

impl Kernel for VecVsScalar {
    type Output = (usize, usize);
    fn run<S: Simd>(self) -> (usize, usize) {
        let mut bad = (0, 0);
        let qsame =
            |a: QD, b: QD| (0..4).all(|i| a.x[i].to_bits() == b.x[i].to_bits()) || (a.x[0].is_nan() && b.x[0].is_nan());
        let osame = |a: OD, b: OD| {
            (a.to_f64().is_nan() && b.to_f64().is_nan()) || a.x.map(f64::to_bits) == b.x.map(f64::to_bits)
        };
        for x in &self.0 {
            for &(p, q) in &PQ {
                let v = dv_of::<S>(x);
                let (d, d1) = (v.powr(p, q), v.powr(p + 1, q));
                let qv = QV::<S>::from_lanes(&x.map(QD::from_dd));
                let ov = OV::<S>::from_lanes(&x.map(OD::from_dd));
                let (qy, oy, fy) = (qv.powr(p, q).lanes(), ov.powr(p, q).lanes(), v.hi.powr(p, q).to_array());
                for j in 0..8 {
                    let want = x[j].powr(p, q);
                    bad.0 += !same(d.lane(j), want) as usize;
                    bad.0 += !qsame(qy[j], QD::from_dd(x[j]).powr(p, q)) as usize;
                    bad.0 += !osame(oy[j], OD::from_dd(x[j]).powr(p, q)) as usize;
                    let f = DD::from_f64(x[j].hi).powr(p, q).hi;
                    bad.0 += !(fy[j].to_bits() == f.to_bits() || (fy[j].is_nan() && f.is_nan())) as usize;
                    bad.1 += !same(d1.lane(j), want) as usize;
                }
            }
        }
        bad
    }
}

/// Pass, written before the first run: on every backend this CPU has, every lane of `DV::powr`, `QV::powr` and
/// `OV::powr` is bitwise the scalar power of its value and every lane of `V8::powr` is `DD::powr` of its f64 rounded
/// to f64, over 4000 lanes of random values and special values and the exponents of `PQ`. The control: the vectors'
/// power p + 1 differs from the scalar's power p on some lanes.
#[test]
fn vector_powers_are_the_scalar_on_every_lane() {
    for (name, (bad, control)) in simd::for_each_available(VecVsScalar(lane_inputs())) {
        println!("{name}: {bad} lanes differ, the power p + 1 {control}");
        assert_eq!(bad, 0, "{name}");
        assert!(control > 0, "{name}: control did not fire");
    }
}
