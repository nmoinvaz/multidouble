//! `powr`, the rational power x^(p/q): the scalars `DD::powr`, `QD::powr` and `OD::powr` against exact powers and an
//! octo-double reference, the vectors' lanes against the scalars, and `Lane::powr` on every lane type (the tangents
//! p y / (q x) and the jets' coefficients) with `Fl::powr` and the series helper `field::cs_powr`.
//!
//! ```text
//! cargo test --release --test lanes_powr
//! ```
#![allow(clippy::needless_range_loop)]
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::dual::{take_counts, Counted, Dc, Dtn, Du, Dun, Fu, Fun, Lane, Ou, Oun, Qu, Qun, COUNTED_OPS, F8};
use multidouble::dv::DV;
use multidouble::field::{cs_powr, Fl};
use multidouble::jet::{Jet, OJet, QJet};
use multidouble::od::OD;
use multidouble::ov::OV;
use multidouble::qd::QD;
use multidouble::qv::QV;
use multidouble::simd::{self, Kernel, Native, Simd};
use multidouble::v8::V8;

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

/// the f64 inputs of `powr::<f64>`'s check: the leading parts of `random_inputs()` and values a few ulps below powers
/// of two, where the scaling's rounded log2 changes
fn f64_inputs() -> Vec<f64> {
    let mut v: Vec<f64> = random_inputs().iter().map(|x| x.hi).collect();
    v.extend((0..800u64).map(|i| f64::from_bits(2f64.to_bits() - 1 - i % 8) * 2f64.powi((i / 8) as i32 * 9 - 450)));
    v
}

/// the inputs where `f` differs from the correctly rounded x^(p/q), certified from `reference` (the octo-double
/// value 2^-400 relative away from a rounding boundary), over `f64_inputs()` and `PQ` with normal results, and the
/// count of those checked
fn f64_misses(f: impl Fn(f64, i32, u32) -> f64) -> (Vec<String>, usize) {
    let (mut bad, mut n) = (vec![], 0);
    for &x in &f64_inputs() {
        for &(p, q) in &PQ {
            let want = reference(OD::from_f64(x), p, q);
            let w = want.to_f64().abs();
            if !(w > 1e-290 && w < 1e290) {
                continue;
            }
            let d = want.exact();
            let m = d.ldexp(-400);
            let (a, b) = (d.add(&m).to_f64(), d.sub(&m).to_f64());
            assert_eq!(a, b, "{x:e}^({p}/{q}) uncertified");
            n += 1;
            if f(x, p, q).to_bits() != a.to_bits() {
                bad.push(format!("{x:e}^({p}/{q})"));
            }
        }
    }
    (bad, n)
}

/// Pass, written before the first run: `powr::<f64>` is the correctly rounded power on 2800 inputs (normal results) for
/// every exponent of `PQ`, `V8::powr`'s lane there, and f64's sqrt for x^(1/2). Control: the results one ulp up miss on
/// every input.
#[test]
fn f64_power_is_correctly_rounded() {
    use multidouble::powr::powr;
    let (bad, n) = f64_misses(powr::<f64>);
    assert!(
        bad.is_empty(),
        "{} misses of {n}: {:?}",
        bad.len(),
        &bad[..bad.len().min(5)]
    );
    for &x in &f64_inputs() {
        assert_eq!(powr::<f64>(x, 1, 2).to_bits(), x.sqrt().to_bits(), "sqrt {x:e}");
        for &(p, q) in &PQ {
            let lane = V8::<Native>::splat(x).powr(p, q).to_array()[0];
            assert_eq!(lane.to_bits(), powr::<f64>(x, p, q).to_bits(), "{x:e}^({p}/{q})");
        }
    }
    let (up, n) = f64_misses(|x, p, q| f64::from_bits(powr::<f64>(x, p, q).to_bits() + 1));
    assert_eq!(up.len(), n, "control");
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

/// 8 lanes of inputs over the whole range of f64, subnormals included, with full low parts where they stay normal: a
/// third of them within 2^24 of either end, where the scaling takes factors of 2^1000 and the powers of `PQ_ENDS`
/// overflow or underflow; and a special value now and then
fn end_inputs() -> Vec<[DD; 8]> {
    let mut r = Rng(0x7e1d_0a55);
    (0..500)
        .map(|i| {
            std::array::from_fn(|_| {
                let e = match r.next_u64() % 3 {
                    0 => 1023 - (r.next_u64() % 24) as i32,
                    1 => -1074 + (r.next_u64() % 60) as i32,
                    _ => (r.next_u64() % 2098) as i32 - 1074,
                };
                if i % 8 == 0 && r.next_u64().is_multiple_of(4) {
                    return DD::from_f64([0.0, f64::INFINITY, f64::NAN, -2.0][(r.next_u64() % 4) as usize]);
                }
                let hi = (1.0 + r.unit()) * 2f64.powi(e.max(-1022)) * 2f64.powi((e + 1022).min(0));
                DD::new(hi, r.sym() * hi * 2f64.powi(-53))
            })
        })
        .collect()
}

/// exponents that send `end_inputs` past both ends of the range, and the scaling past 2^1000
const PQ_ENDS: [(i32, u32); 8] = [(1, 1), (-1, 1), (3, 2), (-5, 3), (7, 4), (2, 7), (-2, 9), (1, 1000)];

/// Pass, written before the first run: on every backend this CPU has, every lane of `DV::powr`, `QV::powr`, `OV::powr`
/// and `V8::powr` is the scalar's power of its value, as in `vector_powers_are_the_scalar_on_every_lane`, over 4000
/// lanes of `end_inputs` and the exponents of `PQ_ENDS`: overflowing and underflowing results, subnormal values and
/// the scaling's steps of 2^1000, which some lanes take and others do not. The control: the power p + 1 differs from
/// the scalar's power p on some lanes.
#[test]
fn vector_powers_are_the_scalar_at_the_range_ends() {
    for (name, (bad, control)) in simd::for_each_available(VecVsScalar(end_inputs(), &PQ_ENDS)) {
        println!("{name}: {bad} lanes differ, the power p + 1 {control}");
        assert_eq!(bad, 0, "{name}");
        assert!(control > 0, "{name}: control did not fire");
    }
}

fn dv_of<S: Simd>(x: &[DD; 8]) -> DV<S> {
    let (h, l): (Vec<f64>, Vec<f64>) = x.iter().map(|d| (d.hi, d.lo)).unzip();
    DV::load(&h, &l)
}

/// per backend, the count of lanes of `DV::powr`, `QV::powr`, `OV::powr` and `V8::powr` that differ from the scalar
/// power of their value (bit for bit, NaNs as NaNs) for the exponents given, and the count for the vectors' power p + 1
/// against p
#[derive(Clone)]
struct VecVsScalar(Vec<[DD; 8]>, &'static [(i32, u32)]);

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
            for &(p, q) in self.1 {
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
    for (name, (bad, control)) in simd::for_each_available(VecVsScalar(lane_inputs(), &PQ)) {
        println!("{name}: {bad} lanes differ, the power p + 1 {control}");
        assert_eq!(bad, 0, "{name}");
        assert!(control > 0, "{name}: control did not fire");
    }
}

/// the values of the tangent checks, one per lane, within 2^+-100: every power of `PQ` and its derivative stay above
/// 2^-650, where an octo-double still holds all its parts above the subnormals
fn values() -> [DD; 8] {
    [
        DD::from_f64(4.0),
        DD::from_f64(2.0),
        DD::from_f64(0.5),
        DD::new(3.7, 1.3e-17),
        DD::new(1.3e-25, -4.1e-42),
        DD::new(1.7e25, 3.3e8),
        DD::from_f64(2f64.powi(-90)),
        DD::new(1.0 + 2f64.powi(-40), 2f64.powi(-80)),
    ]
}

/// (p / q) x^(p/q - 1) in octo-double, the reference tangent of an input of tangent 1
fn dpow(v: OD, p: i32, q: u32) -> OD {
    reference(v, p - q as i32, q) * OD::from_ratio(p as i64, q as u64)
}

fn od_of_dv(x: DV<Native>) -> [OD; 8] {
    std::array::from_fn(|j| OD::from_dd(x.lane(j)))
}

fn od_of_v8(x: V8<Native>) -> [OD; 8] {
    let a = x.to_array();
    std::array::from_fn(|j| OD::from_f64(a[j]))
}

/// the largest relative error of a lane's tangents (as octo-doubles, one per lane) against `dpow` of the values
fn worst(t: &[OD; 8], v: &[OD; 8], p: i32, q: u32) -> f64 {
    (0..8).map(|j| rel(t[j], dpow(v[j], p, q))).fold(0.0, f64::max)
}

fn same_dv(a: DV<Native>, b: DV<Native>) -> bool {
    (0..8).all(|j| same(a.lane(j), b.lane(j)))
}

fn same_v8(a: V8<Native>, b: V8<Native>) -> bool {
    a.to_array()
        .iter()
        .zip(b.to_array())
        .all(|(x, y)| x.to_bits() == y.to_bits())
}

/// every part of every quad-double lane, bit for bit
fn same_qd(a: &[QD; 8], b: &[QD; 8]) -> bool {
    a.iter()
        .zip(b)
        .all(|(x, y)| (0..4).all(|i| x.x[i].to_bits() == y.x[i].to_bits()))
}

/// The tangent errors of every dual lane at `values()` with tangent 1 and the power p/q (each tangent of the lanes
/// with several), and whether each lane's value is bitwise its value lane's power. `wrong` doubles the tangents before
/// the comparison, the control's wrong result.
fn dual_errors(p: i32, q: u32, wrong: bool) -> Vec<(&'static str, f64, bool)> {
    let w = if wrong { 2.0 } else { 1.0 };
    let v = values();
    let vd = dv_of::<Native>(&v);
    let vq = QV::<Native>::from_lanes(&v.map(QD::from_dd));
    let vo = OV::<Native>::from_lanes(&v.map(OD::from_dd));
    let vf = vd.hi;
    let one = DV::<Native>::splat_f(1.0);
    let (od, oq, of) = (v.map(OD::from_dd), v.map(|x| OD::from_qd(QD::from_dd(x))), od_of_v8(vf));
    let mut out = Vec::new();

    let s = Du { v: vd, d: one }.powr(p, q);
    out.push((
        "Du",
        worst(&od_of_dv(s.d.mul_f(w)), &od, p, q),
        same_dv(s.v, vd.powr(p, q)),
    ));
    let s = Dun::<Native, 3> { v: vd, d: [one; 3] }.powr(p, q);
    let e = (0..3)
        .map(|k| worst(&od_of_dv(s.d[k].mul_f(w)), &od, p, q))
        .fold(0.0, f64::max);
    out.push(("Dun<3>", e, same_dv(s.v, vd.powr(p, q))));
    let s = Dc {
        v: vd,
        r: one,
        i: one.mul_f(-2.0),
    }
    .powr(p, q);
    let i2 = od_of_dv(s.i.mul_f(-w / 2.0));
    out.push((
        "Dc",
        worst(&od_of_dv(s.r.mul_f(w)), &od, p, q).max(worst(&i2, &od, p, q)),
        same_dv(s.v, vd.powr(p, q)),
    ));
    let s = Qu {
        v: vq,
        d: QV::splat(QD::from_f64(1.0)),
    }
    .powr(p, q);
    let t = s.d.mul_pwr2(w).lanes().map(OD::from_qd);
    out.push((
        "Qu",
        worst(&t, &oq, p, q),
        same_qd(&s.v.lanes(), &vq.powr(p, q).lanes()),
    ));
    let s = Qun::<Native, 3> {
        v: vq,
        d: [QV::splat(QD::from_f64(1.0)); 3],
    }
    .powr(p, q);
    let e = (0..3)
        .map(|k| worst(&s.d[k].mul_pwr2(w).lanes().map(OD::from_qd), &oq, p, q))
        .fold(0.0, f64::max);
    out.push(("Qun<3>", e, same_qd(&s.v.lanes(), &vq.powr(p, q).lanes())));
    let s = Ou {
        v: vo,
        d: OV::splat(OD::from_f64(1.0)),
    }
    .powr(p, q);
    out.push((
        "Ou",
        worst(&s.d.mul_pwr2(w).lanes(), &od, p, q),
        s.v.lanes() == vo.powr(p, q).lanes(),
    ));
    let s = Oun::<Native, 3> {
        v: vo,
        d: [OV::splat(OD::from_f64(1.0)); 3],
    }
    .powr(p, q);
    let e = (0..3)
        .map(|k| worst(&s.d[k].mul_pwr2(w).lanes(), &od, p, q))
        .fold(0.0, f64::max);
    out.push(("Oun<3>", e, s.v.lanes() == vo.powr(p, q).lanes()));
    let s = Dtn::<Native, 2> {
        v: vd,
        d: [V8::splat(1.0); 2],
    }
    .powr(p, q);
    let e = (0..2)
        .map(|k| worst(&od_of_v8(s.d[k].mul(V8::splat(w))), &od, p, q))
        .fold(0.0, f64::max);
    out.push(("Dtn<2>", e, same_dv(s.v, vd.powr(p, q))));
    let s = Fu {
        v: vf,
        d: V8::splat(1.0),
    }
    .powr(p, q);
    out.push((
        "Fu",
        worst(&od_of_v8(s.d.mul(V8::splat(w))), &of, p, q),
        same_v8(s.v, vf.powr(p, q)),
    ));
    let s = Fun::<Native, 2> {
        v: vf,
        d: [V8::splat(1.0); 2],
    }
    .powr(p, q);
    let e = (0..2)
        .map(|k| worst(&od_of_v8(s.d[k].mul(V8::splat(w))), &of, p, q))
        .fold(0.0, f64::max);
    out.push(("Fun<2>", e, same_v8(s.v, vf.powr(p, q))));
    out.push(("F8", 0.0, same_v8(F8(vf).powr(p, q).0, vf.powr(p, q))));
    out
}

/// the tolerance of each dual lane's tangent, relative: 2^-100 for double-double tangents, 2^-200 quad-double,
/// 2^-400 octo-double, 2^-50 f64 (F8 has none)
fn dual_tol(name: &str) -> f64 {
    match name {
        "Du" | "Dun<3>" | "Dc" => 2f64.powi(-100),
        "Qu" | "Qun<3>" => 2f64.powi(-200),
        "Ou" | "Oun<3>" => 2f64.powi(-400),
        _ => 2f64.powi(-50),
    }
}

/// Pass: at the values of `values()` with tangent 1 and every p/q of `PQ`, every dual
/// lane's tangent is within its precision's tolerance (`dual_tol`: 2^-100 relative for double-double tangents, 2^-200
/// quad-double, 2^-400 octo-double, 2^-50 f64) of (p / q) x^(p/q - 1) in octo-double, every tangent of `Dc`, `Dun`,
/// `Qun`, `Oun`, `Dtn` and `Fun` included, and every lane's value is bitwise its value lane's power. The controls: the
/// tangents doubled fail every tolerance, and one NaN tangent fails the check.
#[test]
fn dual_tangents_are_the_derivative() {
    let mut nan = od_of_dv(DV::splat_f(1.0));
    nan[5] = OD::from_f64(f64::NAN);
    assert!(
        worst(&nan, &values().map(OD::from_dd), 13, 10) > 1.0,
        "control: a NaN tangent passed"
    );
    for &(p, q) in &PQ {
        for ((name, e, value_ok), (_, ew, _)) in dual_errors(p, q, false).into_iter().zip(dual_errors(p, q, true)) {
            println!("{p}/{q} {name}: tangent error {e:.3e}, doubled {ew:.3e}, value bitwise {value_ok}");
            assert!(value_ok, "{p}/{q} {name}: value");
            assert!(e <= dual_tol(name), "{p}/{q} {name}: tangent error {e:e}");
            if name != "F8" {
                assert!(ew > dual_tol(name), "{p}/{q} {name}: control did not fire");
            }
        }
    }
}

/// the jets' and series' lanes take x = s / (1 - h / c), x_k = s c^-k, with s and c powers of two, so that every
/// coefficient is exact: the scale s by lane
const SC: [f64; 8] = [1.0, 2.0, 0.5, 4.0, 0.25, 1.0, 8.0, 0.5];
/// and the radius c by lane, some negative
const CG: [f64; 8] = [1.0, 2.0, 0.5, 4.0, 0.25, -1.0, -2.0, 8.0];

/// the exponents of the jet checks
const JET_PQ: [(i32, u32); 3] = [(13, 10), (-1, 2), (1, 3)];

/// coefficient k of x = s / (1 - h / c) on the lanes
fn geometric(k: usize) -> [DD; 8] {
    std::array::from_fn(|j| DD::from_f64(SC[j] * CG[j].powi(-(k as i32))))
}

/// the coefficients of x^(p/q) = s^(p/q) (1 - h / c)^(-p/q) on lane j, k < n, in octo-double: s^(p/q) binom(p/q + k -
/// 1, k) c^-k, the binomial by b_k = b_(k-1) (p + q (k - 1)) / (q k)
fn jet_reference(n: usize, p: i32, q: u32) -> Vec<[OD; 8]> {
    let mut b = vec![OD::from_f64(1.0)];
    for k in 1..n {
        let num = p as i64 + q as i64 * (k as i64 - 1);
        b.push(b[k - 1] * OD::from_ratio(num, q as u64 * k as u64));
    }
    (0..n)
        .map(|k| {
            std::array::from_fn(|j| reference(OD::from_f64(SC[j]), p, q) * b[k] / od_pow(OD::from_f64(CG[j]), k as i32))
        })
        .collect()
}

/// the largest of |y_k - ref_k| / (|ref_k| (k + 1) 2^-e) over the coefficients k and lanes j: at most 1 when every
/// coefficient is within (k + 1) 2^-e of the closed form
fn jet_score(s: &[[OD; 8]], p: i32, q: u32, e: i32) -> f64 {
    let r = jet_reference(s.len(), p, q);
    let mut w = 0.0f64;
    for k in 0..s.len() {
        for j in 0..8 {
            w = w.max(rel(s[k][j], r[k][j]) / ((k + 1) as f64 * 2f64.powi(-e)));
        }
    }
    w
}

/// x^(p/q) of x = s / (1 - h / c) on each jet type, its coefficients in octo-double; `nudge` scales coefficient N / 2
/// by 1 + 2^8 2^-e for the control (e the precision's exponent of `jet_score`)
fn jet_powers<const N: usize>(p: i32, q: u32, nudge: bool) -> [(&'static str, f64); 3] {
    let bump = |e: i32| OD::from_f64(1.0) + OD::from_f64(if nudge { 2f64.powi(-e + 8) } else { 0.0 });
    let mut xd = Jet::<Native, N> { c: [DV::zero(); N] };
    let mut xq = QJet::<Native, N> {
        c: [QV::from_dv(DV::zero()); N],
    };
    let mut xo = OJet::<Native, N> {
        c: [OV::from_dv(DV::zero()); N],
    };
    for k in 0..N {
        let x = geometric(k);
        xd.c[k] = dv_of(&x);
        xq.c[k] = QV::from_lanes(&x.map(QD::from_dd));
        xo.c[k] = OV::from_lanes(&x.map(OD::from_dd));
    }
    let mut sd: Vec<[OD; 8]> = xd.powr(p, q).c.iter().map(|v| od_of_dv(*v)).collect();
    sd[N / 2] = sd[N / 2].map(|v| v * bump(100));
    let mut sq: Vec<[OD; 8]> = xq.powr(p, q).c.iter().map(|v| v.lanes().map(OD::from_qd)).collect();
    sq[N / 2] = sq[N / 2].map(|v| v * bump(200));
    let mut so: Vec<[OD; 8]> = xo.powr(p, q).c.iter().map(|v| v.lanes()).collect();
    so[N / 2] = so[N / 2].map(|v| v * bump(400));
    [
        ("Jet", jet_score(&sd, p, q, 100)),
        ("QJet", jet_score(&sq, p, q, 200)),
        ("OJet", jet_score(&so, p, q, 400)),
    ]
}

/// Pass: the power x^(p/q) of x = s / (1 - h / c), every coefficient exact (s and c powers of two, c of both signs),
/// has every coefficient k < N within (k + 1) 2^-100 of the closed form s^(p/q) binom(p/q + k - 1, k) c^-k, relative,
/// on `Jet<N>`, (k + 1) 2^-200 on `QJet<N>` and (k + 1) 2^-400 on `OJet<N>`, for N = 8 and 24 and p/q of `JET_PQ`.
/// The input is geometric because the recurrence loses digits with k where the power's coefficients fall faster than
/// its terms, as the root's recurrence does: about k^2 roundings by order k for (c + h)^2, whose double zero the
/// power's branch point sits on, and a factor that grows exponentially for e^h, whose coefficients fall like 1 / k!.
/// The control: coefficient N / 2 scaled by 1 + 2^8 2^-e (e = 100, 200, 400) fails each.
#[test]
fn jet_powers_have_the_binomial_coefficients() {
    common::big_stack(|| {
        for &(p, q) in &JET_PQ {
            for (n, (good, bad)) in [
                (8, (jet_powers::<8>(p, q, false), jet_powers::<8>(p, q, true))),
                (24, (jet_powers::<24>(p, q, false), jet_powers::<24>(p, q, true))),
            ] {
                for ((name, g), (_, b)) in good.into_iter().zip(bad) {
                    println!("{p}/{q} {name}<{n}>: score {g:.3e}, nudged {b:.3}");
                    assert!(g <= 1.0, "{p}/{q} {name}<{n}>: score {g}");
                    assert!(b > 1.0, "{p}/{q} {name}<{n}>: control did not fire");
                }
            }
        }
    });
}

/// whether every coefficient of two jets is bitwise the same
fn same_jet<const N: usize>(a: &Jet<Native, N>, b: &Jet<Native, N>) -> bool {
    (0..N).all(|k| same_dv(a.c[k], b.c[k]))
}

/// Pass, written before the first run: the power formed one order at a time by `powr_at` is bitwise `powr` on
/// `Jet<16>`, `QJet<16>` and `OJet<16>`, and on a lane without coefficients `powr_at` is `powr`; `Fl::powr` is each
/// lane vector's `powr`; `Counted<Du>` gives `Du`'s bits and counts one division. The control: an order skipped (its
/// coefficient left as the input's) differs from `powr`.
#[test]
fn order_by_order_powers_and_wrappers_match() {
    common::big_stack(|| {
        let (p, q) = (13, 10);
        let mut x = Jet::<Native, 16> { c: [DV::zero(); 16] };
        for k in 0..16 {
            x.c[k] = dv_of(&geometric(k));
        }
        let s = x.powr(p, q);
        let mut by = x;
        for k in 0..16 {
            Lane::powr_at(&x, p, q, k, &mut by);
        }
        assert!(same_jet(&by, &s), "Jet: powr_at");
        let mut skipped = x;
        for k in (0..16).filter(|&k| k != 5) {
            Lane::powr_at(&x, p, q, k, &mut skipped);
        }
        assert!(!same_jet(&skipped, &s), "control did not fire");

        let mut xq = QJet::<Native, 16> {
            c: [QV::from_dv(DV::zero()); 16],
        };
        let mut xo = OJet::<Native, 16> {
            c: [OV::from_dv(DV::zero()); 16],
        };
        for k in 0..16 {
            xq.c[k] = QV::from_lanes(&geometric(k).map(QD::from_dd));
            xo.c[k] = OV::from_lanes(&geometric(k).map(OD::from_dd));
        }
        let (s, mut by) = (xq.powr(p, q), xq);
        for k in 0..16 {
            Lane::powr_at(&xq, p, q, k, &mut by);
        }
        assert!(
            (0..16).all(|k| same_qd(&by.c[k].lanes(), &s.c[k].lanes())),
            "QJet: powr_at"
        );
        let (s, mut by) = (xo.powr(p, q), xo);
        for k in 0..16 {
            Lane::powr_at(&xo, p, q, k, &mut by);
        }
        assert!((0..16).all(|k| by.c[k].lanes() == s.c[k].lanes()), "OJet: powr_at");

        let v = dv_of::<Native>(&values());
        let du = Du { v, d: DV::splat_f(1.0) };
        let mut at = Du {
            v: DV::zero(),
            d: DV::zero(),
        };
        Lane::powr_at(&du, p, q, 3, &mut at);
        let s = du.powr(p, q);
        assert!(same_dv(at.v, s.v) && same_dv(at.d, s.d), "Du: powr_at");
        let du1 = Du {
            v: v.mul_f(3.0),
            d: DV::splat_f(-1.0),
        };
        let f = Fl::<Du<Native>, 2>([du, du1]).powr(p, q);
        let s1 = du1.powr(p, q);
        assert!(
            same_dv(f.0[0].v, s.v) && same_dv(f.0[0].d, s.d) && same_dv(f.0[1].v, s1.v) && same_dv(f.0[1].d, s1.d),
            "Fl::powr"
        );
        take_counts();
        let cs = Counted(du).powr(p, q);
        let n = take_counts();
        assert!(same_dv(cs.0.v, s.v) && same_dv(cs.0.d, s.d), "Counted: bits");
        let div = COUNTED_OPS.iter().position(|&o| o == "div").unwrap();
        assert_eq!((n[div], n.iter().sum::<u64>()), (1, 1), "Counted: counts {n:?}");
    });
}

/// Pass: the series g = f^(p/q) of f = s / (1 - t / c) in fields of `DV` (the lanes of `geometric`, p/q of
/// `JET_PQ`), formed by `cs_powr` one coefficient at a time to order 23, has every coefficient within (k + 1) 2^-100 of
/// the closed form of `jet_reference`. The control: the series formed with q + 1 for q fails.
#[test]
fn series_powers_have_the_binomial_coefficients() {
    let n = 24;
    let f: Vec<Fl<DV<Native>, 1>> = (0..n).map(|k| Fl([dv_of(&geometric(k))])).collect();
    let series = |p: i32, q: u32| -> Vec<[OD; 8]> {
        let mut g: Vec<Fl<DV<Native>, 1>> = Vec::new();
        for k in 0..n {
            let c = cs_powr(&g, &f, p, q, k);
            g.push(c);
        }
        g.iter().map(|c| od_of_dv(c.0[0])).collect()
    };
    for &(p, q) in &JET_PQ {
        let good = jet_score(&series(p, q), p, q, 100);
        let bad = jet_score(&series(p, q + 1), p, q, 100);
        println!("{p}/{q} cs_powr: score {good:.3e}, with q + 1 {bad:.3e}");
        assert!(good <= 1.0, "{p}/{q}: score {good}");
        assert!(bad > 1.0, "{p}/{q}: control did not fire");
    }
}

/// the bits of the powers on the dual lanes and the jets at `values()` and `geometric`, for the pins: `nudged`
/// moves lane 3's value by one ulp of its lo part
fn powr_outputs(nudged: bool) -> Vec<Vec<u64>> {
    let (p, q) = (13, 10);
    let mut v = values();
    if nudged {
        v[3] = DD::new(v[3].hi, v[3].lo.next_up());
    }
    let vd = dv_of::<Native>(&v);
    let bits = |x: DV<Native>| -> Vec<u64> {
        (0..8)
            .flat_map(|j| [x.lane(j).hi.to_bits(), x.lane(j).lo.to_bits()])
            .collect()
    };
    let qbits = |x: QV<Native>| -> Vec<u64> { x.lanes().iter().flat_map(|q| q.x.map(f64::to_bits)).collect() };
    let s = Du {
        v: vd,
        d: DV::splat_f(1.0),
    }
    .powr(p, q);
    let mut dual: Vec<u64> = [bits(s.v), bits(s.d)].concat();
    let s = Qu {
        v: QV::from_lanes(&v.map(QD::from_dd)),
        d: QV::splat(QD::from_f64(1.0)),
    }
    .powr(p, q);
    dual.extend(qbits(s.v).into_iter().chain(qbits(s.d)));
    let s = Fu {
        v: vd.hi,
        d: V8::splat(1.0),
    }
    .powr(p, q);
    dual.extend(s.v.to_array().iter().chain(&s.d.to_array()).map(|x| x.to_bits()));
    let mut x = Jet::<Native, 8> { c: [DV::zero(); 8] };
    for k in 0..8 {
        let mut g = geometric(k);
        if nudged && k == 0 {
            g[3] = DD::new(g[3].hi, g[3].hi * 2f64.powi(-60));
        }
        x.c[k] = dv_of(&g);
    }
    let jet: Vec<u64> = x.powr(p, q).c.iter().flat_map(|v| bits(*v)).collect();
    vec![dual, jet]
}

/// The pins of the powers' bits, the same on every backend (the CI runs each): `Du`, `Qu` and `Fu` at `values()`,
/// and `Jet<8>` at `geometric`. The control (`assert_pinned`'s): one ulp of one lane's input changes each digest.
#[test]
fn powr_bits_are_pinned() {
    let names = ["dual", "jet"];
    let want = [0x099e_ac98_509c_ca09, 0xa523_f2c8_8868_a153];
    let words = powr_outputs(false);
    let bad = common::pin_mismatches(&names, &words, &powr_outputs(true), &want);
    println!("{bad:?}");
    assert!(bad.is_empty(), "{bad:?}");
}

/// The extreme powers: (x, p, q, planted) with x^(p/q) normal where x^|p| or x 2^(-k q) lies outside f64's range,
/// planted where x = c^q exactly and the reference is c^p by `od_pow`, otherwise the octo-double `reference`
fn extreme_cases() -> Vec<(DD, i32, u32, OD)> {
    let c = 31.0 / 32.0;
    let c3 = DD::from_f64(c * c * c);
    let one40 = DD::new(1.0, 2f64.powi(-40));
    let mut v = vec![
        (c3, 4000, 3, od_pow(OD::from_f64(c), 4000)),
        (c3, -4000, 3, od_pow(OD::from_f64(c), -4000)),
        (DD::from_f64(c), 4000, 1, od_pow(OD::from_f64(c), 4000)),
    ];
    for (x, p, q) in [
        (DD::from_f64(0.5), 1, 2000),
        (DD::from_f64(0.5), -1, 2000),
        (DD::new(1.5 * 2f64.powi(-1000), 0.0), 3, 4000),
        (DD::from_f64(1e300), 1, 4_000_000_000),
        (one40, i32::MAX, 1),
        (one40, i32::MIN, 3),
    ] {
        v.push((x, p, q, reference(OD::from_dd(x), p, q)));
    }
    v
}

/// Pass, written before the first run: over `extreme_cases` (x^|p| up to 2^3900 and x 2^(-k q) up to 2^1999 where the
/// result lies within 2^+-200, q up to 4e9 and |p| up to 2^31), every double-, quad- and octo-double power lies within
/// (1 + |p| / q) 2^-100, 2^-200 and 2^-400 of the reference, relative: the squaring's error grows like |p| / q
/// roundings, as the power's condition number does. The controls: +inf for the first case's double-double power (what
/// the power of the base scaled to [1, 8) gave, 7.27^1333) fails, and so does every double-double power scaled by
/// 1 + 2^4 of its tolerance.
#[test]
fn extreme_exponents_stay_in_range() {
    let cases = extreme_cases();
    let tol = |p: i32, q: u32, e: i32| (1.0 + p.unsigned_abs() as f64 / q as f64) * 2f64.powi(-e);
    let mut ok = true;
    for &(x, p, q, want) in &cases {
        let (dd, qd, od) = (
            rel(OD::from_dd(x.powr(p, q)), want),
            rel(OD::from_qd(QD::from_dd(x).powr(p, q)), want),
            rel(OD::from_dd(x).powr(p, q), want),
        );
        println!(
            "{:.3e}^({p}/{q}): dd {:.2}, qd {:.2}, od {:.2} of the tolerance",
            x.hi,
            dd / tol(p, q, 100),
            qd / tol(p, q, 200),
            od / tol(p, q, 400)
        );
        ok &= dd <= tol(p, q, 100) && qd <= tol(p, q, 200) && od <= tol(p, q, 400);
        let bumped = OD::from_dd(x.powr(p, q)) * (OD::from_f64(1.0) + OD::from_f64(16.0 * tol(p, q, 100)));
        assert!(rel(bumped, want) > tol(p, q, 100), "{p}/{q}: control did not fire");
    }
    let (_, p, q, want) = cases[0];
    assert!(
        rel(OD::from_f64(f64::INFINITY), want) > tol(p, q, 100),
        "control: +inf passed"
    );
    assert!(ok);
}

/// Pass, written before the first run: at values within a factor 2^4 of f64::MAX with tangent 1, the tangents of `Du`,
/// `Dtn`, `Qu`, `Ou` and `Fu` for p/q = 2/2, 4/4, 3/4, 1/2 and 5/6 are within `dual_tol` of (p / q) x^(p/q - 1), as at
/// moderate values: their factor is formed as (y / x) (p / q), and y p and x q, which overflow there, are never formed.
/// The control: `Du`'s factor as y p / (x q), which gives NaN for 2/2 and 0 for 3/4, fails.
#[test]
fn tangent_factor_stays_finite_near_the_top() {
    let big = [
        1.5 * 2f64.powi(1023),
        2f64.powi(1023),
        1.9 * 2f64.powi(1023),
        1.1 * 2f64.powi(1022),
        f64::MAX,
        1.25 * 2f64.powi(1020),
        2f64.powi(1020),
        1.75 * 2f64.powi(1021),
    ];
    let v = big.map(DD::from_f64);
    let (vd, od) = (dv_of::<Native>(&v), v.map(OD::from_dd));
    let one = DV::<Native>::splat_f(1.0);
    for (p, q) in [(2, 2), (4, 4), (3, 4), (1, 2), (5, 6)] {
        let mut e = Vec::new();
        e.push(("Du", worst(&od_of_dv(Du { v: vd, d: one }.powr(p, q).d), &od, p, q)));
        let s = Dtn::<Native, 1> {
            v: vd,
            d: [V8::splat(1.0)],
        }
        .powr(p, q);
        e.push(("Dtn<1>", worst(&od_of_v8(s.d[0]), &od, p, q)));
        let s = Qu {
            v: QV::<Native>::from_lanes(&v.map(QD::from_dd)),
            d: QV::splat(QD::from_f64(1.0)),
        }
        .powr(p, q);
        e.push(("Qu", worst(&s.d.lanes().map(OD::from_qd), &od, p, q)));
        let s = Ou {
            v: OV::<Native>::from_lanes(&od),
            d: OV::splat(OD::from_f64(1.0)),
        }
        .powr(p, q);
        e.push(("Ou", worst(&s.d.lanes(), &od, p, q)));
        let s = Fu {
            v: vd.hi,
            d: V8::splat(1.0),
        }
        .powr(p, q);
        e.push(("Fu", worst(&od_of_v8(s.d), &od, p, q)));
        for (name, err) in e {
            println!("{p}/{q} {name}: tangent error {err:.3e}");
            assert!(err <= dual_tol(name), "{p}/{q} {name}: {err:e}");
        }
        let y = vd.powr(p, q);
        let old = y.mul_f(p as f64) / vd.mul_f(q as f64);
        let e = worst(&od_of_dv(old), &od, p, q);
        if (p, q) == (2, 2) || (p, q) == (3, 4) {
            println!("{p}/{q} control, y p / (x q): {e:.3e}");
            assert!(e > dual_tol("Du"), "{p}/{q}: control did not fire");
        }
    }
}
