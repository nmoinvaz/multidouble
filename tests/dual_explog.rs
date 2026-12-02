//! `exp` and `ln` on the lanes: `V8::exp` and `V8::ln` against the double-double functions, and `Lane::exp` and
//! `Lane::ln` on every lane type (the tangents t e^x and t / x and the jets' coefficients) with `Fl::exp` and `Fl::ln`.
//! The vectors `DV`, `QV` and `OV` are checked against the scalar functions in `lanes_explog`.
//!
//! ```text
//! cargo test --release --test dual_explog
//! ```
#![allow(clippy::needless_range_loop)]
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::dual::{take_counts, Counted, Dc, Dtn, Du, Dun, Fu, Fun, Lane, Ou, Oun, Qu, Qun, COUNTED_OPS, F8};
use multidouble::dv::DV;
use multidouble::field::Fl;
use multidouble::jet::{Jet, OJet, QJet};
use multidouble::od::OD;
use multidouble::ov::OV;
use multidouble::qd::QD;
use multidouble::qv::QV;
use multidouble::simd::{self, Kernel, Native, Simd};
use multidouble::v8::V8;

/// |a - b| / |b| in octo-double, rounded to f64; infinite where it is NaN, so that a NaN error survives `f64::max`
fn rel(a: OD, b: OD) -> f64 {
    let e = ((a - b) / b).to_f64().abs();
    if e.is_nan() {
        f64::INFINITY
    } else {
        e
    }
}

/// the two functions of the checks
#[derive(Clone, Copy, Debug, PartialEq)]
enum F {
    Exp,
    Ln,
}

/// 8 lanes of f64 inputs for `V8`: random values over the whole range of `exp` (-750 ... 715, past both ends) and of
/// `ln` (2^-1074 ... 2^1023), and the special values
fn v8_inputs() -> Vec<[f64; 8]> {
    let mut r = Rng(0x5e1d_77a3);
    let special = [
        0.0,
        -0.0,
        -1.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        f64::MIN_POSITIVE,
        f64::from_bits(1),
    ];
    (0..1000)
        .map(|i| {
            std::array::from_fn(|_| match (i % 3, r.next_u64() % 4) {
                (0, 0) => special[(r.next_u64() % 8) as usize],
                (1, _) => -750.0 + 1465.0 * r.unit(),
                _ => (1.0 + r.unit()) * 2f64.powi((r.next_u64() % 2098) as i32 - 1074),
            })
        })
        .collect()
}

/// per backend, the count of lanes of `V8::exp` and `V8::ln` that differ from the double-double function of the lane
/// rounded to f64 (bit for bit, NaNs as NaNs), and the count for `V8::exp` against the logarithm
#[derive(Clone)]
struct V8VsScalar(Vec<[f64; 8]>);

impl Kernel for V8VsScalar {
    type Output = (usize, usize);
    fn run<S: Simd>(self) -> (usize, usize) {
        let same = |a: f64, b: f64| a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan());
        let mut bad = (0, 0);
        for x in &self.0 {
            let v = V8::<S>::from_array(*x);
            let (e, l) = (v.exp().to_array(), v.ln().to_array());
            for j in 0..8 {
                let (we, wl) = (DD::from_f64(x[j]).exp().hi, DD::from_f64(x[j]).ln().hi);
                bad.0 += !same(e[j], we) as usize + !same(l[j], wl) as usize;
                bad.1 += !same(e[j], wl) as usize;
            }
        }
        bad
    }
}

/// Pass, written before the first run: on every backend this CPU has, every lane of `V8::exp` and `V8::ln` is the
/// double-double function of its value rounded to f64, bit for bit, over 8000 lanes of random values across both
/// functions' ranges and the special values. The control: `V8::exp` against the logarithm differs on some lanes.
#[test]
fn v8_lanes_are_the_double_double_rounded() {
    for (name, (bad, control)) in simd::for_each_available(V8VsScalar(v8_inputs())) {
        println!("{name}: {bad} lanes differ, exp against ln {control}");
        assert_eq!(bad, 0, "{name}");
        assert!(control > 0, "{name}: control did not fire");
    }
}

fn dv_of<S: Simd>(x: &[DD; 8]) -> DV<S> {
    let (h, l): (Vec<f64>, Vec<f64>) = x.iter().map(|d| (d.hi, d.lo)).unzip();
    DV::load(&h, &l)
}

/// the values of the tangent checks of `exp`, one per lane: e^x and its tangent within 2^-150 ... 2^300, far from
/// both ends of the octo-double's range
fn exp_values() -> [DD; 8] {
    [
        DD::from_f64(0.5),
        DD::from_f64(-3.25),
        DD::from_f64(10.0),
        DD::new(3.7, 1.3e-17),
        DD::from_f64(-40.0),
        DD::new(200.5, 1e-15),
        DD::from_f64(1e-10),
        DD::new(1.0 + 2f64.powi(-40), 2f64.powi(-80)),
    ]
}

/// the values of the tangent checks of `ln`, one per lane, within 2^+-100
fn ln_values() -> [DD; 8] {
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

/// the derivative of f at v in octo-double, the reference tangent of an input of tangent 1
fn deriv(f: F, v: OD) -> OD {
    match f {
        F::Exp => v.exp(),
        F::Ln => OD::from_f64(1.0) / v,
    }
}

fn od_of_dv(x: DV<Native>) -> [OD; 8] {
    std::array::from_fn(|j| OD::from_dd(x.lane(j)))
}

fn od_of_v8(x: V8<Native>) -> [OD; 8] {
    let a = x.to_array();
    std::array::from_fn(|j| OD::from_f64(a[j]))
}

/// the largest relative error of a lane's tangents (as octo-doubles, one per lane) against `deriv` of the values
fn worst(f: F, t: &[OD; 8], v: &[OD; 8]) -> f64 {
    (0..8).map(|j| rel(t[j], deriv(f, v[j]))).fold(0.0, f64::max)
}

fn same(a: DD, b: DD) -> bool {
    a.hi.to_bits() == b.hi.to_bits() && a.lo.to_bits() == b.lo.to_bits()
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

/// f of a lane, by `Lane::exp` or `Lane::ln`
fn ap<L: Lane>(f: F, x: L) -> L {
    match f {
        F::Exp => x.exp(),
        F::Ln => x.ln(),
    }
}

/// f one order at a time, by `Lane::exp_at` or `Lane::ln_at`
fn ap_at<L: Lane>(f: F, x: &L, k: usize, into: &mut L) {
    match f {
        F::Exp => L::exp_at(x, k, into),
        F::Ln => L::ln_at(x, k, into),
    }
}

/// f of a field, by `Fl::exp` or `Fl::ln`
fn ap_fl<const B: usize>(f: F, x: Fl<Du<Native>, B>) -> Fl<Du<Native>, B> {
    match f {
        F::Exp => x.exp(),
        F::Ln => x.ln(),
    }
}

/// f of a double-double vector by its own function
fn ap_dv(f: F, x: DV<Native>) -> DV<Native> {
    match f {
        F::Exp => x.exp(),
        F::Ln => x.ln(),
    }
}

/// f of a quad-double vector by its own function
fn ap_qv(f: F, x: QV<Native>) -> QV<Native> {
    match f {
        F::Exp => x.exp(),
        F::Ln => x.ln(),
    }
}

/// f of an octo-double vector by its own function
fn ap_ov(f: F, x: OV<Native>) -> OV<Native> {
    match f {
        F::Exp => x.exp(),
        F::Ln => x.ln(),
    }
}

/// f of an f64 vector by its own function
fn ap_v8(f: F, x: V8<Native>) -> V8<Native> {
    match f {
        F::Exp => x.exp(),
        F::Ln => x.ln(),
    }
}

/// The tangent errors of every dual lane at f's values with tangent 1 (each tangent of the lanes with several), and
/// whether each lane's value is bitwise its value lane's function. `wrong` doubles the tangents before the comparison,
/// the control's wrong result.
fn dual_errors(f: F, wrong: bool) -> Vec<(&'static str, f64, bool)> {
    let w = if wrong { 2.0 } else { 1.0 };
    let v = match f {
        F::Exp => exp_values(),
        F::Ln => ln_values(),
    };
    let vd = dv_of::<Native>(&v);
    let vq = QV::<Native>::from_lanes(&v.map(QD::from_dd));
    let vo = OV::<Native>::from_lanes(&v.map(OD::from_dd));
    let vf = vd.hi;
    let one = DV::<Native>::splat_f(1.0);
    let (od, oq, of) = (v.map(OD::from_dd), v.map(|x| OD::from_qd(QD::from_dd(x))), od_of_v8(vf));
    let mut out = Vec::new();

    let s = ap(f, Du { v: vd, d: one });
    out.push(("Du", worst(f, &od_of_dv(s.d.mul_f(w)), &od), same_dv(s.v, ap_dv(f, vd))));
    let s = ap(f, Dun::<Native, 3> { v: vd, d: [one; 3] });
    let e = (0..3)
        .map(|k| worst(f, &od_of_dv(s.d[k].mul_f(w)), &od))
        .fold(0.0, f64::max);
    out.push(("Dun<3>", e, same_dv(s.v, ap_dv(f, vd))));
    let s = ap(
        f,
        Dc {
            v: vd,
            r: one,
            i: one.mul_f(-2.0),
        },
    );
    let i2 = od_of_dv(s.i.mul_f(-w / 2.0));
    out.push((
        "Dc",
        worst(f, &od_of_dv(s.r.mul_f(w)), &od).max(worst(f, &i2, &od)),
        same_dv(s.v, ap_dv(f, vd)),
    ));
    let s = ap(
        f,
        Qu {
            v: vq,
            d: QV::splat(QD::from_f64(1.0)),
        },
    );
    let t = s.d.mul_pwr2(w).lanes().map(OD::from_qd);
    out.push(("Qu", worst(f, &t, &oq), same_qd(&s.v.lanes(), &ap_qv(f, vq).lanes())));
    let s = ap(
        f,
        Qun::<Native, 3> {
            v: vq,
            d: [QV::splat(QD::from_f64(1.0)); 3],
        },
    );
    let e = (0..3)
        .map(|k| worst(f, &s.d[k].mul_pwr2(w).lanes().map(OD::from_qd), &oq))
        .fold(0.0, f64::max);
    out.push(("Qun<3>", e, same_qd(&s.v.lanes(), &ap_qv(f, vq).lanes())));
    let s = ap(
        f,
        Ou {
            v: vo,
            d: OV::splat(OD::from_f64(1.0)),
        },
    );
    out.push((
        "Ou",
        worst(f, &s.d.mul_pwr2(w).lanes(), &od),
        s.v.lanes() == ap_ov(f, vo).lanes(),
    ));
    let s = ap(
        f,
        Oun::<Native, 3> {
            v: vo,
            d: [OV::splat(OD::from_f64(1.0)); 3],
        },
    );
    let e = (0..3)
        .map(|k| worst(f, &s.d[k].mul_pwr2(w).lanes(), &od))
        .fold(0.0, f64::max);
    out.push(("Oun<3>", e, s.v.lanes() == ap_ov(f, vo).lanes()));
    let s = ap(
        f,
        Dtn::<Native, 2> {
            v: vd,
            d: [V8::splat(1.0); 2],
        },
    );
    let e = (0..2)
        .map(|k| worst(f, &od_of_v8(s.d[k].mul(V8::splat(w))), &od))
        .fold(0.0, f64::max);
    out.push(("Dtn<2>", e, same_dv(s.v, ap_dv(f, vd))));
    let s = ap(
        f,
        Fu {
            v: vf,
            d: V8::splat(1.0),
        },
    );
    out.push((
        "Fu",
        worst(f, &od_of_v8(s.d.mul(V8::splat(w))), &of),
        same_v8(s.v, ap_v8(f, vf)),
    ));
    let s = ap(
        f,
        Fun::<Native, 2> {
            v: vf,
            d: [V8::splat(1.0); 2],
        },
    );
    let e = (0..2)
        .map(|k| worst(f, &od_of_v8(s.d[k].mul(V8::splat(w))), &of))
        .fold(0.0, f64::max);
    out.push(("Fun<2>", e, same_v8(s.v, ap_v8(f, vf))));
    out.push(("F8", 0.0, same_v8(ap(f, F8(vf)).0, ap_v8(f, vf))));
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

/// Pass, written before the first run: at the values of `exp_values()` and `ln_values()` with tangent 1, every dual
/// lane's tangent is within its precision's tolerance (`dual_tol`: 2^-100 relative for double-double tangents, 2^-200
/// quad-double, 2^-400 octo-double, 2^-50 f64) of e^x or 1 / x in octo-double, every tangent of `Dc`, `Dun`, `Qun`,
/// `Oun`, `Dtn` and `Fun` included, and every lane's value is bitwise its value lane's function. The controls: the
/// tangents doubled fail every tolerance, and one NaN tangent fails the check.
#[test]
fn dual_tangents_are_the_derivative() {
    let mut nan = od_of_dv(DV::splat_f(1.0));
    nan[5] = OD::from_f64(f64::NAN);
    assert!(
        worst(F::Ln, &nan, &ln_values().map(OD::from_dd)) > 1.0,
        "control: a NaN tangent passed"
    );
    for f in [F::Exp, F::Ln] {
        for ((name, e, value_ok), (_, ew, _)) in dual_errors(f, false).into_iter().zip(dual_errors(f, true)) {
            println!("{f:?} {name}: tangent error {e:.3e}, doubled {ew:.3e}, value bitwise {value_ok}");
            assert!(value_ok, "{f:?} {name}: value");
            assert!(e <= dual_tol(name), "{f:?} {name}: tangent error {e:e}");
            if name != "F8" {
                assert!(ew > dual_tol(name), "{f:?} {name}: control did not fire");
            }
        }
    }
}

/// the radius c of the jets' series by lane, powers of two, some negative, so that c^-k is exact
const CG: [f64; 8] = [1.0, 2.0, 0.5, 4.0, 0.25, -1.0, -2.0, 8.0];
/// the scale s of `ln`'s input x = s / (1 - h / c) by lane, none 1, so that ln s is far from zero
const SC: [f64; 8] = [3.0, 2.0, 0.5, 5.0, 0.25, 0.75, 8.0, 1.5];
/// the constant term a of `exp`'s inputs by lane
const A: [f64; 8] = [0.5, -1.25, 3.0, 0.0, 10.0, -7.5, 1.0, 2.25];
/// the slope b of `exp`'s linear input a + b h by lane
const B: [f64; 8] = [1.0, 2.0, -0.5, 3.0, -4.0, 0.25, 8.0, -1.0];

/// The inputs of the jet checks, coefficient k on the lanes, in octo-double:
///
/// * `Ln`: x = s / (1 - h / c), x_k = s c^-k, exact;
/// * `Exp`: x = a - ln(1 - h / c), x_0 = a and x_k = 1 / (k c^k), 1 / k rounded to the jet's precision by its own
///   `recip_int` (`prec`: 2, 4, 8 parts);
/// * linear (`Exp` with `lin`): x = a + b h, exact.
fn jet_input(f: F, lin: bool, prec: usize, k: usize) -> [OD; 8] {
    std::array::from_fn(|j| match (f, lin, k) {
        (F::Ln, _, _) => OD::from_f64(SC[j] * CG[j].powi(-(k as i32))),
        (F::Exp, _, 0) => OD::from_f64(A[j]),
        (F::Exp, true, 1) => OD::from_f64(B[j]),
        (F::Exp, true, _) => OD::from_f64(0.0),
        (F::Exp, false, _) => {
            let r = match prec {
                2 => OD::from_dd(DD::recip_int(k as u64)),
                4 => OD::from_qd(QD::recip_int(k as u64)),
                _ => OD::recip_int(k as u64),
            };
            r * OD::from_f64(CG[j].powi(-(k as i32)))
        }
    })
}

/// The closed forms in octo-double, coefficient k < n on the lanes: ln s and 1 / (k c^k) for `Ln`; e^a c^-k for `Exp`
/// (from e^x = e^a / (1 - h / c)); e^a b^k / k! for the linear input.
fn jet_reference(f: F, lin: bool, n: usize) -> Vec<[OD; 8]> {
    let mut fact = OD::from_f64(1.0);
    (0..n)
        .map(|k| {
            if k > 0 {
                fact = fact * OD::from_f64(k as f64);
            }
            std::array::from_fn(|j| {
                let ck = OD::from_f64(CG[j].powi(-(k as i32)));
                match (f, lin, k) {
                    (F::Ln, _, 0) => OD::from_f64(SC[j]).ln(),
                    (F::Ln, _, _) => OD::recip_int(k as u64) * ck,
                    (F::Exp, false, _) => OD::from_f64(A[j]).exp() * ck,
                    (F::Exp, true, _) => OD::from_f64(A[j]).exp() * OD::from_f64(B[j].powi(k as i32)) / fact,
                }
            })
        })
        .collect()
}

/// the largest of |y_k - ref_k| / (|ref_k| (k + 1) 2^-e) over the coefficients k and lanes j: at most 1 when every
/// coefficient is within (k + 1) 2^-e of the closed form
fn jet_score(s: &[[OD; 8]], f: F, lin: bool, e: i32) -> f64 {
    let r = jet_reference(f, lin, s.len());
    let mut w = 0.0f64;
    for k in 0..s.len() {
        for j in 0..8 {
            w = w.max(rel(s[k][j], r[k][j]) / ((k + 1) as f64 * 2f64.powi(-e)));
        }
    }
    w
}

/// the jets of `jet_input(f, lin)` with N coefficients, in double-, quad- and octo-double
fn jets<const N: usize>(f: F, lin: bool) -> (Jet<Native, N>, QJet<Native, N>, OJet<Native, N>) {
    let mut xd = Jet::<Native, N> { c: [DV::zero(); N] };
    let mut xq = QJet::<Native, N> {
        c: [QV::from_dv(DV::zero()); N],
    };
    let mut xo = OJet::<Native, N> {
        c: [OV::from_dv(DV::zero()); N],
    };
    for k in 0..N {
        xd.c[k] = dv_of(&jet_input(f, lin, 2, k).map(|x| x.to_dd()));
        xq.c[k] = QV::from_lanes(&jet_input(f, lin, 4, k).map(|x| x.to_qd()));
        xo.c[k] = OV::from_lanes(&jet_input(f, lin, 8, k));
    }
    (xd, xq, xo)
}

/// the scores of f on each jet type at `jet_input(f, lin)`; `nudge` scales coefficient N / 2 by 1 + 2^8 2^-e for the
/// control (e the precision's exponent of `jet_score`)
fn jet_scores<const N: usize>(f: F, lin: bool, nudge: bool) -> [(&'static str, f64); 3] {
    let bump = |e: i32| OD::from_f64(1.0) + OD::from_f64(if nudge { 2f64.powi(-e + 8) } else { 0.0 });
    let (xd, xq, xo) = jets::<N>(f, lin);
    let mut sd: Vec<[OD; 8]> = ap(f, xd).c.iter().map(|v| od_of_dv(*v)).collect();
    sd[N / 2] = sd[N / 2].map(|v| v * bump(100));
    let mut sq: Vec<[OD; 8]> = ap(f, xq).c.iter().map(|v| v.lanes().map(OD::from_qd)).collect();
    sq[N / 2] = sq[N / 2].map(|v| v * bump(200));
    let mut so: Vec<[OD; 8]> = ap(f, xo).c.iter().map(|v| v.lanes()).collect();
    so[N / 2] = so[N / 2].map(|v| v * bump(400));
    [
        ("Jet", jet_score(&sd, f, lin, 100)),
        ("QJet", jet_score(&sq, f, lin, 200)),
        ("OJet", jet_score(&so, f, lin, 400)),
    ]
}

/// Pass, written before the first run: on `Jet<N>`, `QJet<N>` and `OJet<N>`, N = 8 and 24, every coefficient k < N is
/// within (k + 1) 2^-e of its closed form, relative, e = 100, 200 and 400: ln s and 1 / (k c^k) for ln of x = s / (1 -
/// h / c); e^a c^-k for e^x of x = a - ln(1 - h / c); and e^a b^k / k! for e^x of x = a + b h, the exponential of a
/// variable. On these inputs the recurrences do not amplify an earlier coefficient's error: exp's sum has terms of one
/// sign, and on the geometric input ln's sum cancels an earlier error at the next order. The control: coefficient N / 2
/// scaled by 1 + 2^8 2^-e fails each.
#[test]
fn jets_have_the_closed_forms() {
    common::big_stack(|| {
        for (f, lin) in [(F::Ln, false), (F::Exp, false), (F::Exp, true)] {
            for (n, (good, bad)) in [
                (8, (jet_scores::<8>(f, lin, false), jet_scores::<8>(f, lin, true))),
                (24, (jet_scores::<24>(f, lin, false), jet_scores::<24>(f, lin, true))),
            ] {
                for ((name, g), (_, b)) in good.into_iter().zip(bad) {
                    println!("{f:?} linear {lin} {name}<{n}>: score {g:.3e}, nudged {b:.3}");
                    assert!(g <= 1.0, "{f:?} linear {lin} {name}<{n}>: score {g}");
                    assert!(b > 1.0, "{f:?} linear {lin} {name}<{n}>: control did not fire");
                }
            }
        }
    });
}

/// whether f formed one order at a time over the orders `ks`, from x itself, is bitwise f of x under `eq`
fn by_order_matches<L: Lane>(f: F, x: L, ks: impl Iterator<Item = usize>, eq: impl Fn(&L, &L) -> bool) -> bool {
    let mut by = x;
    for k in ks {
        ap_at(f, &x, k, &mut by);
    }
    eq(&by, &ap(f, x))
}

/// Pass, written before the first run: `exp` and `ln` formed one order at a time by `exp_at` and `ln_at` are bitwise
/// `exp` and `ln` on `Jet<16>`, `QJet<16>` and `OJet<16>`, and on a lane without coefficients the `_at` forms are the
/// functions; `Fl::exp` and `Fl::ln` are each lane vector's; `Counted<Du>` gives `Du`'s bits and counts one
/// multiplication for `exp` and one division for `ln`. The control: an order skipped (its coefficient left as the
/// input's) differs.
#[test]
fn order_by_order_and_wrappers_match() {
    common::big_stack(|| {
        for f in [F::Exp, F::Ln] {
            let (xd, xq, xo) = jets::<16>(f, false);
            let jd = |a: &Jet<Native, 16>, b: &Jet<Native, 16>| (0..16).all(|k| same_dv(a.c[k], b.c[k]));
            let jq =
                |a: &QJet<Native, 16>, b: &QJet<Native, 16>| (0..16).all(|k| same_qd(&a.c[k].lanes(), &b.c[k].lanes()));
            let jo = |a: &OJet<Native, 16>, b: &OJet<Native, 16>| (0..16).all(|k| a.c[k].lanes() == b.c[k].lanes());
            assert!(by_order_matches(f, xd, 0..16, jd), "{f:?} Jet");
            assert!(by_order_matches(f, xq, 0..16, jq), "{f:?} QJet");
            assert!(by_order_matches(f, xo, 0..16, jo), "{f:?} OJet");
            assert!(
                !by_order_matches(f, xd, (0..16).filter(|&k| k != 5), jd),
                "{f:?}: control did not fire"
            );

            let v = dv_of::<Native>(&ln_values());
            let du = Du { v, d: DV::splat_f(1.0) };
            let mut at = Du {
                v: DV::zero(),
                d: DV::zero(),
            };
            ap_at(f, &du, 3, &mut at);
            let s = ap(f, du);
            assert!(same_dv(at.v, s.v) && same_dv(at.d, s.d), "{f:?} Du: _at");
            let du1 = Du {
                v: v.mul_f(3.0),
                d: DV::splat_f(-1.0),
            };
            let fl = ap_fl(f, Fl::<Du<Native>, 2>([du, du1]));
            let s1 = ap(f, du1);
            assert!(
                same_dv(fl.0[0].v, s.v)
                    && same_dv(fl.0[0].d, s.d)
                    && same_dv(fl.0[1].v, s1.v)
                    && same_dv(fl.0[1].d, s1.d),
                "{f:?} Fl"
            );
            take_counts();
            let cs = ap(f, Counted(du));
            let n = take_counts();
            assert!(same_dv(cs.0.v, s.v) && same_dv(cs.0.d, s.d), "{f:?} Counted: bits");
            let op = if f == F::Exp { "mul" } else { "div" };
            let i = COUNTED_OPS.iter().position(|&o| o == op).unwrap();
            assert_eq!((n[i], n.iter().sum::<u64>()), (1, 1), "{f:?} Counted: counts {n:?}");
        }
    });
}

/// the bits of `exp` and `ln` on the dual lanes and the jets, for the pins: `nudged` moves lane 3's value by one ulp
/// of its lo part
fn outputs(nudged: bool) -> Vec<Vec<u64>> {
    let bits = |x: DV<Native>| -> Vec<u64> {
        (0..8)
            .flat_map(|j| [x.lane(j).hi.to_bits(), x.lane(j).lo.to_bits()])
            .collect()
    };
    let qbits = |x: QV<Native>| -> Vec<u64> { x.lanes().iter().flat_map(|q| q.x.map(f64::to_bits)).collect() };
    let (mut dual, mut jet) = (Vec::new(), Vec::new());
    for f in [F::Exp, F::Ln] {
        let mut v = match f {
            F::Exp => exp_values(),
            F::Ln => ln_values(),
        };
        if nudged {
            v[3] = DD::new(v[3].hi, v[3].lo.next_up());
        }
        let vd = dv_of::<Native>(&v);
        let s = ap(
            f,
            Du {
                v: vd,
                d: DV::splat_f(1.0),
            },
        );
        dual.extend(bits(s.v).into_iter().chain(bits(s.d)));
        let s = ap(
            f,
            Qu {
                v: QV::from_lanes(&v.map(QD::from_dd)),
                d: QV::splat(QD::from_f64(1.0)),
            },
        );
        dual.extend(qbits(s.v).into_iter().chain(qbits(s.d)));
        let s = ap(
            f,
            Fu {
                v: vd.hi,
                d: V8::splat(1.0),
            },
        );
        dual.extend(s.v.to_array().iter().chain(&s.d.to_array()).map(|x| x.to_bits()));
        let mut x = Jet::<Native, 8> { c: [DV::zero(); 8] };
        for k in 0..8 {
            let mut g = jet_input(f, false, 2, k).map(|x| x.to_dd());
            if nudged && k == 0 {
                g[3] = DD::new(g[3].hi, g[3].hi * 2f64.powi(-60));
            }
            x.c[k] = dv_of(&g);
        }
        jet.extend(ap(f, x).c.iter().flat_map(|v| bits(*v)));
    }
    vec![dual, jet]
}

/// The pins of `exp`'s and `ln`'s bits, the same on every backend (the CI runs each): `Du`, `Qu` and `Fu` at the
/// tangent checks' values, and `Jet<8>` at the jet checks' inputs. The control (`pin_mismatches`'s): one ulp of one
/// lane's input changes each digest.
#[test]
fn bits_are_pinned() {
    let names = ["dual", "jet"];
    let want = [0x2c26_6440_8a3c_ffcb, 0x67bf_7a91_0db3_1a7c];
    let bad = common::pin_mismatches(&names, &outputs(false), &outputs(true), &want);
    println!("{bad:?}");
    assert!(bad.is_empty(), "{bad:?}");
}
