//! `Lane::sqrt` on every lane type: the value's root with the scalar root's bits, the tangents t / (2 sqrt v), and
//! the jets' coefficients, against references formed in a higher precision or in closed form.
//!
//! ```text
//! cargo test --release --test lanes_sqrt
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

fn same(a: DD, b: DD) -> bool {
    a.hi.to_bits() == b.hi.to_bits() && a.lo.to_bits() == b.lo.to_bits()
}

/// the special values of `DD::sqrt`'s first branch, each with lo = 0
const SPECIAL: [f64; 7] = [
    0.0,
    -0.0,
    -1.0,
    -f64::MIN_POSITIVE,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
];

/// Inputs of `DV::sqrt`, 8 per vector: normal values over the whole range with full low parts, values below 2^-968
/// (`DD::sqrt`'s scaled branch, subnormals among them), the special values and the bounds of the branches, in mixed
/// vectors and every eighth vector of one kind
fn dv_inputs() -> Vec<[DD; 8]> {
    let mut r = Rng(0x5eed_5a27);
    let kind = |r: &mut Rng, k: u64| -> DD {
        match k {
            0 => r.dd(1000).abs(),
            1 => {
                // below 2^-968, down to the subnormals
                let e = -969 - (r.next_u64() % 106) as i32;
                let hi = (1.0 + r.unit()) * 2f64.powi(e);
                DD::new(hi, if e > -1000 { r.sym() * hi * 2f64.powi(-53) } else { 0.0 })
            }
            2 => DD::from_f64(SPECIAL[(r.next_u64() % SPECIAL.len() as u64) as usize]),
            3 => {
                let edges = [
                    f64::from_bits((1023 - 968) << 52),
                    f64::from_bits((1023 - 968) << 52).next_down(),
                    f64::from_bits(1),
                    f64::MIN_POSITIVE,
                    f64::MAX,
                    1.0,
                    4.0,
                ];
                DD::from_f64(edges[(r.next_u64() % edges.len() as u64) as usize])
            }
            _ => {
                let x = r.dd(4).abs();
                x * x
            }
        }
    };
    (0..4000)
        .map(|i| {
            let one = (i % 8 == 0).then_some((i / 8) as u64 % 5);
            std::array::from_fn(|_| {
                let k = one.unwrap_or_else(|| r.next_u64() % 5);
                kind(&mut r, k)
            })
        })
        .collect()
}

fn dv_of<S: Simd>(x: &[DD; 8]) -> DV<S> {
    let (h, l): (Vec<f64>, Vec<f64>) = x.iter().map(|d| (d.hi, d.lo)).unzip();
    DV::load(&h, &l)
}

/// `DD::sqrt`'s formula without its branches, a wrong root for the control: no scaling below 2^-968, no special case
fn unbranched<S: Simd>(x: DV<S>) -> DV<S> {
    let sh = x.hi.sqrt();
    let rho1 = sh.neg().fma(sh, x.hi);
    let sl = x.lo.add(rho1).div(sh.add(sh));
    let s = sh.add(sl);
    DV {
        hi: s,
        lo: sl.sub(s.sub(sh)),
    }
}

/// per backend, the count of lanes whose `DV::sqrt` differs from `DD::sqrt` (bit for bit, NaNs as NaNs), and the
/// count for the unbranched formula
#[derive(Clone)]
struct DvVsDd(Vec<[DD; 8]>);

impl Kernel for DvVsDd {
    type Output = (usize, usize);
    fn run<S: Simd>(self) -> (usize, usize) {
        let mut bad = (0, 0);
        let differs = |a: DD, b: DD| !(same(a, b) || (a.hi.is_nan() && b.hi.is_nan()));
        for x in &self.0 {
            let v = dv_of::<S>(x);
            let (s, u) = (v.sqrt(), unbranched(v));
            for j in 0..8 {
                let want = x[j].sqrt();
                bad.0 += differs(s.lane(j), want) as usize;
                bad.1 += differs(u.lane(j), want) as usize;
            }
        }
        bad
    }
}

/// Pass, written before the first run: on every backend this CPU has, every lane of `DV::sqrt` is bitwise
/// `DD::sqrt` of its value (NaN where it is NaN), over 32000 lanes that mix normal values with full low parts,
/// values below 2^-968 and the special values. The control: the same formula without `DD::sqrt`'s scaling and
/// special cases differs on some lanes, so the inputs reach both branches.
#[test]
fn dv_sqrt_is_dd_sqrt_on_every_lane() {
    let xs = dv_inputs();
    for (name, (bad, control)) in simd::for_each_available(DvVsDd(xs)) {
        println!("{name}: {bad} lanes differ, the unbranched formula {control}");
        assert_eq!(bad, 0, "{name}");
        assert!(control > 0, "{name}: control did not fire");
    }
}

/// the values of the tangent checks, one per lane: exact squares, values with low parts, the extremes of the range
/// and one below 2^-968
fn values() -> [DD; 8] {
    [
        DD::from_f64(4.0),
        DD::from_f64(2.0),
        DD::from_f64(0.5),
        DD::new(3.7, 1.3e-17),
        DD::new(1.3e-300, -4.1e-317),
        DD::new(1.7e300, 3.3e283),
        DD::from_f64(2f64.powi(-1000)),
        DD::new(1.0 + 2f64.powi(-40), 2f64.powi(-80)),
    ]
}

/// |a - b| / |b| in octo-double, rounded to f64; infinite where it is NaN, so that a NaN error survives `f64::max`
fn rel(a: OD, b: OD) -> f64 {
    let e = ((a - b) / b).to_f64().abs();
    if e.is_nan() {
        f64::INFINITY
    } else {
        e
    }
}

/// 1 / (2 sqrt v) in octo-double, the reference tangent of an input of tangent 1
fn dsqrt(v: OD) -> OD {
    OD::from_f64(1.0) / v.sqrt().mul_pwr2(2.0)
}

/// the largest relative error of a lane's tangents (as octo-doubles, one per lane) against `dsqrt` of the values
fn worst(t: &[OD; 8], v: &[OD; 8]) -> f64 {
    (0..8).map(|j| rel(t[j], dsqrt(v[j]))).fold(0.0, f64::max)
}

fn od_of_dv(x: DV<Native>) -> [OD; 8] {
    std::array::from_fn(|j| OD::from_dd(x.lane(j)))
}

fn od_of_v8(x: V8<Native>) -> [OD; 8] {
    let a = x.to_array();
    std::array::from_fn(|j| OD::from_f64(a[j]))
}

/// The tangent errors of every dual lane at `values()` with tangent 1 (each tangent of the lanes with several), and
/// whether each lane's value is bitwise its value lane's root (f64's root for f64 values). `wrong` doubles the
/// tangents before the comparison, the control's wrong result.
fn dual_errors(wrong: bool) -> Vec<(&'static str, f64, bool)> {
    let w = if wrong { 2.0 } else { 1.0 };
    let v = values();
    let vd = dv_of::<Native>(&v);
    let vq = QV::<Native>::from_lanes(&v.map(QD::from_dd));
    let vo = OV::<Native>::from_lanes(&v.map(OD::from_dd));
    let vf = vd.hi;
    let one = DV::<Native>::splat_f(1.0);
    let (od, oq, of) = (v.map(OD::from_dd), v.map(|x| OD::from_qd(QD::from_dd(x))), od_of_v8(vf));
    let mut out = Vec::new();

    let s = Du { v: vd, d: one }.sqrt();
    out.push(("Du", worst(&od_of_dv(s.d.mul_f(w)), &od), same_dv(s.v, vd.sqrt())));
    let s = Dun::<Native, 3> { v: vd, d: [one; 3] }.sqrt();
    let e = (0..3)
        .map(|k| worst(&od_of_dv(s.d[k].mul_f(w)), &od))
        .fold(0.0, f64::max);
    out.push(("Dun<3>", e, same_dv(s.v, vd.sqrt())));
    let s = Dc {
        v: vd,
        r: one,
        i: one.mul_f(-2.0),
    }
    .sqrt();
    let i2: [OD; 8] = od_of_dv(s.i.mul_f(-w / 2.0));
    out.push((
        "Dc",
        worst(&od_of_dv(s.r.mul_f(w)), &od).max(worst(&i2, &od)),
        same_dv(s.v, vd.sqrt()),
    ));
    let s = Qu {
        v: vq,
        d: QV::splat(QD::from_f64(1.0)),
    }
    .sqrt();
    let t = s.d.mul_pwr2(w).lanes().map(OD::from_qd);
    out.push(("Qu", worst(&t, &oq), same_qd(&s.v.lanes(), &vq.sqrt().lanes())));
    let s = Qun::<Native, 3> {
        v: vq,
        d: [QV::splat(QD::from_f64(1.0)); 3],
    }
    .sqrt();
    let e = (0..3)
        .map(|k| worst(&s.d[k].mul_pwr2(w).lanes().map(OD::from_qd), &oq))
        .fold(0.0, f64::max);
    out.push(("Qun<3>", e, same_qd(&s.v.lanes(), &vq.sqrt().lanes())));
    let s = Ou {
        v: vo,
        d: OV::splat(OD::from_f64(1.0)),
    }
    .sqrt();
    out.push((
        "Ou",
        worst(&s.d.mul_pwr2(w).lanes(), &od),
        same_lanes(&s.v.lanes(), &vo.sqrt().lanes()),
    ));
    let s = Oun::<Native, 3> {
        v: vo,
        d: [1.0, 1.0, 1.0].map(|x| OV::splat(OD::from_f64(x))),
    }
    .sqrt();
    let e = (0..3)
        .map(|k| worst(&s.d[k].mul_pwr2(w).lanes(), &od))
        .fold(0.0, f64::max);
    out.push(("Oun<3>", e, same_lanes(&s.v.lanes(), &vo.sqrt().lanes())));
    let s = Dtn::<Native, 2> {
        v: vd,
        d: [V8::splat(1.0); 2],
    }
    .sqrt();
    let e = (0..2)
        .map(|k| worst(&od_of_v8(s.d[k].mul(V8::splat(w))), &od))
        .fold(0.0, f64::max);
    out.push(("Dtn<2>", e, same_dv(s.v, vd.sqrt())));
    let s = Fu {
        v: vf,
        d: V8::splat(1.0),
    }
    .sqrt();
    out.push((
        "Fu",
        worst(&od_of_v8(s.d.mul(V8::splat(w))), &of),
        same_v8(s.v, vf.sqrt()),
    ));
    let s = Fun::<Native, 2> {
        v: vf,
        d: [V8::splat(1.0); 2],
    }
    .sqrt();
    let e = (0..2)
        .map(|k| worst(&od_of_v8(s.d[k].mul(V8::splat(w))), &of))
        .fold(0.0, f64::max);
    out.push(("Fun<2>", e, same_v8(s.v, vf.sqrt())));
    out.push(("F8", 0.0, same_v8(F8(vf).sqrt().0, vf.sqrt())));
    out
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

fn same_lanes<T: PartialEq>(a: &[T; 8], b: &[T; 8]) -> bool {
    a == b
}

/// every part of every quad-double lane, bit for bit (`==` takes +0.0 and -0.0 as equal)
fn same_qd(a: &[QD; 8], b: &[QD; 8]) -> bool {
    a.iter()
        .zip(b)
        .all(|(x, y)| (0..4).all(|i| x.x[i].to_bits() == y.x[i].to_bits()))
}

/// Control of `same_qd`: a trailing part that is -0.0 where the other is +0.0 differs, though the lanes are `==`
#[test]
fn same_qd_sees_the_sign_of_a_zero() {
    let a = [QD::from_f64(1.0); 8];
    let mut b = a;
    assert!(same_qd(&a, &b));
    b[3].x[3] = -0.0;
    assert!(a == b && !same_qd(&a, &b));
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

/// Pass, written before the first run: at the values of `values()` with tangent 1, every dual lane's tangent is
/// within its precision's tolerance (`dual_tol`: 2^-100 relative for double-double tangents, 2^-200 quad-double,
/// 2^-400 octo-double, 2^-50 f64) of 1 / (2 sqrt v) in octo-double, every tangent of `Dc`, `Dun`, `Qun`, `Oun`, `Dtn`
/// and `Fun` included, and every lane's value is bitwise its value lane's root. The controls: the tangents doubled
/// fail every tolerance, and one NaN tangent fails the check.
#[test]
fn dual_tangents_are_half_the_reciprocal_root() {
    let mut nan = od_of_dv(DV::splat_f(1.0));
    nan[5] = OD::from_f64(f64::NAN);
    assert!(
        worst(&nan, &values().map(OD::from_dd)) > 1.0,
        "control: a NaN tangent passed"
    );
    for ((name, e, value_ok), (_, ew, _)) in dual_errors(false).into_iter().zip(dual_errors(true)) {
        println!("{name}: tangent error {e:.3e}, doubled {ew:.3e}, value bitwise {value_ok}");
        assert!(value_ok, "{name}: value");
        assert!(e <= dual_tol(name), "{name}: tangent error {e:e}");
        if name != "F8" {
            assert!(ew > dual_tol(name), "{name}: control did not fire");
        }
    }
}

/// the jets' lanes take c = f 4^m: the exponents m
const M: [i32; 8] = [0, 1, -1, 2, -2, 3, -3, 5];
/// and the factors f, 1 or 2. With f = 1 the root's coefficients binom(1/2, k) 2^m 4^(-m k) are dyadic, so the
/// recurrence is exact; with f = 2 they carry sqrt(2) and every one rounds.
const F: [i32; 8] = [1, 2, 2, 1, 2, 1, 2, 2];

/// the coefficients of sqrt(c + h) on lane j, k < n, in octo-double: binom(1/2, k) sqrt(f) 2^m f^-k 4^(-m k), the
/// binomial by b_k = b_(k-1) (3 - 2k) / (2k)
fn jet_reference(n: usize) -> Vec<[OD; 8]> {
    let mut b = vec![OD::from_f64(1.0)];
    for k in 1..n {
        b.push(b[k - 1].mul_f((3 - 2 * k as i64) as f64) / OD::from_f64((2 * k) as f64));
    }
    let root_f = |j: usize| OD::from_f64(F[j] as f64).sqrt();
    (0..n)
        .map(|k| {
            std::array::from_fn(|j| {
                let e = M[j] - 2 * M[j] * k as i32 - (F[j] - 1) * k as i32;
                (b[k] * root_f(j)).mul_pwr2(2f64.powi(e))
            })
        })
        .collect()
}

/// the input c + h of every jet, c = f 4^m by lane (`F`, `M`)
fn c_lanes() -> [DD; 8] {
    std::array::from_fn(|j| DD::from_f64(F[j] as f64 * 4f64.powi(M[j])))
}

/// the largest of |s_k - ref_k| / (|ref_k| (k + 1) 2^-e) over the coefficients k and lanes j: at most 1 when every
/// coefficient is within (k + 1) 2^-e of the closed form
fn jet_score(s: &[[OD; 8]], e: i32) -> f64 {
    let r = jet_reference(s.len());
    let mut w = 0.0f64;
    for k in 0..s.len() {
        for j in 0..8 {
            w = w.max(rel(s[k][j], r[k][j]) / ((k + 1) as f64 * 2f64.powi(-e)));
        }
    }
    w
}

/// the root of c + h on each jet type, its coefficients in octo-double; `nudge` scales coefficient N / 2 by 1 + 2^-e
/// for the control (e the precision's exponent of `jet_score`)
fn jet_roots<const N: usize>(nudge: bool) -> [(&'static str, f64); 3] {
    let c = c_lanes();
    let bump = |e: i32| OD::from_f64(1.0) + OD::from_f64(if nudge { 2f64.powi(-e + 8) } else { 0.0 });
    let mut x = Jet::<Native, N> { c: [DV::zero(); N] };
    x.c[0] = dv_of(&c);
    x.c[1] = DV::splat_f(1.0);
    let s = x.sqrt();
    let mut sd: Vec<[OD; 8]> = s.c.iter().map(|v| od_of_dv(*v)).collect();
    sd[N / 2] = sd[N / 2].map(|v| v * bump(100));
    let mut xq = QJet::<Native, N> {
        c: [QV::from_dv(DV::zero()); N],
    };
    xq.c[0] = QV::from_lanes(&c.map(QD::from_dd));
    xq.c[1] = QV::splat(QD::from_f64(1.0));
    let s = xq.sqrt();
    let mut sq: Vec<[OD; 8]> = s.c.iter().map(|v| v.lanes().map(OD::from_qd)).collect();
    sq[N / 2] = sq[N / 2].map(|v| v * bump(200));
    let mut xo = OJet::<Native, N> {
        c: [OV::from_dv(DV::zero()); N],
    };
    xo.c[0] = OV::from_lanes(&c.map(OD::from_dd));
    xo.c[1] = OV::splat(OD::from_f64(1.0));
    let s = xo.sqrt();
    let mut so: Vec<[OD; 8]> = s.c.iter().map(|v| v.lanes()).collect();
    so[N / 2] = so[N / 2].map(|v| v * bump(400));
    [
        ("Jet", jet_score(&sd, 100)),
        ("QJet", jet_score(&sq, 200)),
        ("OJet", jet_score(&so, 400)),
    ]
}

/// Pass: the root of c + h with c = f 4^m on the lanes (f = 1 or 2, m from -3 to 5) has every coefficient k < N
/// within (k + 1) 2^-100 of the closed form binom(1/2, k) sqrt(f) 2^m f^-k 4^(-m k), relative, on `Jet<N>`,
/// (k + 1) 2^-200 on `QJet<N>` and (k + 1) 2^-400 on `OJet<N>`, for N = 8 and 24. The control: coefficient N / 2
/// scaled by 1 + 2^8 2^-e (e = 100, 200, 400) fails each.
#[test]
fn jet_roots_have_the_binomial_coefficients() {
    common::big_stack(|| {
        for (n, (good, bad)) in [
            (8, (jet_roots::<8>(false), jet_roots::<8>(true))),
            (24, (jet_roots::<24>(false), jet_roots::<24>(true))),
        ] {
            for ((name, g), (_, b)) in good.into_iter().zip(bad) {
                println!("{name}<{n}>: score {g:.3e}, nudged {b:.3}");
                assert!(g <= 1.0, "{name}<{n}>: score {g}");
                assert!(b > 1.0, "{name}<{n}>: control did not fire");
            }
        }
    });
}

/// whether every coefficient of two jets is bitwise the same
fn same_jet<const N: usize>(a: &Jet<Native, N>, b: &Jet<Native, N>) -> bool {
    (0..N).all(|k| same_dv(a.c[k], b.c[k]))
}

/// Pass, written before the first run: the root formed one order at a time by `sqrt_at` is bitwise `sqrt` on
/// `Jet<16>`, `QJet<16>` and `OJet<16>`, and on a lane without coefficients `sqrt_at` is `sqrt`; `Fl::sqrt` is each
/// lane vector's `sqrt`; `Counted<Du>` gives `Du`'s bits and counts one division. The control: an order skipped (its
/// coefficient left as the input's) differs from `sqrt`.
#[test]
fn order_by_order_roots_and_wrappers_match() {
    common::big_stack(|| {
        let c = c_lanes();
        let mut x = Jet::<Native, 16> { c: [DV::zero(); 16] };
        x.c[0] = dv_of(&c);
        x.c[1] = DV::splat_f(1.0);
        x.c[3] = DV::splat_f(-0.25);
        let s = x.sqrt();
        let mut by = x;
        for k in 0..16 {
            Lane::sqrt_at(&x, k, &mut by);
        }
        assert!(same_jet(&by, &s), "Jet: sqrt_at");
        let mut skipped = x;
        for k in (0..16).filter(|&k| k != 5) {
            Lane::sqrt_at(&x, k, &mut skipped);
        }
        assert!(!same_jet(&skipped, &s), "control did not fire");

        let mut xq = QJet::<Native, 16> {
            c: [QV::from_dv(DV::zero()); 16],
        };
        xq.c[0] = QV::from_lanes(&c.map(QD::from_dd));
        xq.c[1] = QV::splat(QD::from_f64(1.0));
        let (s, mut by) = (xq.sqrt(), xq);
        for k in 0..16 {
            Lane::sqrt_at(&xq, k, &mut by);
        }
        assert!((0..16).all(|k| by.c[k].lanes() == s.c[k].lanes()), "QJet: sqrt_at");
        let mut xo = OJet::<Native, 16> {
            c: [OV::from_dv(DV::zero()); 16],
        };
        xo.c[0] = OV::from_lanes(&c.map(OD::from_dd));
        xo.c[1] = OV::splat(OD::from_f64(1.0));
        let (s, mut by) = (xo.sqrt(), xo);
        for k in 0..16 {
            Lane::sqrt_at(&xo, k, &mut by);
        }
        assert!((0..16).all(|k| by.c[k].lanes() == s.c[k].lanes()), "OJet: sqrt_at");

        let v = dv_of::<Native>(&values());
        let du = Du { v, d: DV::splat_f(1.0) };
        let mut at = Du {
            v: DV::zero(),
            d: DV::zero(),
        };
        Lane::sqrt_at(&du, 3, &mut at);
        let s = du.sqrt();
        assert!(same_dv(at.v, s.v) && same_dv(at.d, s.d), "Du: sqrt_at");
        let f = Fl::<Du<Native>, 2>([
            du,
            Du {
                v: v.mul_f(3.0),
                d: DV::splat_f(-1.0),
            },
        ])
        .sqrt();
        let s1 = Du {
            v: v.mul_f(3.0),
            d: DV::splat_f(-1.0),
        }
        .sqrt();
        assert!(
            same_dv(f.0[0].d, s.d) && same_dv(f.0[1].v, s1.v) && same_dv(f.0[1].d, s1.d),
            "Fl::sqrt"
        );
        take_counts();
        let cs = Counted(du).sqrt();
        let n = take_counts();
        assert!(same_dv(cs.0.v, s.v) && same_dv(cs.0.d, s.d), "Counted: bits");
        let div = COUNTED_OPS.iter().position(|&o| o == "div").unwrap();
        assert_eq!((n[div], n.iter().sum::<u64>()), (1, 1), "Counted: counts {n:?}");
    });
}

/// the bits of the dual lanes' and jets' roots at `values()` and `c_lanes()`, for the pins: `nudged` moves lane 3's
/// value by one ulp of its lo part
fn sqrt_outputs(nudged: bool) -> Vec<Vec<u64>> {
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
    .sqrt();
    let mut dual: Vec<u64> = [bits(s.v), bits(s.d)].concat();
    let s = Qu {
        v: QV::from_lanes(&v.map(QD::from_dd)),
        d: QV::splat(QD::from_f64(1.0)),
    }
    .sqrt();
    dual.extend(qbits(s.v).into_iter().chain(qbits(s.d)));
    let s = Fu {
        v: vd.hi,
        d: V8::splat(1.0),
    }
    .sqrt();
    dual.extend(s.v.to_array().iter().chain(&s.d.to_array()).map(|x| x.to_bits()));
    let mut c = c_lanes();
    if nudged {
        c[3] = DD::new(c[3].hi, c[3].hi * 2f64.powi(-60));
    }
    let mut x = Jet::<Native, 8> { c: [DV::zero(); 8] };
    x.c[0] = dv_of(&c);
    x.c[1] = DV::splat_f(1.0);
    let jet: Vec<u64> = x.sqrt().c.iter().flat_map(|v| bits(*v)).collect();
    vec![dual, jet]
}

/// The pins of the roots' bits, the same on every backend (the CI runs each): `Du`, `Qu` and `Fu` at `values()`,
/// and `Jet<8>` at `c_lanes()`. The control (`assert_pinned`'s): one ulp of one lane's input changes each digest.
#[test]
fn sqrt_bits_are_pinned() {
    let names = ["dual", "jet"];
    let want = [0x3a16_5d99_0174_25c4, 0x9ce1_2db7_cbc5_268b];
    let words = sqrt_outputs(false);
    let bad = common::pin_mismatches(&names, &words, &sqrt_outputs(true), &want);
    println!("{bad:?}");
    assert!(bad.is_empty(), "{bad:?}");
}
