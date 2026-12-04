//! The number trait `real::Real` over f64, DD, QD and OD, checked against the inherent methods it delegates to, the
//! lanes' accumulators, exact arithmetic (`exact`, which shares no code with the algorithms) and planted values.
//!
//! Pass, fixed before the first run:
//! * the constants: every `ROUNDOFF`, `UNIT` and `EPSILON` equals its pinned bit pattern (the values multishoot's and
//!   multisolver's traits and negative-mass's `Num` carry, `QD::EPS`, `OD::EPS`); `UNIT` is 2^(-52 PARTS) exactly,
//!   `EPSILON` is `f64::EPSILON`, `DD::EPS`, `QD::EPS`, `OD::EPS`, `ROUNDOFF` of f64 and DD is 2^-53 and 2^-106;
//!   `PARTS` is that of `Precision`; `ZERO` and `ONE` read 0 and 1 in every part but the first;
//! * delegation: on 400 random values per type, every method (`from_f64`, `from_dd`, `to_dd`, `to_f64`, `mul_f`,
//!   `recip`, `sqrt`, `exp`, `ln`, `recip_int`, `from_ratio`, the four operators) gives the inherent method's parts bit
//!   for bit (f64's `exp` and `ln` are `DD::exp` and `DD::ln` rounded once); f64's `from_ratio` is the IEEE quotient for
//!   p and q below 2^53;
//! * f64's `exp` and `ln`: the correctly rounded value, certified from octo-double (its value 2^-400 relative away from
//!   any rounding boundary), on 8506 and 8005 inputs over the whole range, subnormal results of exp included, and the
//!   bits of `V8::exp` and `V8::ln` on each lane;
//! * the Cauchy sum: `cauchy` equals the lane accumulator's lane 0 (`Lane::acc` and `fin` of `DV`, `QV`, `OV`) bit for
//!   bit on 300 random sums of 1 to 40 terms, on the default and the `portable` backends; f64's equals the plain sum
//!   `a[0] b[k] + a[1] b[k-1] + ...` bit for bit, negative zeros included; its error against the exact sum is at most
//!   the accumulators' stated bound (|Z| + W) u^n (n = 2, 4, 8, u = 2^-53) on 300 random sums with W = sum |a_j b_(k-j)|;
//! * decimals: `parse` of the 200 digits of pi, printed with `to_sci(15, 30, 60, 120)` digits, equals pi rounded to
//!   those digits; `parse` reads "0.125", "-2.5e3" and " 7 " exactly and rejects "x" and ""; DD's `parse` equals the
//!   double-double rounded from the exact decimal (hi = RN(v), lo = RN(v - hi)) on 300 random 40-digit decimals;
//!   `to_sci` of 1.5e-5 with 5 digits is "1.5000e-05", of a negative zero "-0.0000e+00".
//!
//! Controls, each of which must fail the check it names (those marked *mutate* need the feature `mutate`):
//! * each pinned constant one ulp off fails the constants check;
//! * *mutate* `from_f64` one unit up fails the delegation check;
//! * f64's exp and ln one ulp up fail the rounding check on every input but a zero;
//! * a start of +0 instead of -0 for f64's sum fails the check on negative zeros;
//! * *mutate* the plain sum of products in place of the accumulator fails the lane equality of every multi-double,
//!   and `DdAcc` without the products' error terms fails it for DD;
//! * the sum's result moved by twice the bound fails the bound check;
//! * pi with one digit changed fails the print check, the decimals shifted by 10^9 units of their 40th digit fail DD's
//!   parse check.
mod common;
use common::Rng;
use multidouble::dd::{DdAcc, DD};
use multidouble::dual::Lane;
use multidouble::exact::{round_to_f64, BigU, Dy};
use multidouble::native::{DV, OV, QV};
use multidouble::od::OD;
use multidouble::precision::{Double, Octo, Precision, Quad};
use multidouble::qd::QD;
use multidouble::real::Real;
use multidouble::simd::Native;

/// the parts of a value, as bits
trait Bits: Real {
    fn bits(self) -> Vec<u64>;
    /// the exact value
    fn exact(self) -> Dy;
}
impl Bits for f64 {
    fn bits(self) -> Vec<u64> {
        vec![self.to_bits()]
    }
    fn exact(self) -> Dy {
        Dy::from_f64(self)
    }
}
impl Bits for DD {
    fn bits(self) -> Vec<u64> {
        vec![self.hi.to_bits(), self.lo.to_bits()]
    }
    fn exact(self) -> Dy {
        Dy::sum(&[self.hi, self.lo])
    }
}
impl Bits for QD {
    fn bits(self) -> Vec<u64> {
        self.x.iter().map(|v| v.to_bits()).collect()
    }
    fn exact(self) -> Dy {
        QD::exact(self)
    }
}
impl Bits for OD {
    fn bits(self) -> Vec<u64> {
        self.x.iter().map(|v| v.to_bits()).collect()
    }
    fn exact(self) -> Dy {
        OD::exact(self)
    }
}

/// a random value of the type with every part populated: a leading part in (-1, 1) times a power of two within 2^+-e,
/// each next part 2^-53 smaller
fn random<T: Real>(rng: &mut Rng, e: i32) -> T {
    let scale = 2f64.powi((rng.next_u64() % (2 * e as u64 + 1)) as i32 - e);
    let mut x = T::from_f64(rng.sym() * scale);
    let mut s = scale;
    for _ in 1..T::PARTS {
        s *= 2f64.powi(-53);
        x = x + T::from_f64(rng.sym() * s);
    }
    x
}

// ---- constants ----

/// every constant of the four types: (name, value bits)
fn constants() -> Vec<(String, u64)> {
    fn of<T: Real>() -> Vec<(String, u64)> {
        vec![
            (format!("{}::ROUNDOFF", T::NAME), T::ROUNDOFF.to_bits()),
            (format!("{}::UNIT", T::NAME), T::UNIT.to_bits()),
            (format!("{}::EPSILON", T::NAME), T::EPSILON.to_bits()),
        ]
    }
    let mut v = of::<f64>();
    v.extend(of::<DD>());
    v.extend(of::<QD>());
    v.extend(of::<OD>());
    v
}

/// the values the crates carry, as the decimal literals of their sources and the powers of two they are
fn pinned() -> Vec<(String, u64)> {
    let pow2 = |e: i32| 2f64.powi(e).to_bits();
    let lit = |x: f64| x.to_bits();
    let rows: Vec<(&str, u64)> = vec![
        ("f64::ROUNDOFF", lit(1.1102230246251565e-16)),
        ("f64::UNIT", lit(2.220446049250313e-16)),
        ("f64::EPSILON", lit(f64::EPSILON)),
        ("dd::ROUNDOFF", lit(1.232595164407831e-32)),
        ("dd::UNIT", lit(4.930380657631324e-32)),
        ("dd::EPSILON", pow2(-104)),
        ("qd::ROUNDOFF", lit(1.504632769052528e-64)),
        ("qd::UNIT", lit(2.4308653429145085e-63)),
        ("qd::EPSILON", pow2(-209)),
        ("od::ROUNDOFF", lit(2.3e-128)),
        ("od::UNIT", lit(5.909106315382871e-126)),
        ("od::EPSILON", pow2(-418)),
    ];
    rows.into_iter().map(|(n, b)| (n.to_string(), b)).collect()
}

/// the names whose value differs from the pin
fn constant_mismatches(got: &[(String, u64)], want: &[(String, u64)]) -> Vec<String> {
    assert_eq!(got.len(), want.len());
    got.iter()
        .zip(want)
        .filter(|(g, w)| g.0 != w.0 || g.1 != w.1)
        .map(|(g, _)| g.0.clone())
        .collect()
}

#[test]
fn constants_keep_their_values() {
    assert_eq!(constant_mismatches(&constants(), &pinned()), Vec::<String>::new());
    // the relations the values stand in
    fn rel<T: Bits>(parts: usize) {
        assert_eq!(T::PARTS, parts, "{}", T::NAME);
        assert_eq!(T::UNIT, 2f64.powi(-52 * parts as i32), "{} UNIT", T::NAME);
        let (z, o) = (T::ZERO.bits_f64(), T::ONE.bits_f64());
        assert!(z.iter().all(|&v| v == 0.0) && z.len() == parts, "{} ZERO", T::NAME);
        assert!(o[0] == 1.0 && o[1..].iter().all(|&v| v == 0.0), "{} ONE", T::NAME);
    }
    rel::<f64>(1);
    rel::<DD>(2);
    rel::<QD>(4);
    rel::<OD>(8);
    assert_eq!(<f64 as Real>::EPSILON, f64::EPSILON);
    assert_eq!(<DD as Real>::EPSILON, DD::EPS);
    assert_eq!(<QD as Real>::EPSILON, QD::EPS);
    assert_eq!(<OD as Real>::EPSILON, OD::EPS);
    assert_eq!(<f64 as Real>::ROUNDOFF, 2f64.powi(-53));
    assert_eq!(<DD as Real>::ROUNDOFF, 2f64.powi(-106));
    assert_eq!(<Double as Precision<Native>>::PARTS, <DD as Real>::PARTS);
    assert_eq!(<Quad as Precision<Native>>::PARTS, <QD as Real>::PARTS);
    assert_eq!(<Octo as Precision<Native>>::PARTS, <OD as Real>::PARTS);
    assert_eq!(
        [
            <f64 as Real>::NAME,
            <DD as Real>::NAME,
            <QD as Real>::NAME,
            <OD as Real>::NAME
        ],
        ["f64", "dd", "qd", "od"]
    );
}

/// the parts of a value as f64, through its bits helper
trait PartsF64: Bits {
    fn bits_f64(self) -> Vec<f64> {
        self.bits().into_iter().map(f64::from_bits).collect()
    }
}
impl<T: Bits> PartsF64 for T {}

/// Control: each pinned value one ulp off is a mismatch, and only that one
#[test]
fn constants_control_sees_each_pin() {
    let want = pinned();
    for i in 0..want.len() {
        let mut off = want.clone();
        off[i].1 += 1;
        assert_eq!(
            constant_mismatches(&constants(), &off),
            vec![want[i].0.clone()],
            "pin {i}"
        );
    }
}

// ---- delegation ----

/// the arguments of one round of the delegation check: two values, an f64, an integer k and a ratio p / q
#[derive(Clone, Copy)]
struct Case<T> {
    x: T,
    y: T,
    f: f64,
    k: u64,
    p: i64,
    q: u64,
}

/// the first method whose result differs bit for bit from the inherent one, over 400 random values; None when none
fn delegation_mismatch<T: Bits>(
    seed: u64,
    inherent: &dyn Fn(&str, &Case<T>) -> Vec<u64>,
    traitm: &dyn Fn(&str, &Case<T>) -> Vec<u64>,
) -> Option<String> {
    let mut rng = Rng(seed);
    for _ in 0..400 {
        let x: T = random(&mut rng, 20);
        let y: T = random(&mut rng, 20);
        let f = rng.sym() * 2f64.powi((rng.next_u64() % 40) as i32 - 20);
        let k = 1 + rng.next_u64() % (1 << 59);
        let p = rng.next_u64() as i64;
        let q = 1 + rng.next_u64() % (1 << 59);
        let case = Case { x, y, f, k, p, q };
        for m in [
            "from_f64",
            "from_dd",
            "to_dd",
            "to_f64",
            "mul_f",
            "recip",
            "sqrt",
            "exp",
            "ln",
            "recip_int",
            "from_ratio",
            "add",
            "sub",
            "mul",
            "div",
            "neg",
        ] {
            let (a, b) = (inherent(m, &case), traitm(m, &case));
            if a != b {
                return Some(format!("{} {m}: {a:x?} against {b:x?}", T::NAME));
            }
        }
    }
    None
}

macro_rules! delegation {
    ($name:ident, $t:ty, $seed:expr, $from_dd:expr, $to_dd:expr) => {
        fn $name() -> Option<String> {
            let inherent = |m: &str, c: &Case<$t>| -> Vec<u64> {
                let Case { x, y, f, k, p, q } = *c;
                let d = DD::new(f, f * 2f64.powi(-60));
                match m {
                    "from_f64" => <$t>::from_f64(f).bits(),
                    "from_dd" => ($from_dd)(d).bits(),
                    "to_dd" => ($to_dd)(x).bits(),
                    "to_f64" => vec![<$t>::to_f64(x).to_bits()],
                    "mul_f" => <$t>::mul_f(x, f).bits(),
                    "recip" => <$t>::recip(x).bits(),
                    "sqrt" => <$t>::sqrt(x.abs_part()).bits(),
                    "exp" => <$t>::exp(x.small()).bits(),
                    "ln" => <$t>::ln(x.abs_part()).bits(),
                    "recip_int" => <$t>::recip_int(k).bits(),
                    "from_ratio" => <$t>::from_ratio(p, q).bits(),
                    "add" => (x + y).bits(),
                    "sub" => (x - y).bits(),
                    "mul" => (x * y).bits(),
                    "div" => (x / y).bits(),
                    "neg" => (-x).bits(),
                    _ => unreachable!(),
                }
            };
            let traitm = |m: &str, c: &Case<$t>| -> Vec<u64> {
                let Case { x, y, f, k, p, q } = *c;
                let d = DD::new(f, f * 2f64.powi(-60));
                match m {
                    "from_f64" => <$t as Real>::from_f64(f).bits(),
                    "from_dd" => <$t as Real>::from_dd(d).bits(),
                    "to_dd" => Real::to_dd(x).bits(),
                    "to_f64" => vec![Real::to_f64(x).to_bits()],
                    "mul_f" => Real::mul_f(x, f).bits(),
                    "recip" => Real::recip(x).bits(),
                    "sqrt" => Real::sqrt(x.abs_part()).bits(),
                    "exp" => Real::exp(x.small()).bits(),
                    "ln" => Real::ln(x.abs_part()).bits(),
                    "recip_int" => <$t as Real>::recip_int(k).bits(),
                    "from_ratio" => <$t as Real>::from_ratio(p, q).bits(),
                    "add" => (x + y).bits(),
                    "sub" => (x - y).bits(),
                    "mul" => (x * y).bits(),
                    "div" => (x / y).bits(),
                    "neg" => (-x).bits(),
                    _ => unreachable!(),
                }
            };
            delegation_mismatch::<$t>($seed, &inherent, &traitm)
        }
    };
}

/// |x| and a value in (-8, 8), in the type
trait Shape: Bits {
    fn abs_part(self) -> Self {
        if self.to_f64() < 0.0 {
            -self
        } else {
            self
        }
    }
    fn small(self) -> Self {
        // exp of the value scaled into (-8, 8): exact scaling by a power of two
        let e = self.to_f64().abs().max(f64::MIN_POSITIVE).log2().ceil() as i32;
        self.mul_f(2f64.powi(3 - e.clamp(-1000, 1000)))
    }
}
impl<T: Bits> Shape for T {}
/// f64 has no inherent methods of these names: std's operations, `ratio_parts`' first part, and `DD::exp` and `DD::ln`
/// rounded once
fn delegation_f64() -> Option<String> {
    let inherent = |m: &str, c: &Case<f64>| -> Vec<u64> {
        let Case { x, y, f, k, p, q } = *c;
        let d = DD::new(f, f * 2f64.powi(-60));
        match m {
            "from_f64" => f.bits(),
            "from_dd" => d.to_f64().bits(),
            "to_dd" => DD::from_f64(x).bits(),
            "to_f64" => x.bits(),
            "mul_f" => (x * f).bits(),
            "recip" => (1.0 / x).bits(),
            "sqrt" => x.abs_part().sqrt().bits(),
            // DD's rounded once, not the platform's libm (`f64_exp_and_ln_are_correctly_rounded`)
            "exp" => DD::from_f64(x.small()).exp().hi.bits(),
            "ln" => DD::from_f64(x.abs_part()).ln().hi.bits(),
            "recip_int" => multidouble::recip::recip_parts(k)[0].bits(),
            "from_ratio" => multidouble::recip::ratio_parts(p, q)[0].bits(),
            "add" => (x + y).bits(),
            "sub" => (x - y).bits(),
            "mul" => (x * y).bits(),
            "div" => (x / y).bits(),
            "neg" => (-x).bits(),
            _ => unreachable!(),
        }
    };
    let traitm = |m: &str, c: &Case<f64>| -> Vec<u64> {
        let Case { x, y, f, k, p, q } = *c;
        let d = DD::new(f, f * 2f64.powi(-60));
        match m {
            "from_f64" => <f64 as Real>::from_f64(f).bits(),
            "from_dd" => <f64 as Real>::from_dd(d).bits(),
            "to_dd" => Real::to_dd(x).bits(),
            "to_f64" => Real::to_f64(x).bits(),
            "mul_f" => Real::mul_f(x, f).bits(),
            "recip" => Real::recip(x).bits(),
            "sqrt" => Real::sqrt(x.abs_part()).bits(),
            "exp" => Real::exp(x.small()).bits(),
            "ln" => Real::ln(x.abs_part()).bits(),
            "recip_int" => <f64 as Real>::recip_int(k).bits(),
            "from_ratio" => <f64 as Real>::from_ratio(p, q).bits(),
            "add" => (x + y).bits(),
            "sub" => (x - y).bits(),
            "mul" => (x * y).bits(),
            "div" => (x / y).bits(),
            "neg" => (-x).bits(),
            _ => unreachable!(),
        }
    };
    delegation_mismatch::<f64>(11, &inherent, &traitm)
}
delegation!(delegation_dd, DD, 12, |d: DD| d, |x: DD| x);
delegation!(delegation_qd, QD, 13, QD::from_dd, QD::to_dd);
delegation!(delegation_od, OD, 14, OD::from_dd, OD::to_dd);

#[test]
fn every_method_is_the_inherent_one() {
    for r in [delegation_f64(), delegation_dd(), delegation_qd(), delegation_od()] {
        assert_eq!(r, None);
    }
}

/// f64's `from_ratio` is the IEEE quotient where p and q are exact in f64, and `recip_int` that of 1 / k
#[test]
fn f64_ratio_is_the_ieee_quotient() {
    let mut rng = Rng(15);
    for _ in 0..2000 {
        let p = (rng.next_u64() >> 11) as i64 * if rng.next_u64() & 1 == 0 { 1 } else { -1 };
        let q = 1 + (rng.next_u64() >> 11);
        assert_eq!(
            <f64 as Real>::from_ratio(p, q).to_bits(),
            (p as f64 / q as f64).to_bits(),
            "{p}/{q}"
        );
        assert_eq!(
            <f64 as Real>::recip_int(q).to_bits(),
            (1.0 / q as f64).to_bits(),
            "1/{q}"
        );
    }
}

/// RN of an octo-double value times 2^s, certified: None where v (1 +- 2^-400) rounds two ways (`Dy::to_f64` rounds
/// once, a subnormal to the grid of 2^-1074). OD's exp and ln are within 3.7 u^8 and 9.9 u^8 relative (u = 2^-53).
fn certified_rn(v: OD, s: i64) -> Option<f64> {
    let d = Dy::sum(&v.x).ldexp(s);
    let m = d.ldexp(-400);
    let (a, b) = (d.add(&m).to_f64(), d.sub(&m).to_f64());
    (a.to_bits() == b.to_bits()).then_some(a)
}

/// RN(e^x) from octo-double: e^(x + 1074 ln 2) 2^-1074 for x < -600, where OD's parts reach below 2^-1074 and its
/// absolute 8 2^-1074 would enter
fn exp_rn(x: f64) -> Option<f64> {
    if x < -600.0 {
        let ln2 = OD::from_f64(2.0).ln();
        certified_rn((OD::from_f64(x) + ln2 * OD::from_f64(1074.0)).exp(), -1074)
    } else {
        certified_rn(OD::from_f64(x).exp(), 0)
    }
}

/// the inputs of the rounding check: exp's over [-745, 709.7], a sixth with subnormal results, and within 2^-60 of 0;
/// ln's over every positive f64 (subnormals included) and within 2^-29 of 1
fn exp_ln_inputs() -> (Vec<f64>, Vec<f64>) {
    let mut rng = Rng(16);
    let mut xs: Vec<f64> = (0..6000).map(|_| rng.sym() * 709.7).collect();
    xs.extend((0..2000).map(|_| -708.0 - 37.0 * rng.unit()));
    xs.extend((0..500).map(|_| rng.sym() * 2f64.powi(-((rng.next_u64() % 61) as i32))));
    xs.extend([0.0, -0.0, 1.0, -708.0, -745.0, 709.78]);
    let mut ys: Vec<f64> = (0..6000)
        .map(|_| loop {
            let b = rng.next_u64() >> 1;
            if b != 0 && b >> 52 != 0x7ff {
                break f64::from_bits(b);
            }
        })
        .collect();
    ys.extend((0..2000).map(|_| 1.0 + ((rng.next_u64() >> 40) as f64 - 2f64.powi(23)) * 2f64.powi(-52)));
    ys.extend([1.0, 2.0, f64::MIN_POSITIVE, f64::MAX, f64::from_bits(1)]);
    (xs, ys)
}

/// the inputs where exp or ln differs from the certified RN, and the count of those left uncertified
fn rounding_misses(exp: impl Fn(f64) -> f64, ln: impl Fn(f64) -> f64) -> (Vec<String>, usize) {
    let (xs, ys) = exp_ln_inputs();
    let (mut bad, mut open) = (vec![], 0);
    for (f, name, v, want) in xs.iter().map(|&x| (exp(x), "exp", x, exp_rn(x))).chain(
        ys.iter()
            .map(|&y| (ln(y), "ln", y, certified_rn(OD::from_f64(y).ln(), 0))),
    ) {
        match want {
            Some(w) if w.to_bits() != f.to_bits() => bad.push(format!("{name}({v:e}) = {f:e}, RN {w:e}")),
            Some(_) => {}
            None => {
                open += 1;
                bad.push(format!("{name}({v:e}) uncertified"));
            }
        }
    }
    (bad, open)
}

/// f64's `Real::exp` and `Real::ln` are the correctly rounded values on 8506 and 8005 inputs, subnormal results
/// included, and `V8::exp` and `V8::ln` give the same bits on each lane
#[test]
fn f64_exp_and_ln_are_correctly_rounded() {
    let (bad, open) = rounding_misses(<f64 as Real>::exp, <f64 as Real>::ln);
    assert!(
        bad.is_empty() && open == 0,
        "{} misses ({open} uncertified): {:?}",
        bad.len(),
        &bad[..bad.len().min(5)]
    );
    let (xs, ys) = exp_ln_inputs();
    // eight inputs to a vector, each lane against Real's of its own input
    for (v, f, g) in [
        (
            &xs,
            multidouble::v8::V8::<Native>::exp as fn(_) -> _,
            <f64 as Real>::exp as fn(f64) -> f64,
        ),
        (&ys, multidouble::v8::V8::<Native>::ln, <f64 as Real>::ln),
    ] {
        for c in v.chunks(8) {
            let a: [f64; 8] = std::array::from_fn(|j| c[j % c.len()]);
            let got = f(multidouble::v8::V8::from_array(a)).to_array();
            for j in 0..8 {
                assert_eq!(got[j].to_bits(), g(a[j]).to_bits(), "lane {j} of {a:?}");
            }
        }
    }
}

/// Control: exp and ln one ulp up in magnitude miss the rounding check
#[test]
fn control_exp_and_ln_one_ulp_off_miss_rounding() {
    let up = |v: f64| if v == 0.0 { v } else { f64::from_bits(v.to_bits() + 1) };
    let (bad, _) = rounding_misses(|x| up(<f64 as Real>::exp(x)), |y| up(<f64 as Real>::ln(y)));
    assert!(bad.len() > 16000, "{} misses", bad.len());
}

/// Control (feature `mutate`): `from_f64` one unit up is seen by the delegation check, in every type
#[cfg(feature = "mutate")]
#[test]
fn control_from_f64_up_fails_delegation() {
    use multidouble::real::mutate;
    mutate::set(mutate::FROM_F64);
    let seen = [delegation_f64(), delegation_dd(), delegation_qd(), delegation_od()];
    mutate::set(0);
    for r in seen {
        let m = r.expect("the mutation must be seen");
        assert!(m.contains("from_f64"), "{m}");
    }
}

// ---- the Cauchy sum ----

/// 300 random sums of 1 to 40 terms (a, b of length k + 1), exponents within 2^+-e
fn sums<T: Real>(seed: u64, e: i32) -> Vec<(Vec<T>, Vec<T>)> {
    let mut rng = Rng(seed);
    (0..300)
        .map(|_| {
            let k = (rng.next_u64() % 40) as usize;
            let a: Vec<T> = (0..=k).map(|_| random(&mut rng, e)).collect();
            let b: Vec<T> = (0..=k).map(|_| random(&mut rng, e)).collect();
            (a, b)
        })
        .collect()
}

/// lane 0 of the accumulator of the type's lane, as multishoot's `Scalar::cauchy` formed it
trait LaneCauchy: Real {
    fn lane_cauchy(a: &[Self], b: &[Self], k: usize) -> Self;
}
macro_rules! lane_cauchy {
    ($t:ty, $lane:ident) => {
        impl LaneCauchy for $t {
            fn lane_cauchy(a: &[$t], b: &[$t], k: usize) -> $t {
                let mut acc = <$lane>::acc0();
                for j in 0..=k {
                    acc = <$lane>::acc(acc, <$lane>::splat(a[j]), <$lane>::splat(b[k - j]));
                }
                <$lane>::fin(acc).lane(0)
            }
        }
    };
}
lane_cauchy!(DD, DV);
lane_cauchy!(QD, QV);
lane_cauchy!(OD, OV);

/// the sums whose `cauchy` differs from lane 0 of the lane accumulator
fn lane_mismatches<T: LaneCauchy + Bits>(seed: u64, e: i32) -> usize {
    sums::<T>(seed, e)
        .iter()
        .filter(|(a, b)| {
            let k = a.len() - 1;
            T::cauchy(a, b, k).bits() != T::lane_cauchy(a, b, k).bits()
        })
        .count()
}

#[test]
fn cauchy_is_the_lane_accumulator() {
    assert_eq!(lane_mismatches::<DD>(21, 30), 0);
    assert_eq!(lane_mismatches::<QD>(22, 30), 0);
    assert_eq!(lane_mismatches::<OD>(23, 30), 0);
}

/// `DdAcc` against `DDotAcc` through the same sums, on its own
#[test]
fn dd_acc_is_the_lane_accumulator() {
    let mut rng = Rng(24);
    for n in 0..300 {
        let k = n % 40;
        let (a, b): (Vec<DD>, Vec<DD>) = (
            (0..=k).map(|_| random(&mut rng, 30)).collect(),
            (0..=k).map(|_| random(&mut rng, 30)).collect(),
        );
        let mut s = DdAcc::zero();
        let mut l = DV::acc0();
        for j in 0..=k {
            s = s.add_prod(a[j], b[j]);
            l = DV::acc(l, DV::splat(a[j]), DV::splat(b[j]));
            // the sum of a plain value, too
            s = s.add(b[j]);
            l = DV::acc1(l, DV::splat(b[j]));
        }
        assert_eq!(s.finish().bits(), DV::fin(l).lane(0).bits(), "k = {k}");
    }
}

/// Control (feature `mutate`): the plain sum of products is not the accumulator, in every multi-double, and `DdAcc`
/// without the products' error terms is not `DDotAcc`
#[cfg(feature = "mutate")]
#[test]
fn control_plain_sum_fails_the_lane_equality() {
    use multidouble::real::mutate;
    mutate::set(mutate::PLAIN_CAUCHY);
    let n = (
        lane_mismatches::<DD>(21, 30),
        lane_mismatches::<QD>(22, 30),
        lane_mismatches::<OD>(23, 30),
    );
    mutate::set(mutate::DD_ACC_NO_ERRORS);
    let m = lane_mismatches::<DD>(21, 30);
    mutate::set(0);
    assert!(
        n.0 > 0 && n.1 > 0 && n.2 > 0,
        "plain sums equal the accumulator's: {n:?}"
    );
    assert!(m > 0, "DdAcc without error terms equals DDotAcc");
}

/// Control (feature `mutate`): `DdAcc` without the products' error terms is not `DDotAcc`
#[cfg(feature = "mutate")]
#[test]
#[should_panic(expected = "k = ")]
fn control_dd_acc_without_errors_fails() {
    use multidouble::real::mutate;
    mutate::set(mutate::DD_ACC_NO_ERRORS);
    let r = std::panic::catch_unwind(dd_acc_is_the_lane_accumulator);
    mutate::set(0);
    if let Err(e) = r {
        std::panic::resume_unwind(e);
    }
}

/// f64's sum is the plain one, from the first product: `start` is the accumulator's start (-0 is the trait's)
fn f64_sum_differs(start: f64) -> usize {
    // sums with zeros of both signs among the products, whose sum is a zero of either sign
    let mut rng = Rng(25);
    let mut bad = 0;
    for n in 0..400 {
        let k = n % 6;
        let pick = |rng: &mut Rng| match rng.next_u64() % 4 {
            0 => 0.0,
            1 => -0.0,
            2 => 1.0,
            _ => -1.0,
        };
        let a: Vec<f64> = (0..=k).map(|_| pick(&mut rng)).collect();
        let b: Vec<f64> = (0..=k).map(|_| pick(&mut rng)).collect();
        let mut plain = a[0] * b[k];
        for j in 1..=k {
            plain += a[j] * b[k - j];
        }
        let mut acc = start;
        for j in 0..=k {
            acc += a[j] * b[k - j];
        }
        let got = if start.to_bits() == (-0.0f64).to_bits() {
            f64::cauchy(&a, &b, k)
        } else {
            acc
        };
        if got.to_bits() != plain.to_bits() {
            bad += 1;
        }
    }
    bad
}

#[test]
fn f64_cauchy_is_the_plain_sum() {
    assert_eq!(f64_sum_differs(-0.0), 0);
}

/// Control: a start of +0 loses the sign of a sum of negative zeros
#[test]
fn control_positive_zero_start_fails() {
    assert!(f64_sum_differs(0.0) > 0);
}

/// the error of `cauchy` against the exact sum, and the bound (|Z| + W) u^n, as a ratio error / bound, worst over the
/// sums; `wrong` moves each result by that many bounds (the control)
fn worst_error_over_bound<T: Bits>(seed: u64, wrong: f64) -> f64 {
    let un = 2f64.powi(-53 * T::PARTS as i32);
    let mut worst = 0.0f64;
    for (a, b) in sums::<T>(seed, 30) {
        let k = a.len() - 1;
        let mut z = Dy::zero();
        let mut w = Dy::zero();
        for j in 0..=k {
            let t = a[j].exact().mul(&b[k - j].exact());
            z = z.add(&t);
            w = w.add(&t.abs());
        }
        let got = T::cauchy(&a, &b, k).exact();
        let bound = z.abs().add(&w).mul(&Dy::from_f64(un * (k as f64 + 9.0)));
        let moved = if wrong == 0.0 {
            got
        } else {
            let step = bound.mul(&Dy::from_f64(wrong));
            got.add(&step)
        };
        let err = moved.sub(&z).abs();
        if err.is_zero() {
            continue;
        }
        worst = worst.max(err.ratio(&bound));
    }
    worst
}

#[test]
fn cauchy_is_within_the_accumulators_bound() {
    for (name, w) in [
        ("f64", worst_error_over_bound::<f64>(31, 0.0)),
        ("dd", worst_error_over_bound::<DD>(32, 0.0)),
        ("qd", worst_error_over_bound::<QD>(33, 0.0)),
        ("od", worst_error_over_bound::<OD>(34, 0.0)),
    ] {
        println!("cauchy {name}: worst error over (k + 9) u^n (|Z| + W) = {w:.3e}");
        assert!(w <= 1.0, "{name}: {w:e}");
    }
}

/// Control: the same results moved by twice the bound fail it
#[test]
fn control_moved_results_fail_the_bound() {
    for w in [
        worst_error_over_bound::<f64>(31, 2.0),
        worst_error_over_bound::<DD>(32, 2.0),
        worst_error_over_bound::<QD>(33, 2.0),
        worst_error_over_bound::<OD>(34, 2.0),
    ] {
        assert!(w > 1.0, "{w:e}");
    }
}

// ---- decimals ----

const PI: &str = "3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745028410270193852110555964462294895493038196";

/// pi rounded half to even to `digits` significant digits, in `to_sci`'s style, from the decimal text
fn pi_sci(text: &str, digits: usize) -> String {
    let ds: Vec<u8> = text.bytes().filter(|c| c.is_ascii_digit()).collect();
    let mut out: Vec<u8> = ds[..digits].to_vec();
    let next = ds[digits];
    let rest = ds[digits + 1..].iter().any(|&c| c != b'0');
    if next > b'5' || (next == b'5' && (rest || (out[digits - 1] - b'0') % 2 == 1)) {
        let mut i = digits;
        while i > 0 {
            i -= 1;
            if out[i] == b'9' {
                out[i] = b'0';
            } else {
                out[i] += 1;
                break;
            }
        }
    }
    let s = String::from_utf8(out).unwrap();
    format!("{}.{}e+00", &s[..1], &s[1..])
}

/// the digits at which each type prints pi, a few below what it holds
fn pi_digits<T: Real>() -> usize {
    match T::PARTS {
        1 => 15,
        2 => 30,
        4 => 60,
        _ => 120,
    }
}

/// whether the type's parse of `text`, printed at its digits, is pi rounded to them
fn prints_pi<T: Real>(text: &str) -> bool {
    let d = pi_digits::<T>();
    T::parse(PI).map(|x| x.to_sci(d)) == Ok(pi_sci(text, d))
}

#[test]
fn parse_and_print_pi() {
    assert!(prints_pi::<f64>(PI));
    assert!(prints_pi::<DD>(PI));
    assert!(prints_pi::<QD>(PI));
    assert!(prints_pi::<OD>(PI));
}

/// Control: pi with one digit changed (the 14th) is not what the types parse
#[test]
fn control_wrong_pi_fails() {
    let bad = PI.replacen("3.14159265358979", "3.14159265358978", 1);
    assert!(!prints_pi::<f64>(&bad));
    assert!(!prints_pi::<DD>(&bad));
    assert!(!prints_pi::<QD>(&bad));
    assert!(!prints_pi::<OD>(&bad));
}

fn exact_reads<T: Real>() {
    assert_eq!(T::parse("0.125").unwrap().to_f64(), 0.125, "{}", T::NAME);
    assert_eq!(T::parse("-2.5e3").unwrap().to_f64(), -2500.0, "{}", T::NAME);
    assert_eq!(T::parse(" 7 ").unwrap().to_f64(), 7.0, "{}", T::NAME);
    assert!(T::parse("x").is_err(), "{}", T::NAME);
    assert!(T::parse("").is_err(), "{}", T::NAME);
    assert_eq!(T::from_f64(1.5e-5).to_sci(5), "1.5000e-05", "{}", T::NAME);
    assert_eq!(T::from_f64(-0.0).to_sci(5), "-0.0000e+00", "{}", T::NAME);
    assert_eq!(T::from_f64(1234.5).to_sci(3), "1.23e+03", "{}", T::NAME);
}

#[test]
fn parse_reads_and_print_formats() {
    exact_reads::<f64>();
    exact_reads::<DD>();
    exact_reads::<QD>();
    exact_reads::<OD>();
}

/// a random decimal of 40 digits with an exponent: (text, exact value as digits n and power e: n 10^e)
fn random_decimal(rng: &mut Rng) -> (String, BigU, i64) {
    let mut digits = String::new();
    digits.push((b'1' + (rng.next_u64() % 9) as u8) as char);
    for _ in 1..40 {
        digits.push((b'0' + (rng.next_u64() % 10) as u8) as char);
    }
    let e = (rng.next_u64() % 41) as i64 - 20 - 39;
    (format!("{digits}e{e}"), BigU::from_dec(&digits), e)
}

/// the f64 nearest to m 2^e / den (m, den positive integers), by a quotient of at least 79 bits and a sticky remainder
fn round_ratio(m: &BigU, e: i64, den: &BigU) -> f64 {
    let shift = 80 + den.bits();
    let (q, sticky) = div_big(&m.shl(shift), den);
    round_to_f64(&q, e - shift as i64, sticky)
}

/// the double-double rounded from the exact decimal n 10^e: hi = RN(v), lo = RN(v - hi), by exact arithmetic
fn dd_of_decimal(n: &BigU, e: i64) -> [u64; 2] {
    let (num, den) = if e >= 0 {
        (n.mul(&BigU::pow_small(10, e as u64)), BigU::from_u64(1))
    } else {
        (n.clone(), BigU::pow_small(10, (-e) as u64))
    };
    let hi = round_ratio(&num, 0, &den);
    // the remainder v - hi = (num - hi den) / den, exactly
    let den_dy = Dy {
        neg: false,
        m: den.clone(),
        e: 0,
    };
    let num_dy = Dy {
        neg: false,
        m: num,
        e: 0,
    };
    let rem = num_dy.sub(&Dy::from_f64(hi).mul(&den_dy));
    let lo = if rem.is_zero() {
        0.0
    } else {
        let v = round_ratio(&rem.m, rem.e, &den);
        if rem.neg {
            -v
        } else {
            v
        }
    };
    let d = DD::new(hi, lo);
    [d.hi.to_bits(), d.lo.to_bits()]
}

/// big / small as (quotient, sticky = remainder nonzero), by shift and subtract
fn div_big(num: &BigU, den: &BigU) -> (BigU, bool) {
    let mut q = BigU::zero();
    let mut r = BigU::zero();
    for i in (0..num.bits()).rev() {
        r = r.shl(1);
        if num.bit(i) {
            r = r.add(&BigU::from_u64(1));
        }
        q = q.shl(1);
        if r.cmp(den) != std::cmp::Ordering::Less {
            r = r.sub(den);
            q = q.add(&BigU::from_u64(1));
        }
    }
    (q, !r.is_zero())
}

/// how many of 300 random decimals DD's `parse` reads other than the exactly rounded double-double; `shift` moves the
/// reference's decimal by that many units in the last place (the control)
fn dd_parse_misreads(shift: u64) -> usize {
    let mut rng = Rng(41);
    (0..300)
        .filter(|_| {
            let (text, n, e) = random_decimal(&mut rng);
            let n = n.add(&BigU::from_u64(shift));
            <DD as Real>::parse(&text).unwrap().bits() != dd_of_decimal(&n, e)
        })
        .count()
}

#[test]
fn dd_parse_is_the_rounded_decimal() {
    assert_eq!(dd_parse_misreads(0), 0);
}

/// Control: a reference one unit in the last place off disagrees with the parse
#[test]
fn control_shifted_decimals_fail_dd_parse() {
    // 10^9 units of the 40th digit are 10^-31 of the value, above the double-double's 2^-106 of it
    assert!(dd_parse_misreads(1_000_000_000) > 0);
}

// ---- the edges of the conversions ----

/// whether `from_dd` of a double-double -0 reads as -0 in the type, and `parse` of a decimal out of range as the
/// infinity, with no NaN in any part; `from_dd` and `parse` are the closures under test
fn edges_ok<T: Bits>(from_dd: &dyn Fn(DD) -> T, parse: &dyn Fn(&str) -> Result<T, String>) -> bool {
    let neg_zero = from_dd(DD::from_f64(-0.0)).to_f64();
    let (up, down) = (parse("1e309"), parse("-1e309"));
    let inf = |r: Result<T, String>, want: f64| match r {
        Ok(x) => x.bits().iter().all(|&b| !f64::from_bits(b).is_nan()) && x.to_f64() == want,
        Err(_) => false,
    };
    neg_zero == 0.0 && neg_zero.is_sign_negative() && inf(up, f64::INFINITY) && inf(down, f64::NEG_INFINITY)
}

#[test]
fn a_negative_zero_and_an_overflow_survive_the_conversions() {
    assert!(edges_ok::<f64>(&<f64 as Real>::from_dd, &<f64 as Real>::parse));
    assert!(edges_ok::<DD>(&<DD as Real>::from_dd, &<DD as Real>::parse));
    assert!(edges_ok::<QD>(&<QD as Real>::from_dd, &<QD as Real>::parse));
    assert!(edges_ok::<OD>(&<OD as Real>::from_dd, &<OD as Real>::parse));
}

/// Control: `hi + lo` turns a -0 into +0, and `QD::parse` then `QD::to_dd` gives a NaN low part
#[test]
fn control_the_plain_conversions_fail_the_edges() {
    let plain = |d: DD| d.hi + d.lo;
    let parse_f64 = <f64 as Real>::parse;
    assert!(!edges_ok::<f64>(&plain, &parse_f64));
    let naive = |s: &str| QD::parse(s).map(QD::to_dd);
    assert!(!edges_ok::<DD>(&<DD as Real>::from_dd, &naive));
}

// ---- hypot and atan2 ----

/// a random f64 of either sign whose exponent field lies in lo..=hi (0 gives a subnormal or a zero)
fn field_f64(r: &mut Rng, lo: u64, hi: u64) -> f64 {
    let f = lo + r.next_u64() % (hi - lo + 1);
    f64::from_bits((r.next_u64() & 1) << 63 | f << 52 | r.next_u64() >> 12)
}

/// v = m 2^e, m in [1, 2), for a finite v != 0, from its bits (exact, subnormals included)
fn split(v: f64) -> (f64, i64) {
    let b = v.abs().to_bits();
    let frac = (1u64 << 52) - 1;
    match (b >> 52) as i64 {
        0 => {
            let l = 63 - b.leading_zeros() as i64;
            (f64::from_bits(1023 << 52 | (b << (52 - l)) & frac), l - 1074)
        }
        f => (f64::from_bits(1023 << 52 | b & frac), f - 1023),
    }
}

/// the gap from |h| to the next f64 up (2^971 at f64::MAX, the gap to 2^1024)
fn ulp_up(h: f64) -> f64 {
    let a = h.abs();
    if a == f64::MAX {
        2f64.powi(971)
    } else {
        f64::from_bits(a.to_bits() + 1) - a
    }
}

/// the inputs of the hypot checks: 15000 pairs within 2^60 of each other anywhere in the range, 6000 of subnormal or
/// tiny values, 20000 of two subnormals, 5000 near overflow, 6000 of independent exponents, and the edges
fn hypot_inputs() -> Vec<(f64, f64)> {
    let mut r = Rng(17);
    let mut v = vec![];
    for _ in 0..15000 {
        let x = field_f64(&mut r, 0, 2046);
        let f = ((x.to_bits() >> 52) & 0x7ff).clamp(60, 1986);
        v.push((x, field_f64(&mut r, f - 60, f + 60)));
    }
    v.extend((0..6000).map(|_| (field_f64(&mut r, 0, 40), field_f64(&mut r, 0, 40))));
    v.extend((0..20000).map(|_| (field_f64(&mut r, 0, 0), field_f64(&mut r, 0, 0))));
    v.extend((0..5000).map(|_| (field_f64(&mut r, 1990, 2046), field_f64(&mut r, 1990, 2046))));
    v.extend((0..6000).map(|_| (field_f64(&mut r, 0, 2046), field_f64(&mut r, 0, 2046))));
    let t = f64::from_bits(1);
    v.extend([
        (3.0, 4.0),
        (3.0 * t, 4.0 * t),
        (t, t),
        (t, 0.0),
        (f64::MIN_POSITIVE, f64::MIN_POSITIVE),
        (f64::MAX, 1.0),
        (f64::MAX, f64::MAX),
        (f64::MAX / 2.0, f64::MAX / 2.0),
        (1.0, 1e-30),
    ]);
    v
}

/// whether h is RN(sqrt(x^2 + y^2)), decided exactly: the sum of the squares S against the squares of the midpoints
/// next to h (ties to even), and an infinite h against the overflow threshold 2^1024 - 2^970; and |h - sqrt S| in
/// ulps of h, from (h^2 - S) / 2h
fn hypot_check(x: f64, y: f64, h: f64) -> (bool, f64) {
    let (dx, dy) = (Dy::from_f64(x), Dy::from_f64(y));
    let s = dx.mul(&dx).add(&dy.mul(&dy));
    let top = Dy::sum(&[f64::MAX, 2f64.powi(970)]);
    if h.is_nan() {
        return (false, 0.0);
    }
    if h.is_infinite() {
        return (h > 0.0 && s.cmp_abs(&top.mul(&top)).is_ge(), 0.0);
    }
    if h == 0.0 {
        return (s.is_zero() && h.to_bits() == 0, 0.0);
    }
    let even = h.to_bits() & 1 == 0;
    let hi_mid = if h == f64::MAX {
        top
    } else {
        Dy::sum(&[h, f64::from_bits(h.to_bits() + 1)]).ldexp(-1)
    };
    let lo_mid = Dy::sum(&[h, f64::from_bits(h.to_bits() - 1)]).ldexp(-1);
    let (a, b) = (lo_mid.mul(&lo_mid), hi_mid.mul(&hi_mid));
    let above = match s.cmp_abs(&a) {
        std::cmp::Ordering::Greater => true,
        std::cmp::Ordering::Equal => even,
        std::cmp::Ordering::Less => false,
    };
    let below = match s.cmp_abs(&b) {
        std::cmp::Ordering::Less => true,
        std::cmp::Ordering::Equal => even,
        std::cmp::Ordering::Greater => false,
    };
    let dh = Dy::from_f64(h);
    let err = dh
        .mul(&dh)
        .sub(&s)
        .ratio(&Dy::from_f64(h).mul(&Dy::from_f64(ulp_up(h))).ldexp(1));
    (above && below && h > 0.0, err)
}

/// the inputs where `f` is not RN(sqrt(x^2 + y^2)), and the largest |f - sqrt(x^2 + y^2)| in ulps
fn hypot_misses(f: impl Fn(f64, f64) -> f64) -> (Vec<String>, f64) {
    let (mut bad, mut worst) = (vec![], 0.0f64);
    for (x, y) in hypot_inputs() {
        let (ok, err) = hypot_check(x, y, f(x, y));
        worst = worst.max(err);
        if !ok {
            bad.push(format!("hypot({x:e}, {y:e}) = {:e}", f(x, y)));
        }
    }
    (bad, worst)
}

/// `real::hypot` is the correctly rounded sqrt(x^2 + y^2) at 52009 inputs over the whole range, subnormal results and
/// overflow included, decided in exact arithmetic, so within 1/2 ulp; its special cases are C's. libm's `hypot`
/// is compared for information only. Control: the result one ulp up misses at every input but the zeros.
#[test]
fn hypot_is_correctly_rounded() {
    use multidouble::real::hypot;
    let (bad, worst) = hypot_misses(hypot);
    let libm = hypot_inputs()
        .iter()
        .filter(|&&(x, y)| x.hypot(y).to_bits() != hypot(x, y).to_bits())
        .count();
    println!("hypot: largest error {worst:.6} ulp; libm's hypot differs at {libm} inputs (information only)");
    assert!(bad.is_empty(), "{} misses: {:?}", bad.len(), &bad[..bad.len().min(5)]);
    assert!(worst <= 0.5, "{worst}");
    let nan = f64::NAN;
    let inf = f64::INFINITY;
    for (x, y, want) in [
        (3.0, -4.0, 5.0),
        (0.0, -2.5, 2.5),
        (-0.0, 0.0, 0.0),
        (-0.0, -0.0, 0.0),
        (inf, nan, inf),
        (nan, -inf, inf),
        (-inf, 1.0, inf),
        (f64::MAX, f64::MAX, inf),
        (f64::MAX, 1.0, f64::MAX),
        (f64::from_bits(3), f64::from_bits(4), f64::from_bits(5)),
    ] {
        assert_eq!(hypot(x, y).to_bits(), want.to_bits(), "hypot({x:e}, {y:e})");
    }
    assert!(hypot(nan, 1.0).is_nan() && hypot(0.0, nan).is_nan());
    let up = |x: f64, y: f64| f64::from_bits(hypot(x, y).to_bits() + 1);
    let n = hypot_inputs().iter().filter(|&&(x, y)| hypot(x, y) != 0.0).count();
    assert_eq!(hypot_misses(up).0.len(), n, "control");
}

/// atan2(y, x) in quad-double, without libm: Newton's step t + tan(theta - t), whose error goes as -d^3 / 3, six
/// times from the nearest of 0, +-pi/2 and +-pi (|d| <= pi/4). For x, y with the larger in [1, 2) and the smaller
/// above 2^-110.
fn atan2_qd(y: f64, x: f64) -> QD {
    let (qx, qy) = (QD::from_f64(x), QD::from_f64(y));
    let h = QD::PI * QD::from_f64(0.5);
    let mut t = match (x.abs() >= y.abs(), x < 0.0, y.is_sign_negative()) {
        (true, false, _) => QD::ZERO,
        (true, true, false) => QD::PI,
        (true, true, true) => -QD::PI,
        (false, _, false) => h,
        (false, _, true) => -h,
    };
    for _ in 0..6 {
        let (s, c) = t.sin_cos();
        t = t + (qy * c - qx * s) / (qx * c + qy * s);
    }
    t
}

/// RN(atan2(y, x)) for finite nonzero x and y, certified: the quad-double angle 2^-180 relative away from any
/// rounding boundary, or None. Below 2^-100 the angle is u = |y / x| (its next term, u^3 / 3, is under 2^-200 u),
/// taken from the quotient of the significands and the difference of the exponents, so that a subnormal angle is
/// rounded once; above, the Newton steps on x and y scaled by one power of two
fn atan2_rn(y: f64, x: f64) -> Option<(f64, Dy)> {
    let ((my, ey), (mx, ex)) = (split(y), split(x));
    let d = if ey - ex < -100 {
        let u = QD::from_f64(my) / QD::from_f64(mx);
        let t = if x > 0.0 {
            u.exact().ldexp(ey - ex)
        } else {
            QD::PI.exact().sub(&u.exact().ldexp(ey - ex))
        };
        if y < 0.0 {
            t.neg()
        } else {
            t
        }
    } else {
        let e = ey.max(ex);
        let sc = |m: f64, k: i64| m * 2f64.powi((k - e) as i32);
        atan2_qd(sc(my, ey).copysign(y), sc(mx, ex).copysign(x)).exact()
    };
    let m = d.ldexp(-180);
    let (a, b) = (d.add(&m).to_f64(), d.sub(&m).to_f64());
    (a.to_bits() == b.to_bits()).then_some((a, d))
}

/// the inputs of the atan2 checks: 12000 pairs within 2^60 of each other, 6000 with y far below x (angles near 0
/// and pi, subnormal ones among them), 3000 with x far below y (near pi/2), 6000 of independent exponents, all signs
fn atan2_inputs() -> Vec<(f64, f64)> {
    let mut r = Rng(18);
    let mut v = vec![];
    for _ in 0..12000 {
        let x = field_f64(&mut r, 1, 2046);
        let f = ((x.to_bits() >> 52) & 0x7ff).clamp(61, 1986);
        v.push((field_f64(&mut r, f - 60, f + 60), x));
    }
    v.extend((0..6000).map(|_| (field_f64(&mut r, 0, 900), field_f64(&mut r, 1000, 2046))));
    v.extend((0..3000).map(|_| (field_f64(&mut r, 1000, 2046), field_f64(&mut r, 1, 900))));
    v.extend((0..6000).map(|_| (field_f64(&mut r, 1, 2046), field_f64(&mut r, 1, 2046))));
    v.retain(|&(y, x)| y != 0.0 && x != 0.0);
    v
}

/// the inputs where `f` is not the certified RN(atan2(y, x)), the count uncertified, and the largest |f - atan2| in
/// ulps
fn atan2_misses(f: impl Fn(f64, f64) -> f64) -> (Vec<String>, usize, f64) {
    let (mut bad, mut open, mut worst) = (vec![], 0, 0.0f64);
    for (y, x) in atan2_inputs() {
        let got = f(y, x);
        match atan2_rn(y, x) {
            Some((want, exact)) => {
                if got != 0.0 {
                    worst = worst.max(Dy::from_f64(got).sub(&exact).ratio(&Dy::from_f64(ulp_up(got))));
                }
                if got.to_bits() != want.to_bits() {
                    bad.push(format!("atan2({y:e}, {x:e}) = {got:e}, RN {want:e}"));
                }
            }
            None => open += 1,
        }
    }
    (bad, open, worst)
}

/// `real::atan2` is the correctly rounded angle at 27000 inputs (certified from quad-double), angles from the
/// subnormals to pi included, so within 1/2 ulp; and C's values at the zeros and infinities. libm's `atan2` is
/// compared for information only. Control: the result one ulp up misses at every input.
#[test]
fn atan2_is_correctly_rounded() {
    use multidouble::real::atan2;
    use std::f64::consts::{FRAC_PI_2, FRAC_PI_4, PI};
    let (bad, open, worst) = atan2_misses(atan2);
    let libm = atan2_inputs()
        .iter()
        .filter(|&&(y, x)| y.atan2(x).to_bits() != atan2(y, x).to_bits())
        .count();
    println!("atan2: largest error {worst:.6} ulp; {open} uncertified; libm's atan2 differs at {libm} inputs (information only)");
    assert!(
        bad.is_empty() && open == 0,
        "{} misses, {open} uncertified: {:?}",
        bad.len(),
        &bad[..bad.len().min(5)]
    );
    assert!(worst <= 0.5, "{worst}");
    let (inf, nan) = (f64::INFINITY, f64::NAN);
    let tq = 2.356194490192345;
    for (y, x, want) in [
        (0.0, 1.0, 0.0),
        (-0.0, 1.0, -0.0),
        (0.0, -1.0, PI),
        (-0.0, -1.0, -PI),
        (0.0, 0.0, 0.0),
        (-0.0, 0.0, -0.0),
        (0.0, -0.0, PI),
        (-0.0, -0.0, -PI),
        (1.0, 0.0, FRAC_PI_2),
        (-1.0, 0.0, -FRAC_PI_2),
        (1.0, -0.0, FRAC_PI_2),
        (-1.0, -0.0, -FRAC_PI_2),
        (1e300, 1e-300, FRAC_PI_2),
        (-1e-300, 1e300, -0.0),
        (1.0, inf, 0.0),
        (-1.0, inf, -0.0),
        (1.0, -inf, PI),
        (-1.0, -inf, -PI),
        (0.0, -inf, PI),
        (inf, inf, FRAC_PI_4),
        (-inf, inf, -FRAC_PI_4),
        (inf, -inf, tq),
        (-inf, -inf, -tq),
        (inf, 1.0, FRAC_PI_2),
        (-inf, -5.0, -FRAC_PI_2),
        (1.0, 1.0, FRAC_PI_4),
        (f64::from_bits(1), f64::from_bits(1), FRAC_PI_4),
        // u = 3 2^-1075, a midpoint of the subnormal grid: atan u < u rounds down, where y / x ties to even, up
        (f64::from_bits(3), 2.0, f64::from_bits(1)),
    ] {
        assert_eq!(atan2(y, x).to_bits(), want.to_bits(), "atan2({y:e}, {x:e})");
    }
    assert!(atan2(nan, 1.0).is_nan() && atan2(1.0, nan).is_nan() && atan2(nan, inf).is_nan());
    assert_eq!((f64::from_bits(3) / 2.0).to_bits(), 2, "the midpoint case is one");
    let up = |y: f64, x: f64| f64::from_bits(atan2(y, x).to_bits() + 1);
    let (bad, _, _) = atan2_misses(up);
    assert_eq!(bad.len(), atan2_inputs().len(), "control");
}
