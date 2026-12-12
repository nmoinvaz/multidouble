use super::*;
use crate::dd::pow2i;
use crate::real::{atan2_dd, hypot, hypot_dd, scale_exp};

/// u^2 for u = 2^-53
const U2: f64 = 1.0 / (1u128 << 106) as f64;

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    /// uniform in [-1, 1), a multiple of 2^-52
    fn sym(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * 2f64.powi(-52) - 1.0
    }
    /// a random sign times a mantissa in [1, 2) times 2^e, for e in lo..=hi
    fn value(&mut self, lo: i32, hi: i32) -> f64 {
        let e = lo + (self.next_u64() % (hi - lo + 1) as u64) as i32;
        (1.0 + self.sym().abs()) * pow2i(e) * self.sym().signum()
    }
}

/// sqrt(x^2 + y^2) to quad-double accuracy, with the arguments scaled by a power of two to keep the squares in range
fn hypot_qd(x: f64, y: f64) -> QD {
    let e = scale_exp(x.abs().max(y.abs()));
    let (qx, qy) = (QD::from_f64(x * pow2i(-e)), QD::from_f64(y * pow2i(-e)));
    let r = (qx * qx + qy * qy).sqrt();
    r * QD::from_f64(pow2i(e))
}

/// the angle of (x, y) to quad-double accuracy, without libm and nothing of `atan2_dd`: Newton's step
/// t + tan(theta - t) in quad-double, whose error goes as -d^3 / 3, six times from the nearest of 0, +-pi/2 and
/// +-pi (|d| <= pi/4): 0.21, 3.4e-3, 1.3e-8, 7e-25, 1e-73 and below. A zero y takes its sign to +-pi.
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

/// |got - want| / |want| in units of u^2
fn err_u2(got: DD, want: QD) -> f64 {
    ((QD::from_dd(got) - want).to_f64() / want.to_f64()).abs() / U2
}

#[test]
fn hypot_dd_is_within_its_bound() {
    let mut r = Rng(0x68);
    let mut worst = 0.0f64;
    let mut cases: Vec<(f64, f64)> = vec![
        (3.0, 4.0),
        (5.0, 12.0),
        (1.0, 1.0),
        (1.0, 1e-30),
        (f64::MAX / 2.0, f64::MAX / 4.0),
    ];
    for i in 0..40000 {
        let a = r.value(-880, 1020);
        // the second argument within a few binades of the first, or independent
        let b = if i % 2 == 0 {
            a * r.sym() * 4.0
        } else {
            r.value(-880, 1020)
        };
        cases.push((a, b));
    }
    for (a, b) in cases {
        let want = hypot_qd(a, b);
        let got = hypot_dd(a, b);
        if want.to_f64() < pow2i(-900) || !want.to_f64().is_finite() {
            continue;
        }
        worst = worst.max(err_u2(got, want));
        assert_eq!(
            got.hi.to_bits(),
            want.to_f64().to_bits(),
            "hypot({a:e}, {b:e}) is not correctly rounded"
        );
        assert_eq!(got.hi.to_bits(), hypot(a, b).to_bits());
    }
    eprintln!("hypot_dd worst relative error {worst:.3} u^2");
    assert!(worst <= 4.0, "worst {worst} u^2");
    // control: the high part alone is far outside the bound
    let want = hypot_qd(1.0, 1e-8);
    assert!(err_u2(DD::from_f64(hypot_dd(1.0, 1e-8).hi), want) > 4.0, "control");
}

#[test]
fn hypot_special_values() {
    assert_eq!(hypot(3.0, -4.0), 5.0);
    assert_eq!(hypot(0.0, -2.5), 2.5);
    assert_eq!(hypot(-0.0, 0.0), 0.0);
    assert_eq!(hypot(f64::INFINITY, f64::NAN), f64::INFINITY);
    assert_eq!(hypot(f64::NAN, -f64::INFINITY), f64::INFINITY);
    assert!(hypot(f64::NAN, 1.0).is_nan());
    assert_eq!(hypot(f64::MAX, f64::MAX), f64::INFINITY);
    assert_eq!(hypot(f64::MAX, 1.0), f64::MAX);
}

#[test]
fn atan2_dd_is_within_its_bound() {
    let mut r = Rng(0xa7);
    let mut worst = 0.0f64;
    let mut cases: Vec<(f64, f64)> = vec![
        (1.0, 1.0),
        (1.0, -1.0),
        (-1.0, -1.0),
        (-1.0, 1.0),
        (4.0, 3.0),
        (1e-300, -1.0),
    ];
    for i in 0..30000 {
        let (y, x) = (r.value(-300, 300), r.value(-300, 300));
        // the ratio near 1, and the angles next to 0, pi/2 and pi
        cases.push(match i % 3 {
            0 => (y, x),
            1 => (y, y * (1.0 + r.sym() * 1e-3)),
            _ => (r.value(-880, -1) * r.sym().signum(), r.value(0, 1) * r.sym().signum()),
        });
    }
    for (y, x) in cases {
        let want = atan2_qd(y, x);
        let got = atan2_dd(y, x);
        if want.to_f64().abs() < pow2i(-900) {
            continue;
        }
        worst = worst.max(err_u2(got, want));
        assert_eq!(
            got.hi.to_bits(),
            want.to_f64().to_bits(),
            "atan2({y:e}, {x:e}) is not correctly rounded"
        );
    }
    eprintln!("atan2_dd worst relative error {worst:.3} u^2");
    assert!(worst <= 4.0, "worst {worst} u^2");
    // control: the high part alone is far outside the bound
    let want = atan2_qd(1.0, 3.0);
    assert!(err_u2(DD::from_f64(atan2_dd(1.0, 3.0).hi), want) > 4.0, "control");
}

/// the phase `clu_logdet` reports for a sum of phases: modulo 2 pi, in (-pi, pi]
fn reduced(a: f64) -> f64 {
    use std::f64::consts::PI;
    let a = a.rem_euclid(2.0 * PI);
    if a > PI {
        a - 2.0 * PI
    } else {
        a
    }
}

/// `clu_pivots` of a 1 x 1 matrix is the modulus rounded once, the logarithm of that f64 rounded once, and the angle
/// rounded once, bit for bit and within 4 ulp of libm's, and the reported phase is that angle reduced. Control:
/// `LnUlp` fails exactly the checks of the logarithm, at every value.
#[test]
fn clu_pivot_is_correctly_rounded() {
    let mut r = Rng(0x1c);
    let ld = ld_for(1);
    let col = |v: f64| {
        let mut c = vec![0.0; ld];
        c[0] = v;
        c
    };
    // the checks, each by name
    let checks = |x: f64, y: f64, got: ((f64, f64, f64, f64), CluPivots)| {
        let ((la, arg, pmin, pmax), p) = got;
        let mag = hypot_qd(x, y).to_f64();
        let (ln, ang) = (QD::from_f64(mag).ln().to_f64(), atan2_qd(y, x).to_f64());
        let near = |a: f64, b: f64| (a - b).abs() <= 4.0 * f64::EPSILON * b.abs();
        [
            ("pmin", pmin == mag),
            ("pmax", pmax == mag),
            ("ln", la.to_bits() == ln.to_bits()),
            ("ln raw", p.ln_abs[0].to_bits() == ln.to_bits()),
            ("arg raw", p.arg[0].to_bits() == ang.to_bits()),
            ("arg", arg.to_bits() == reduced(0.0 + ang).to_bits()),
            ("ln vs libm", near(p.ln_abs[0], mag.ln())),
            ("arg vs libm", near(p.arg[0], y.atan2(x))),
        ]
    };
    let mut libm = [0usize; 3];
    for _ in 0..3000 {
        let (x, y) = (r.value(-300, 300), r.value(-300, 300));
        let (mag, ang) = (hypot_qd(x, y).to_f64(), atan2_qd(y, x).to_f64());
        libm[0] += (x.hypot(y) != mag) as usize;
        libm[1] += (mag.ln().to_bits() != QD::from_f64(mag).ln().to_f64().to_bits()) as usize;
        libm[2] += (y.atan2(x) != ang) as usize;
        let run = |c| clu_pivots_control(1, ld, col(x), col(0.0), col(y), col(0.0), false, c).unwrap();
        let bad = |c| {
            checks(x, y, run(c))
                .iter()
                .filter(|k| !k.1)
                .map(|k| k.0)
                .collect::<Vec<_>>()
        };
        assert_eq!(bad(CluControl::None), Vec::<&str>::new(), "({x:e}, {y:e})");
        assert_eq!(
            bad(CluControl::LnUlp),
            vec!["ln", "ln raw"],
            "control at ({x:e}, {y:e})"
        );
    }
    eprintln!(
        "libm differs from the correctly rounded value in 3000: hypot {}, ln {}, atan2 {}",
        libm[0], libm[1], libm[2]
    );
}
