//! Rational powers x^(p/q) of a positive number in double-double ([`DD::powr`]), quad-double ([`QD::powr`]) and
//! octo-double ([`OD::powr`]), and on every lane of their vectors and of the f64 vector ([`DV::powr`], [`QV::powr`],
//! [`OV::powr`], [`V8::powr`]).
//!
//! With p/q in lowest terms and a = |p|, x^a is formed by repeated squaring as y 2^e with y in [1, 2), each product
//! brought back to [1, 2) by an exact power of two, so that no step overflows or underflows where x^(p/q) does not,
//! and that the steps stay away from the subnormals, whose missing low bits would cost a double-double near 2^-1000
//! most of its precision. With e = n q + t, 0 <= t < q, x^(a/q) = (y 2^t)^(1/q) 2^n, and the root r of y 2^t lies
//! in [1, 2). The root starts from e^((ln y + t ln 2) / q) in the type's own `exp` and `ln` ([`crate::explog`]), and
//! one Newton step on r^q = y 2^t, r + (y 2^t / r^(q - 1) - r) / q with r^(q - 1) in the same scaled form, takes it to
//! the type's roundoff for every q; q = 2 takes the type's `sqrt`, and q = 1 takes no root. p < 0 takes the
//! reciprocal of r. The squaring's rounding errors double with each square, so the error grows like |p| / q roundings,
//! as the power's own condition number does.
//!
//! The special values: x^0 = 1 for every x, NaN included, as `f64::powf` gives; a NaN or negative x gives NaN; x = +-0
//! gives +0 for p > 0 and +inf for p < 0; x = +inf gives +inf for p > 0 and +0 for p < 0.
//!
//! The vectors form each lane by the scalar, so that every lane's bits are the scalar's on every backend.
//! `V8::powr` rounds the double-double power of each f64 lane to f64, so that it does not depend on the platform's
//! libm.
use crate::dd::DD;
use crate::dv::DV;
use crate::od::OD;
use crate::ov::OV;
use crate::qd::QD;
use crate::qv::QV;
use crate::real::Real;
use crate::simd::Simd;
use crate::v8::V8;

/// y 2^n, exact where y 2^n and the steps toward it stay normal: by factors 2^e, |e| <= 1000
fn ldexp<R: Real>(mut y: R, n: i64) -> R {
    let mut n = n.clamp(-4000, 4000);
    let two = |e: i64| f64::from_bits(((1023 + e) as u64) << 52);
    while n.abs() > 1000 {
        let e = n.signum() * 1000;
        y = y.mul_f(two(e));
        n -= e;
    }
    y.mul_f(two(n))
}

/// A positive finite number y 2^e with y in [1, 2), up to the rounding of the leading part's log2
#[derive(Clone, Copy)]
struct Scaled<R> {
    y: R,
    e: i64,
}

/// y 2^e as a `Scaled`, y positive and finite, by an exact power of two
fn scaled<R: Real>(y: R, e: i64) -> Scaled<R> {
    let t = y.to_f64().log2().floor() as i64;
    Scaled {
        y: ldexp(y, -t),
        e: e + t,
    }
}

/// x^n by repeated squaring, n >= 1, each square and product scaled back to [1, 2)
fn pow_u<R: Real>(x: Scaled<R>, n: u32) -> Scaled<R> {
    debug_assert!(n >= 1);
    let (mut acc, mut b, mut n) = (None::<Scaled<R>>, x, n);
    loop {
        if n & 1 == 1 {
            acc = Some(acc.map_or(b, |a| scaled(a.y * b.y, a.e + b.e)));
        }
        n >>= 1;
        if n == 0 {
            return acc.expect("n >= 1");
        }
        b = scaled(b.y * b.y, 2 * b.e);
    }
}

fn gcd(a: u32, b: u32) -> u32 {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

/// (y 2^t)^(1/q), y in [1, 2), 0 <= t < q, q >= 3: e^((ln y + t ln 2) / q), then one Newton step on r^q = y 2^t
fn root<R: Real>(y: R, t: i64, q: u32) -> R {
    let lt = R::from_f64(2.0).ln().mul_f(t as f64);
    let r = ((y.ln() + lt) * R::recip_int(q as u64)).exp();
    let rq = pow_u(scaled(r, 0), q - 1);
    // y 2^t / r^(q - 1), near r: the exponents nearly cancel
    let d = ldexp(y / rq.y, t - rq.e);
    r + (d - r) / R::from_f64(q as f64)
}

/// x^(p/q) in the arithmetic of R, q >= 1 (the module's documentation). Panics on q = 0.
pub fn powr<R: Real>(x: R, p: i32, q: u32) -> R {
    assert!(q >= 1, "powr: q = 0");
    if p == 0 {
        return R::ONE;
    }
    let h = x.to_f64();
    if h.is_nan() || h < 0.0 {
        return R::from_f64(f64::NAN);
    }
    let up = p > 0;
    if h == 0.0 {
        return R::from_f64(if up { 0.0 } else { f64::INFINITY });
    }
    if h == f64::INFINITY {
        return R::from_f64(if up { f64::INFINITY } else { 0.0 });
    }
    let g = gcd(p.unsigned_abs(), q);
    let (a, q) = (p.unsigned_abs() / g, q / g);
    // x^a = y 2^e, e = n q + t: x^(a/q) = (y 2^t)^(1/q) 2^n
    let xa = pow_u(scaled(x, 0), a);
    let (n, t) = (xa.e.div_euclid(q as i64), xa.e.rem_euclid(q as i64));
    let r = match q {
        1 => xa.y,
        2 => ldexp(xa.y, t).sqrt(),
        _ => root(xa.y, t, q),
    };
    if up {
        ldexp(r, n)
    } else {
        ldexp(r.recip(), -n)
    }
}

impl DD {
    /// x^(p/q), q >= 1 ([`crate::powr`])
    pub fn powr(self, p: i32, q: u32) -> DD {
        powr(self, p, q)
    }
}

impl QD {
    /// x^(p/q), q >= 1 ([`crate::powr`])
    pub fn powr(self, p: i32, q: u32) -> QD {
        powr(self, p, q)
    }
}

impl OD {
    /// x^(p/q), q >= 1 ([`crate::powr`])
    pub fn powr(self, p: i32, q: u32) -> OD {
        powr(self, p, q)
    }
}

impl<S: Simd> DV<S> {
    /// x^(p/q) on every lane, each lane bitwise `DD::powr` of its value
    pub fn powr(self, p: i32, q: u32) -> Self {
        let (mut h, mut l) = ([0.0; 8], [0.0; 8]);
        for j in 0..8 {
            let y = self.lane(j).powr(p, q);
            (h[j], l[j]) = (y.hi, y.lo);
        }
        DV::load(&h, &l)
    }
}

impl<S: Simd> QV<S> {
    /// x^(p/q) on every lane, each lane bitwise `QD::powr` of its value
    pub fn powr(self, p: i32, q: u32) -> Self {
        QV::from_lanes(&self.lanes().map(|x| x.powr(p, q)))
    }
}

impl<S: Simd> OV<S> {
    /// x^(p/q) on every lane, each lane bitwise `OD::powr` of its value
    pub fn powr(self, p: i32, q: u32) -> Self {
        OV::from_lanes(&self.lanes().map(|x| x.powr(p, q)))
    }
}

impl<S: Simd> V8<S> {
    /// x^(p/q) on every lane: `DD::powr` of the lane rounded to f64
    pub fn powr(self, p: i32, q: u32) -> Self {
        V8::from_array(self.to_array().map(|x| DD::from_f64(x).powr(p, q).hi))
    }
}
