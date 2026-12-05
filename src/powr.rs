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
//! The vectors run the same steps on their lanes, every lane's bits the scalar's on every backend: p and q, and so the
//! squarings and the root, are the same for every lane, each lane's power of two is chosen in f64 as the scalar
//! chooses it, and each operation is lane for lane the scalar's (`Real`'s operators, `mul_f`, `recip`, `sqrt`, `exp`
//! and `ln`). A lane whose value is special, or whose result has a NaN part (whose sign and payload follow the order
//! of the operands, which the compiler may change), takes the scalar's result. `V8::powr` rounds the double-double
//! power of each f64 lane to f64, and `powr::<f64>` rounds that of its argument (apart from x^(1/2), which is f64's
//! sqrt), so that neither depends on the platform's libm; `crate::fastpath`'s approximation decides that rounding for
//! nearly every argument, and the others take the double-double power.
use crate::dd::DD;
use crate::dv::DV;
use crate::od::OD;
use crate::ov::OV;
use crate::qd::QD;
use crate::qv::QV;
use crate::real::Real;
use crate::simd::Simd;
use crate::v8::{M8, V8};
use std::ops::{Add, Div, Mul, Sub};

/// 2^e for -1022 <= e <= 1023
fn two(e: i64) -> f64 {
    f64::from_bits(((1023 + e) as u64) << 52)
}

/// y 2^n, exact where y 2^n and the steps toward it stay normal: by factors 2^e, |e| <= 1000
fn ldexp<R: Real>(mut y: R, n: i64) -> R {
    let mut n = n.clamp(-4000, 4000);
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

/// floor(2^j ln 2) for j = 0..=10: the most ulps below 2 that a significand m may lie for log2(2^k m) to round up to
/// k + 1, where the f64 spacing just below k + 1 is 2^(j - 52)
const ROUND_UP_ULPS: [u64; 11] = [0, 1, 2, 5, 11, 22, 44, 88, 177, 354, 709];

/// floor(RN(log2 h)) of a positive finite h, from its bits, a subnormal's included: k = floor(log2 h), or k + 1 where
/// log2 h lies within half a spacing below k + 1, so that the correctly rounded log2 reaches it. With h = 2^k m and m =
/// 2 - c 2^-52, k + 1 - log2 h = c 2^-53 / ln 2 (1 + c 2^-54 + ...), within half the spacing 2^(j - 52) exactly when
/// c <= floor(2^j ln 2), as 2^j ln 2 is at least 0.09 from an integer and c^2 2^-54 < 3e-11.
fn floor_log2_rounded(h: f64) -> i64 {
    let b = h.to_bits();
    let (k, m) = match (b >> 52) as i64 {
        0 => {
            let l = 63 - b.leading_zeros() as i64;
            (l - 1074, b << (52 - l))
        }
        e => (e - 1023, (b & 0x000f_ffff_ffff_ffff) | 1 << 52),
    };
    let c = (1u64 << 53) - m;
    let n = k + 1;
    // j with spacing 2^(j - 52) just below n: past n's magnitude for n < 0, under it for n > 0; none reaches n = 0
    let j = match n {
        0 => return k,
        n if n > 0 => (64 - ((n - 1) as u64).leading_zeros()) as i64 - 1,
        n => 63 - (n.unsigned_abs()).leading_zeros() as i64,
    };
    if j >= 0 && c <= ROUND_UP_ULPS[j as usize] {
        n
    } else {
        k
    }
}

/// y 2^e as a `Scaled`, y positive and finite, by an exact power of two
fn scaled<R: Real>(y: R, e: i64) -> Scaled<R> {
    let t = floor_log2_rounded(y.to_f64());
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
    // f64, the one-part type: the double-double power rounded once, as `V8::powr` forms each lane, and not the f64
    // Newton step from a start in `Real::exp` and `Real::ln`, which lands within about an ulp; x^(1/2) stays f64's
    // sqrt, correctly rounded, which the double-double root rounded once is not where sqrt x lies within its error of
    // a midpoint
    let g = gcd(p.unsigned_abs(), q);
    if R::PARTS == 1 && !(p > 0 && p.unsigned_abs() == g && q == 2 * g) {
        let x = x.to_f64();
        return R::from_f64(crate::fastpath::powr(x, p, q).unwrap_or_else(|| powr(DD::from_f64(x), p, q).hi));
    }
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

/// The vectors of `DV`, `QV` and `OV` as their `powr` uses them: each operation lane for lane the bits of the scalar
/// type's own, on every backend
trait Lanes: Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Div<Output = Self> {
    type R: Real;
    type S: Simd;
    fn splat(x: Self::R) -> Self;
    fn get(self) -> [Self::R; 8];
    fn put(x: &[Self::R; 8]) -> Self;
    /// lane j times b_j, as `Real::mul_f`
    fn mul_v(self, b: V8<Self::S>) -> Self;
    /// per lane a where m holds, b elsewhere
    fn sel(m: M8<Self::S>, a: Self, b: Self) -> Self;
    /// the lanes with a NaN part (bit j lane j)
    fn nan_lanes(self) -> u8;
    fn recip(self) -> Self;
    fn sqrt(self) -> Self;
    fn exp(self) -> Self;
    fn ln(self) -> Self;
}

/// the lanes of m's bits (bit j lane j)
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn mask<S: Simd>(m: u8) -> M8<S> {
    V8::<S>::from_array(std::array::from_fn(|j| (m >> j & 1) as f64)).gt(V8::zero())
}

/// the lanes of the parts that hold a NaN
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn nan_parts<S: Simd>(c: &[V8<S>]) -> u8 {
    c.iter().fold(0, |m, &v| m | v.ne(v).bits())
}

impl<S: Simd> Lanes for DV<S> {
    type R = DD;
    type S = S;
    #[inline(always)]
    fn splat(x: DD) -> Self {
        DV::splat(x)
    }
    #[inline(always)]
    fn get(self) -> [DD; 8] {
        let (h, l) = (self.hi.to_array(), self.lo.to_array());
        std::array::from_fn(|j| DD { hi: h[j], lo: l[j] })
    }
    #[inline(always)]
    fn put(x: &[DD; 8]) -> Self {
        DV {
            hi: V8::from_array(x.map(|d| d.hi)),
            lo: V8::from_array(x.map(|d| d.lo)),
        }
    }
    #[inline(always)]
    fn mul_v(self, b: V8<S>) -> Self {
        DV::mul_v(self, b)
    }
    #[inline(always)]
    fn sel(m: M8<S>, a: Self, b: Self) -> Self {
        DV {
            hi: m.sel(a.hi, b.hi),
            lo: m.sel(a.lo, b.lo),
        }
    }
    #[inline(always)]
    fn nan_lanes(self) -> u8 {
        nan_parts(&[self.hi, self.lo])
    }
    #[inline(always)]
    fn recip(self) -> Self {
        DV::splat(DD::ONE) / self
    }
    #[inline(always)]
    fn sqrt(self) -> Self {
        DV::sqrt(self)
    }
    #[inline(always)]
    fn exp(self) -> Self {
        DV::exp(self)
    }
    #[inline(always)]
    fn ln(self) -> Self {
        DV::ln(self)
    }
}

macro_rules! lanes_of_parts {
    ($v:ident, $t:ty) => {
        impl<S: Simd> Lanes for $v<S> {
            type R = $t;
            type S = S;
            #[inline(always)]
            fn splat(x: $t) -> Self {
                $v::splat(x)
            }
            #[inline(always)]
            fn get(self) -> [$t; 8] {
                self.lanes()
            }
            #[inline(always)]
            fn put(x: &[$t; 8]) -> Self {
                $v::from_lanes(x)
            }
            #[inline(always)]
            fn mul_v(self, b: V8<S>) -> Self {
                $v::mul_v(self, b)
            }
            #[inline(always)]
            fn sel(m: M8<S>, a: Self, b: Self) -> Self {
                $v {
                    c: std::array::from_fn(|i| m.sel(a.c[i], b.c[i])),
                }
            }
            #[inline(always)]
            fn nan_lanes(self) -> u8 {
                nan_parts(&self.c)
            }
            #[inline(always)]
            fn recip(self) -> Self {
                $v::recip(self)
            }
            #[inline(always)]
            fn sqrt(self) -> Self {
                $v::sqrt(self)
            }
            #[inline(always)]
            fn exp(self) -> Self {
                $v::exp(self)
            }
            #[inline(always)]
            fn ln(self) -> Self {
                $v::ln(self)
            }
        }
    };
}
lanes_of_parts!(QV, QD);
lanes_of_parts!(OV, OD);

/// `Scaled` on the lanes: lane j y_j 2^(e_j)
#[derive(Clone, Copy)]
struct ScaledLanes<L> {
    y: L,
    e: [i64; 8],
}

/// `ldexp` on the lanes, lane j by n_j: each lane takes the scalar's factors, the lanes still above 2^1000 the next
/// one and the others none
#[inline]
fn ldexp_lanes<L: Lanes>(y: L, n: [i64; 8]) -> L {
    // compiled once per backend with its features rather than into every caller, as are the helpers below
    L::S::hot(
        #[inline(always)]
        move || {
            let mut y = y;
            let mut n = n.map(|v| v.clamp(-4000, 4000));
            loop {
                let (mut big, mut f) = (0u8, [1.0; 8]);
                for j in 0..8 {
                    if n[j].abs() > 1000 {
                        let e = n[j].signum() * 1000;
                        (big, f[j], n[j]) = (big | 1 << j, two(e), n[j] - e);
                    }
                }
                if big == 0 {
                    return y.mul_v(V8::from_array(n.map(two)));
                }
                y = L::sel(mask(big), y.mul_v(V8::from_array(f)), y);
            }
        },
    )
}

/// `scaled` on the lanes
#[inline]
fn scaled_lanes<L: Lanes>(y: L, e: [i64; 8]) -> ScaledLanes<L> {
    L::S::hot(
        #[inline(always)]
        move || {
            let h = y.get();
            let t: [i64; 8] = std::array::from_fn(|j| floor_log2_rounded(h[j].to_f64()));
            ScaledLanes {
                y: ldexp_lanes(y, t.map(|v| -v)),
                e: std::array::from_fn(|j| e[j] + t[j]),
            }
        },
    )
}

/// `pow_u` on the lanes: the same squarings and products on every lane
#[inline]
fn pow_u_lanes<L: Lanes>(x: ScaledLanes<L>, n: u32) -> ScaledLanes<L> {
    L::S::hot(
        #[inline(always)]
        move || {
            debug_assert!(n >= 1);
            let (mut acc, mut b, mut n) = (None::<ScaledLanes<L>>, x, n);
            loop {
                if n & 1 == 1 {
                    acc = Some(acc.map_or(b, |a| scaled_lanes(a.y * b.y, std::array::from_fn(|j| a.e[j] + b.e[j]))));
                }
                n >>= 1;
                if n == 0 {
                    return acc.expect("n >= 1");
                }
                b = scaled_lanes(b.y * b.y, b.e.map(|e| 2 * e));
            }
        },
    )
}

/// `root` on the lanes, lane j's t_j
#[inline]
fn root_lanes<L: Lanes>(y: L, t: [i64; 8], q: u32) -> L {
    L::S::hot(
        #[inline(always)]
        move || {
            let lt = L::splat(L::R::from_f64(2.0).ln()).mul_v(V8::from_array(t.map(|v| v as f64)));
            let r = ((y.ln() + lt) * L::splat(L::R::recip_int(q as u64))).exp();
            let rq = pow_u_lanes(scaled_lanes(r, [0; 8]), q - 1);
            let d = ldexp_lanes(y / rq.y, std::array::from_fn(|j| t[j] - rq.e[j]));
            r + (d - r) / L::splat(L::R::from_f64(q as f64))
        },
    )
}

/// `powr` on the lanes, each lane bitwise the scalar's power of its value
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn powr_lanes<L: Lanes>(x: L, p: i32, q: u32) -> L {
    assert!(q >= 1, "powr: q = 0");
    if p == 0 {
        return L::splat(L::R::ONE);
    }
    let xs = x.get();
    // the special values (NaN, zero, negative, infinite) take the scalar; their lanes run 1^(p/q) meanwhile
    let mut sp = 0u8;
    for j in 0..8 {
        let h = xs[j].to_f64();
        if !(h > 0.0 && h < f64::INFINITY) {
            sp |= 1 << j;
        }
    }
    let x = if sp == 0 {
        x
    } else {
        L::sel(mask(sp), L::splat(L::R::ONE), x)
    };
    let g = gcd(p.unsigned_abs(), q);
    let (a, qg) = (p.unsigned_abs() / g, q / g);
    let xa = pow_u_lanes(scaled_lanes(x, [0; 8]), a);
    let n = xa.e.map(|e| e.div_euclid(qg as i64));
    let t = xa.e.map(|e| e.rem_euclid(qg as i64));
    let r = match qg {
        1 => xa.y,
        2 => ldexp_lanes(xa.y, t).sqrt(),
        _ => root_lanes(xa.y, t, qg),
    };
    let y = if p > 0 {
        ldexp_lanes(r, n)
    } else {
        ldexp_lanes(r.recip(), n.map(|v| -v))
    };
    let redo = sp | y.nan_lanes();
    if redo == 0 {
        return y;
    }
    let mut out = y.get();
    for j in 0..8 {
        if redo >> j & 1 == 1 {
            out[j] = powr(xs[j], p, q);
        }
    }
    L::put(&out)
}

impl<S: Simd> DV<S> {
    /// x^(p/q) on every lane, each lane bitwise `DD::powr` of its value
    #[inline]
    pub fn powr(self, p: i32, q: u32) -> Self {
        S::vectorize(
            #[inline(always)]
            || powr_lanes(self, p, q),
        )
    }
}

impl<S: Simd> QV<S> {
    /// x^(p/q) on every lane, each lane bitwise `QD::powr` of its value
    #[inline]
    pub fn powr(self, p: i32, q: u32) -> Self {
        S::vectorize(
            #[inline(always)]
            || powr_lanes(self, p, q),
        )
    }
}

impl<S: Simd> OV<S> {
    /// x^(p/q) on every lane, each lane bitwise `OD::powr` of its value
    #[inline]
    pub fn powr(self, p: i32, q: u32) -> Self {
        S::vectorize(
            #[inline(always)]
            || powr_lanes(self, p, q),
        )
    }
}

impl<S: Simd> V8<S> {
    /// x^(p/q) on every lane: `DD::powr` of the lane rounded to f64. The lanes run `crate::fastpath`'s approximation
    /// together, with the scalar's steps, and a lane it does not decide takes `DD::powr`; p = 0 and q = 0 take
    /// `DV::powr`.
    #[inline]
    pub fn powr(self, p: i32, q: u32) -> Self {
        if p == 0 || q == 0 {
            return DV {
                hi: self,
                lo: V8::zero(),
            }
            .powr(p, q)
            .hi;
        }
        S::vectorize(
            #[inline(always)]
            || crate::fastpath::powr_lanes(self, p, q, |v| powr(DD::from_f64(v), p, q).hi),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::floor_log2_rounded;
    use crate::exact::Dy;
    use crate::od::OD;

    /// floor(RN(log2 h)) from octo-double: ln h / ln 2 within about 2^-410 relative, rounded by `Dy`, None where that
    /// value rounds two ways within 2^-400 of itself
    fn reference(h: f64) -> Option<i64> {
        let l = OD::from_f64(h).ln() / OD::from_f64(2.0).ln();
        let d = Dy::sum(&l.x);
        let m = d.ldexp(-400);
        let (a, b) = (d.add(&m).to_f64(), d.sub(&m).to_f64());
        (a == b).then(|| a.floor() as i64)
    }

    /// h = 2^k (2 - c 2^-52) for c = 1..=800 at exponents from -1022 to the top, the subnormals 2^j - c (in units of
    /// 2^-1074) likewise, and the powers of two between
    fn inputs() -> Vec<f64> {
        let mut v = vec![];
        for k in (-1022..=1022i64).step_by(13).chain([-2, -1, 0, 1, 2, 3, 1022]) {
            v.extend((1..=800u64).map(|c| f64::from_bits(((k + 1023) as u64) << 52 | ((1u64 << 52) - c))));
            v.push(f64::from_bits(((k + 1023) as u64) << 52));
        }
        for j in 1..=52u32 {
            v.extend((1..=800u64.min(1 << (j - 1))).map(|c| f64::from_bits((1u64 << j) - c)));
            v.push(f64::from_bits(1u64 << j));
        }
        v
    }

    fn misses(f: impl Fn(f64) -> i64) -> usize {
        inputs()
            .iter()
            .filter(|&&h| reference(h).expect("certified") != f(h))
            .count()
    }

    /// the integer rule is the floor of the correctly rounded log2 on 166840 inputs next to the powers of two
    #[test]
    fn floor_log2_rounded_is_the_rounded_log2s_floor() {
        assert_eq!(misses(floor_log2_rounded), 0);
    }

    /// Control: the exponent alone, and the rule one ulp wider, miss
    #[test]
    fn control_plain_floor_misses() {
        let plain = |h: f64| {
            let b = h.to_bits();
            match (b >> 52) as i64 {
                0 => 63 - b.leading_zeros() as i64 - 1074,
                e => e - 1023,
            }
        };
        assert!(misses(plain) > 100);
        let wider = |h: f64| floor_log2_rounded(f64::from_bits(h.to_bits() + 1));
        assert!(misses(wider) > 0);
    }
}
