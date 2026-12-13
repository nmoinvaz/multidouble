//! Scalar double-double (hi + lo, |lo| <= ulp(hi)/2, ~32 significant digits). Used for constants and set-up; the
//! hot loops use the 8-lane `dv::DV` with the same algorithms.
use crate::qd::QD;
use std::ops::{Add, Div, Mul, Neg, Sub};

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct DD {
    pub hi: f64,
    pub lo: f64,
}

#[inline(always)]
pub fn two_sum(a: f64, b: f64) -> (f64, f64) {
    let s = a + b;
    let bb = s - a;
    (s, (a - (s - bb)) + (b - bb))
}

#[inline(always)]
pub fn quick_two_sum(a: f64, b: f64) -> (f64, f64) {
    let s = a + b;
    (s, b - (s - a))
}

#[inline(always)]
pub fn two_prod(a: f64, b: f64) -> (f64, f64) {
    let p = a * b;
    (p, a.mul_add(b, -p))
}

/// 2^e as an f64 from its bits, exact for -1074 <= e <= 1023 and +inf for e = 1024: the powers of two of the crate,
/// whose value `f64::powi` leaves to the optimizer (a constant folded by the compiling host's `pow`, 2^-1074 as 0 at
/// run time)
pub const fn pow2i(e: i32) -> f64 {
    if e >= -1022 {
        f64::from_bits(((e + 1023) as u64) << 52)
    } else {
        f64::from_bits(1u64 << (e + 1074))
    }
}

/// floor(log2 |a|) from a's bits, for a finite and nonzero, subnormal ones included: the e with 2^e <= |a| < 2^(e + 1)
/// that `pow2i` takes, where `a.log2().floor()` can round up just below a power of two (f64::MAX's log2 rounds to
/// 1024). An infinite or NaN a gives 1023, a zero -1075.
pub const fn ilog2(a: f64) -> i32 {
    let b = a.to_bits();
    match ((b >> 52) & 0x7ff) as i32 {
        0 => 63 - (b & ((1 << 52) - 1)).leading_zeros() as i32 - 1074,
        0x7ff => 1023,
        ex => ex - 1023,
    }
}

/// The power of two nearest to x in the logarithm (within a factor of sqrt 2; x > 0, finite, and inside the range
/// whose nearest power of two is a normal f64, about 2^-1022 to 2^1023, which debug builds check): the scale for
/// computing in a variable rescaled by a power of two (`DD::mul_pwr2`, `crate::dual::Lane::mul_pwr2`), e.g. a
/// power series in x / pow2_near(x0), whose coefficients then stay near the scale of the evaluation radius instead
/// of growing like r^-k. The scaling is exact, so the values agree bit for bit with the unscaled recursion wherever
/// that neither overflows nor underflows. The power is decided from x's bits, x = 2^e m with m in [1, 2): 2^(e+1) for
/// m >= RN(sqrt 2), else 2^e, exact because RN(sqrt 2) > sqrt 2 and no f64 lies between them.
pub fn pow2_near(x: f64) -> f64 {
    debug_assert!(
        x > 0.0 && x.is_finite(),
        "pow2_near: {x} is not a positive finite number"
    );
    // a subnormal x to the normal range first, exactly
    let (y, e0) = if x < f64::MIN_POSITIVE {
        (x * pow2i(54), -54)
    } else {
        (x, 0)
    };
    let e = ((y.to_bits() >> 52) & 0x7ff) as i32 - 1023 + e0;
    let m = f64::from_bits((y.to_bits() & 0x000f_ffff_ffff_ffff) | 0x3ff0_0000_0000_0000);
    let p = pow2i(e + (m >= std::f64::consts::SQRT_2) as i32);
    debug_assert!(
        is_pwr2(p),
        "pow2_near: {x} rounds to a power of two outside the normal range ({p})"
    );
    p
}

/// `DD::powi`'s test that |h|^k overflows, RN(RN(log2 |h|) k) > 1023: decided by h's exponent e where (e + 1) k <=
/// 1023 or e k > 1023 settles it, and otherwise from `log2_f64`, the crate's own log2, so that no platform's libm
/// can move the branch
fn powi_overflows(h: f64, k: u32) -> bool {
    let e = ((h.to_bits() >> 52) & 0x7ff) as i64 - 1023;
    // a NaN takes the direct branch, as log2's NaN did
    if h.is_nan() || (e + 1) * k as i64 <= 1023 {
        false
    } else if e * k as i64 > 1023 {
        true
    } else {
        powi_overflows_near(h, k)
    }
}

/// the band between: e k <= 1023 < (e + 1) k, rare, so kept out of `DD::powi`'s inlined body
#[cold]
#[inline(never)]
fn powi_overflows_near(h: f64, k: u32) -> bool {
    crate::explog::log2_f64(h.abs()) * k as f64 > 1023.0
}

/// b is a normal power of two (positive or negative): the scales `mul_pwr2` accepts
#[inline(always)]
pub fn is_pwr2(b: f64) -> bool {
    let e = (b.to_bits() >> 52) & 0x7ff;
    b.to_bits() & 0x000f_ffff_ffff_ffff == 0 && e != 0 && e != 0x7ff
}

/// the hi and lo parts of double-doubles as two arrays, the inverse of `join`
pub fn split(v: &[DD]) -> (Vec<f64>, Vec<f64>) {
    (v.iter().map(|d| d.hi).collect(), v.iter().map(|d| d.lo).collect())
}

/// double-doubles from the arrays of their hi and lo parts, the parts as they are (`DD { hi, lo }`, not
/// renormalized). Arrays of different lengths panic.
pub fn join(hi: &[f64], lo: &[f64]) -> Vec<DD> {
    assert_eq!(
        hi.len(),
        lo.len(),
        "join: {} hi parts and {} lo parts",
        hi.len(),
        lo.len()
    );
    hi.iter().zip(lo).map(|(&hi, &lo)| DD { hi, lo }).collect()
}

impl DD {
    pub const ZERO: DD = DD { hi: 0.0, lo: 0.0 };
    pub const ONE: DD = DD { hi: 1.0, lo: 0.0 };
    /// DD's epsilon, 2^-104, as `QD::EPS` is QD's 2^-209 and `OD::EPS` OD's 2^-418 (`real::Real::EPSILON`)
    pub const EPS: f64 = f64::from_bits((1023 - 104) << 52);
    /// 2 pi
    pub const TWO_PI: DD = DD {
        hi: std::f64::consts::TAU,
        lo: 2.4492935982947064e-16,
    };

    /// hi + lo exactly, the two parts in either order: a two-sum, so `hi` is the sum rounded to nearest and `lo` its
    /// error, at most ulp(hi)/2. Parts in that order already keep their bits, except that a zero low part is +0 (the
    /// two-sum's error is never a negative zero). An infinite or NaN part gives a NaN low part.
    #[inline(always)]
    pub fn new(hi: f64, lo: f64) -> DD {
        let (h, l) = if crate::any_order::mutate::on(crate::any_order::mutate::AS_GIVEN) {
            quick_two_sum(hi, lo)
        } else {
            two_sum(hi, lo)
        };
        DD { hi: h, lo: l }
    }
    #[inline(always)]
    pub fn from_f64(x: f64) -> DD {
        DD { hi: x, lo: 0.0 }
    }
    /// hi + lo; a zero lo leaves hi as it is, so a zero keeps its sign (-0 + +0 would round to +0)
    #[inline(always)]
    pub fn to_f64(self) -> f64 {
        if self.lo == 0.0 {
            self.hi
        } else {
            self.hi + self.lo
        }
    }
    #[inline(always)]
    pub fn abs(self) -> DD {
        if self.hi < 0.0 {
            -self
        } else {
            self
        }
    }
    #[inline(always)]
    pub fn recip(self) -> DD {
        DD::ONE / self
    }
    /// self / b with two divisions where `/` has three: DWDivDW2, Algorithm 17 of J. Joldes, J.-M. Muller,
    /// V. Popescu, "Tight and rigorous error bounds for basic building blocks of double-word arithmetic", ACM Trans.
    /// Math. Softw. 44(2), 2017, doi:10.1145/3121432, with their Algorithm 7 for (b.hi + b.lo) th. Its relative error
    /// is at most 15 u^2 + 56 u^3 (their Theorem 7.1), a bound J.-M. Muller and L. Rideau proved formally (ACM Trans.
    /// Math. Softw. 48(1), 2022, doi:10.1145/3484514). `/` is within u^2 + O(u^3).
    /// Barring underflow and overflow; a zero or non-finite divisor gives whatever its steps give. The low part is
    /// never a negative zero (`Neg`'s canonical form).
    #[inline(always)]
    pub fn fast_div(self, b: DD) -> DD {
        let th = self.hi / b.hi;
        // (rh, rl) ~ (b.hi + b.lo) th
        let (ch, cl1) = two_prod(b.hi, th);
        let (h, tl1) = quick_two_sum(ch, b.lo * th);
        let (rh, rl) = quick_two_sum(h, tl1 + cl1);
        // self.hi - rh is exact (Sterbenz: rh is within (3u + 6u^2) self.hi of self.hi)
        let d = (self.hi - rh) + (self.lo - rl);
        let (h, l) = quick_two_sum(th, d / b.hi);
        DD { hi: h, lo: l + 0.0 }
    }
    /// the square: the two-product of hi, and 2 hi lo by one fused multiply-add, one rounding fewer than `self * self`
    #[inline(always)]
    pub fn sqr(self) -> DD {
        let (p, e) = two_prod(self.hi, self.hi);
        let e = (self.hi + self.hi).mul_add(self.lo, e);
        let (h, l) = quick_two_sum(p, e);
        DD { hi: h, lo: l }
    }
    /// the square root, within 25/8 u^2 = 3.125 u^2 relative (u = 2^-53): Algorithm 8 (SQRTDWtoDW) of V. Lefèvre,
    /// N. Louvet, J.-M. Muller, J. Picot, L. Rideau, "Accurate calculation of Euclidean norms using double-word
    /// arithmetic", ACM Trans. Math. Softw. 49(1), 2023, doi:10.1145/3568672, whose Theorem 3.5 (HAL hal-03482567v1)
    /// proves the bound, asymptotically optimal. Its condition x >= 2^(2k), k >= (emin + p)/2, keeps hi - s^2 exact;
    /// a smaller x is scaled by 2^972 first and the root by 2^-486 after, both exact. Zero, a negative, infinite or
    /// NaN hi gives hi.sqrt() with lo = 0.
    pub fn sqrt(self) -> DD {
        // zero, negative, NaN (unordered) or infinite
        if self.hi.partial_cmp(&0.0) != Some(std::cmp::Ordering::Greater) || self.hi == f64::INFINITY {
            return DD {
                hi: self.hi.sqrt(),
                lo: 0.0,
            };
        }
        // 2^(2k) with k = -484, the least even power of two the theorem allows in binary64
        if self.hi < f64::from_bits((1023 - 968) << 52) {
            return self.mul_pwr2(pow2i(972)).sqrt().mul_pwr2(pow2i(-486));
        }
        let sh = self.hi.sqrt();
        // exact: the remainder of a correctly rounded square root, by one fused multiply-add
        let rho1 = (-sh).mul_add(sh, self.hi);
        let rho2 = self.lo + rho1;
        let sl = rho2 / (sh + sh);
        let (h, l) = quick_two_sum(sh, sl);
        DD { hi: h, lo: l }
    }
    /// self^n by binary powering (`sqr` and `*`), and the reciprocal for n < 0; self^0 is one
    pub fn powi(self, n: i32) -> DD {
        if n == 0 {
            return DD::ONE;
        }
        let k = n.unsigned_abs();
        if n < 0 && powi_overflows(self.hi, k) {
            // self^k overflows while self^n may be representable, below 2^-1022 and so with fewer bits: power the
            // reciprocal instead
            return self.recip().powu(k);
        }
        let s = self.powu(k);
        if n < 0 {
            DD::ONE / s
        } else {
            s
        }
    }
    /// self^k, k >= 1, by binary powering
    fn powu(self, mut k: u32) -> DD {
        if k == 1 {
            return self;
        }
        let mut r = self;
        let mut s = DD::ONE;
        while k > 0 {
            if k % 2 == 1 {
                s = s * r;
            }
            k /= 2;
            if k > 0 {
                r = r.sqr();
            }
        }
        s
    }
    #[inline(always)]
    pub fn mul_f(self, b: f64) -> DD {
        let (p, e) = two_prod(self.hi, b);
        let e = self.lo.mul_add(b, e);
        let (h, l) = quick_two_sum(p, e);
        DD { hi: h, lo: l }
    }
    /// times a power of two b (`is_pwr2`): both parts scaled, exact barring overflow and underflow, so `mul_f(b)`
    /// without its rounding steps, bit for bit except a zero lo, which takes the sign of lo b where `mul_f` gives +0;
    /// for computing in a variable rescaled by 2^k
    #[inline(always)]
    pub fn mul_pwr2(self, b: f64) -> DD {
        debug_assert!(is_pwr2(b), "mul_pwr2: {b} is not a power of two");
        DD {
            hi: self.hi * b,
            lo: self.lo * b,
        }
    }
    /// Scientific notation with `digits` significant digits, correctly rounded (half to even) from the exact value
    /// of hi + lo: "-1.2345e-05" style, at least two exponent digits.
    pub fn to_sci(self, digits: usize) -> String {
        QD::from_dd(self).to_sci(digits)
    }
    /// The decimal number s rounded to quad-double (`QD::parse`) and then to double-double; a value out of range (an
    /// infinite leading part, which `QD::to_dd` would give a NaN low part) is the infinity with a zero low part, and a
    /// zero keeps its sign.
    ///
    /// A message when `s` is not a decimal number.
    pub fn parse(s: &str) -> Result<DD, String> {
        QD::parse(s).map(|q| {
            if q.x[0].is_finite() && q.x[0] != 0.0 {
                q.to_dd()
            } else {
                DD { hi: q.x[0], lo: 0.0 }
            }
        })
    }
}

impl std::fmt::Display for DD {
    /// 33 significant digits, enough to read a double-double's 106 bits back, or the formatter's precision + 1
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.to_sci(f.precision().map(|p| p + 1).unwrap_or(33)))
    }
}

impl std::str::FromStr for DD {
    type Err = String;
    /// parse a decimal (`DD::parse`)
    fn from_str(s: &str) -> Result<DD, String> {
        DD::parse(s)
    }
}

#[cfg(feature = "f128")]
impl DD {
    /// hi = RN(x), lo = RN(x - hi): the greedy parts, to about 2^-106 relative (x - hi is exact in f128)
    #[inline(always)]
    pub fn from_f128(x: f128) -> DD {
        let hi = x as f64;
        if !hi.is_finite() {
            return DD::from_f64(hi);
        }
        DD {
            hi,
            lo: (x - hi as f128) as f64,
        }
    }
    /// correctly rounded (hi + lo is rounded once)
    #[inline(always)]
    pub fn to_f128(self) -> f128 {
        self.hi as f128 + self.lo as f128
    }
}

impl Add for DD {
    type Output = DD;
    #[inline(always)]
    fn add(self, b: DD) -> DD {
        let (s, e) = two_sum(self.hi, b.hi);
        let (t, f) = two_sum(self.lo, b.lo);
        let e = e + t;
        let (s, e) = quick_two_sum(s, e);
        let e = e + f;
        let (h, l) = quick_two_sum(s, e);
        DD { hi: h, lo: l }
    }
}

impl Neg for DD {
    type Output = DD;
    #[inline(always)]
    /// -hi, and -lo + 0, which is -lo except that a zero lo is +0: the low part of a negation never carries a
    /// negative zero (the canonical form; the value's sign of zero is hi's)
    fn neg(self) -> DD {
        DD {
            hi: -self.hi,
            lo: -self.lo + 0.0,
        }
    }
}

impl Sub for DD {
    type Output = DD;
    #[inline(always)]
    fn sub(self, b: DD) -> DD {
        self + (-b)
    }
}

impl Mul for DD {
    type Output = DD;
    #[inline(always)]
    fn mul(self, b: DD) -> DD {
        let (p, e) = two_prod(self.hi, b.hi);
        let e = self.hi.mul_add(b.lo, e);
        let e = self.lo.mul_add(b.hi, e);
        let (h, l) = quick_two_sum(p, e);
        DD { hi: h, lo: l }
    }
}

impl Div for DD {
    type Output = DD;
    /// Three quotients q1 + q2 + q3 by b.hi, the first two remainders exact up to terms of order u^3 |self|: within
    /// u^2 + O(u^3) (the rounding of the last part), tested to u^2 + 64 u^3, and about 0.5 u^2 on random operands.
    #[inline(always)]
    fn div(self, b: DD) -> DD {
        let q1 = self.hi / b.hi;
        // self - b q1 = (self.hi - b.hi q1) + (self.lo - b.lo q1), the first term exact by one fused multiply-add (the
        // remainder of a rounded quotient), the second by a two-product and two two-sums up to the low part's rounding
        let rho = (-b.hi).mul_add(q1, self.hi);
        let (ph, pl) = two_prod(b.lo, q1);
        let (s, se) = two_sum(self.lo, -ph);
        let (r1h, e1) = two_sum(rho, s);
        let r1l = (e1 + se) - pl;
        let q2 = r1h / b.hi;
        // r1h - b.hi q2 is exact in the same way
        let r2 = (-b.hi).mul_add(q2, r1h) + (-b.lo).mul_add(q2, r1l);
        let q3 = r2 / b.hi;
        let (h, l) = quick_two_sum(q1, q2);
        let (h, l) = quick_two_sum(h, l + q3);
        DD { hi: h, lo: l + 0.0 }
    }
}

/// Scalar sum-of-products accumulator, the twin of `dv::DDotAcc` (same algorithm, bitwise the same per lane): the sum
/// of the products' leading parts is kept as (s, e) by two-sums, and every error term goes into e.
#[derive(Clone, Copy, Debug, Default)]
pub struct DdAcc {
    pub s: f64,
    pub e: f64,
}

impl DdAcc {
    /// the empty sum
    pub fn zero() -> DdAcc {
        DdAcc::default()
    }
    /// self + a b
    #[inline(always)]
    pub fn add_prod(self, a: DD, b: DD) -> DdAcc {
        let (p, pe) = two_prod(a.hi, b.hi);
        let pe = a.hi.mul_add(b.lo, pe);
        let pe = a.lo.mul_add(b.hi, pe);
        // the control leaves out the products' error terms
        let pe = if crate::real::mutate::on(crate::real::mutate::DD_ACC_NO_ERRORS) {
            0.0
        } else {
            pe
        };
        let (s, t) = two_sum(self.s, p);
        DdAcc {
            s,
            e: self.e + (t + pe),
        }
    }
    /// self + a
    #[inline(always)]
    pub fn add(self, a: DD) -> DdAcc {
        let (s, t) = two_sum(self.s, a.hi);
        DdAcc {
            s,
            e: self.e + (t + a.lo),
        }
    }
    /// the sum as a double-double: a full two-sum, as s and e may be of comparable size after cancellation
    #[inline(always)]
    pub fn finish(self) -> DD {
        let (hi, lo) = two_sum(self.s, self.e);
        DD { hi, lo }
    }
}

#[cfg(test)]
mod tests {
    use super::{ilog2, pow2i, powi_overflows};
    use crate::exact::Dy;
    use crate::od::OD;

    /// the first e from -1074 to 1023 where f(e) differs from the product of doubles or halves that reaches 2^e
    fn pow2_mismatch(f: impl Fn(i32) -> f64) -> Option<i32> {
        let mut p = 1.0f64;
        for e in 0..=1023 {
            if f(e) != p {
                return Some(e);
            }
            p *= 2.0;
        }
        let mut p = 1.0f64;
        for e in (-1074..=0).rev() {
            if f(e) != p {
                return Some(e);
            }
            p *= 0.5;
        }
        None
    }

    /// pow2i against the products of halves and doubles that reach each exponent, every e from -1074 to 1023, and
    /// 2^1024 infinite; ilog2 of 2^e, of its negation and of the f64s below and above it, of f64::MAX and of a
    /// subnormal, and its values at zero, infinity and NaN. Controls: a pow2i without its subnormal branch fails the
    /// products below 2^-1022, and floor(log2 a), which rounds up just below a power of two, fails at f64::MAX.
    #[test]
    fn pow2i_and_ilog2_from_bits() {
        assert_eq!(pow2_mismatch(pow2i), None);
        assert_eq!(pow2i(1024), f64::INFINITY);
        assert_eq!(
            pow2_mismatch(|e| f64::from_bits(((e + 1023).max(0) as u64) << 52)),
            Some(-1023),
            "control: the pow2i without subnormals was not caught"
        );
        for e in -1074..=1023 {
            let x = pow2i(e);
            assert_eq!((ilog2(x), ilog2(-x)), (e, e));
            // above 2^-1074 the f64 below 2^e is in the binade below
            if e > -1074 {
                assert_eq!(ilog2(x.next_up()), e);
                assert_eq!(ilog2(x.next_down()), e - 1);
            }
        }
        assert_eq!(ilog2(f64::MAX), 1023);
        assert_eq!(ilog2(3.0 * pow2i(-1074)), -1073);
        assert_eq!((ilog2(0.0), ilog2(f64::INFINITY), ilog2(f64::NAN)), (-1075, 1023, 1023));
        let by_log2 = |a: f64| a.log2().floor() as i32;
        assert_ne!(by_log2(f64::MAX), 1023, "control: floor(log2 a) was not caught");
    }

    /// RN(RN(log2 |h|) k) > 1023, `DD::powi`'s test before, with log2 correctly rounded from octo-double (certified
    /// 2^-400 relative away from a rounding boundary)
    fn reference(h: f64, k: u32) -> bool {
        let l = OD::from_f64(h.abs()).ln() / OD::from_f64(2.0).ln();
        let d = Dy::sum(&l.x);
        let m = d.ldexp(-400);
        let (a, b) = (d.add(&m).to_f64(), d.sub(&m).to_f64());
        assert_eq!(a, b, "log2 {h:e} uncertified");
        a * k as f64 > 1023.0
    }

    /// h = 2^(1023/k) and 40 ulps either side, for k = 1..=3000 and a few larger, where the test changes answer, and
    /// 20000 values from 2^-63 to 2^65 of either sign with k up to 2^20
    fn cases() -> Vec<(f64, u32)> {
        let mut v = vec![];
        for k in (1..=3000u32).chain([4096, 10000, 65536, 1 << 20]) {
            let c = super::DD::from_f64(1023.0 * std::f64::consts::LN_2 / k as f64).exp().hi;
            v.extend((-40i64..=40).map(|j| (f64::from_bits((c.to_bits() as i64 + j) as u64), k)));
        }
        let mut s = 7u64;
        for _ in 0..20000 {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let h = f64::from_bits(0x3c00_0000_0000_0000 + (s >> 12) % (0x0800_0000_0000_0000));
            v.push((if s & 1 == 0 { h } else { -h }, 1 + (s >> 44) as u32 % (1 << 20)));
        }
        v
    }

    fn misses(f: impl Fn(f64, u32) -> bool) -> usize {
        cases().iter().filter(|&&(h, k)| f(h, k) != reference(h, k)).count()
    }

    /// the exponent bands and the crate's log2 give the correctly rounded rule on 263000 cases
    #[test]
    fn powi_overflows_is_the_rounded_rule() {
        assert_eq!(misses(powi_overflows), 0);
        assert!(!powi_overflows(f64::NAN, 3) && !powi_overflows(0.0, 3) && powi_overflows(f64::INFINITY, 3));
    }

    /// Control: the bands alone, deciding the band between them by e + 1, miss
    #[test]
    fn control_bands_alone_miss() {
        let bands = |h: f64, k: u32| (((h.to_bits() >> 52) & 0x7ff) as i64 - 1022) * k as i64 > 1023;
        assert!(misses(bands) > 1000);
    }
}
