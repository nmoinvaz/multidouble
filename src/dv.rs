//! 8 lanes of double-double: (hi, lo) as two `V8`. The algorithms are the QD library's accurate ("IEEE") add,
//! the FMA two-product multiply and the three-quotient divide, so every operation is accurate to a few units of
//! 2^-104 relative.
//!
//! `DDotAcc` accumulates a sum of double-double products as (s, e): each product is formed exactly to ~2^-104,
//! its leading part is added to s with an error-free two-sum and all error terms go into e (Ogita-Rump-Oishi
//! Sum2 style). The result carries ~2^-104 relative to the sum of |terms|, at half the cost of chained DD adds.
use crate::dd::{pow2i, DD};
use crate::simd::Simd;
use crate::v8::{Divisor, V8};
use std::ops::{Add, Div, Mul, Neg, Sub};

#[derive(Clone, Copy, Debug)]
pub struct DV<S: Simd> {
    pub hi: V8<S>,
    pub lo: V8<S>,
}

#[inline(always)]
pub fn two_sum<S: Simd>(a: V8<S>, b: V8<S>) -> (V8<S>, V8<S>) {
    let s = a.add(b);
    let bb = s.sub(a);
    (s, a.sub(s.sub(bb)).add(b.sub(bb)))
}

#[inline(always)]
pub fn quick_two_sum<S: Simd>(a: V8<S>, b: V8<S>) -> (V8<S>, V8<S>) {
    let s = a.add(b);
    (s, b.sub(s.sub(a)))
}

#[inline(always)]
pub fn two_prod<S: Simd>(a: V8<S>, b: V8<S>) -> (V8<S>, V8<S>) {
    let p = a.mul(b);
    (p, a.fms(b, p))
}

impl<S: Simd> DV<S> {
    #[inline(always)]
    pub fn zero() -> Self {
        DV {
            hi: V8::zero(),
            lo: V8::zero(),
        }
    }
    #[inline(always)]
    pub fn splat(x: DD) -> Self {
        DV {
            hi: V8::splat(x.hi),
            lo: V8::splat(x.lo),
        }
    }
    #[inline(always)]
    pub fn splat_f(x: f64) -> Self {
        DV {
            hi: V8::splat(x),
            lo: V8::zero(),
        }
    }
    /// from the hi and lo arrays (8 values each), the parts as they are: |lo| at most ulp(hi)/2, as the arithmetic
    /// returns them (`DD::new` takes them in either order)
    #[inline(always)]
    pub fn load(hi: &[f64], lo: &[f64]) -> Self {
        DV {
            hi: V8::load(hi),
            lo: V8::load(lo),
        }
    }
    #[inline(always)]
    pub fn store(self, hi: &mut [f64], lo: &mut [f64]) {
        self.hi.store(hi);
        self.lo.store(lo);
    }
    #[inline(always)]
    pub fn lane(self, j: usize) -> DD {
        DD {
            hi: self.hi.to_array()[j],
            lo: self.lo.to_array()[j],
        }
    }
    #[inline(always)]
    pub fn bcast(self, j: usize) -> Self {
        DV {
            hi: self.hi.bcast(j),
            lo: self.lo.bcast(j),
        }
    }
    /// times an exact f64 vector
    #[inline(always)]
    pub fn mul_v(self, b: V8<S>) -> Self {
        let (p, e) = two_prod(self.hi, b);
        let e = self.lo.fma(b, e);
        let (h, l) = quick_two_sum(p, e);
        DV { hi: h, lo: l }
    }
    #[inline(always)]
    pub fn mul_f(self, b: f64) -> Self {
        self.mul_v(V8::splat(b))
    }
    /// times a power of two b, as `DD::mul_pwr2`: both parts scaled, exact barring overflow and underflow
    #[inline(always)]
    pub fn mul_pwr2(self, b: f64) -> Self {
        debug_assert!(crate::dd::is_pwr2(b), "mul_pwr2: {b} is not a power of two");
        let c = V8::splat(b);
        DV {
            hi: self.hi.mul(c),
            lo: self.lo.mul(c),
        }
    }
    #[inline(always)]
    pub fn add_v(self, b: V8<S>) -> Self {
        let (s, e) = two_sum(self.hi, b);
        let e = e.add(self.lo);
        let (h, l) = quick_two_sum(s, e);
        DV { hi: h, lo: l }
    }
    #[inline(always)]
    pub fn abs_hi(self) -> V8<S> {
        self.hi.abs()
    }
    /// `DD::fast_div` on all lanes (two divisions, within 15 u^2 + 56 u^3), bitwise the same per lane
    #[inline(always)]
    pub fn fast_div(self, b: Self) -> Self {
        let th = self.hi.div(b.hi);
        let (ch, cl1) = two_prod(b.hi, th);
        let (h, tl1) = quick_two_sum(ch, b.lo.mul(th));
        let (rh, rl) = quick_two_sum(h, tl1.add(cl1));
        let d = self.hi.sub(rh).add(self.lo.sub(rl));
        let (h, l) = quick_two_sum(th, d.div(b.hi));
        DV {
            hi: h,
            lo: l.add(V8::zero()),
        }
    }
    /// self / b for r = b.hi.divisor(), bitwise the same as `/`. Its three quotients by b.hi go through r, so
    /// several divisions by one b share it (on AVX-512 its reciprocal).
    #[inline(always)]
    pub fn div_by(self, b: Self, r: Divisor<S>) -> Self {
        self.div_with(b, |x| x.div_by(r))
    }
    /// `DD`'s `/` on all lanes, bitwise the same per lane, with q(x) = x / b.hi
    #[inline(always)]
    fn div_with(self, b: Self, q: impl Fn(V8<S>) -> V8<S>) -> Self {
        let q1 = q(self.hi);
        let rho = b.hi.neg().fma(q1, self.hi);
        let (ph, pl) = two_prod(b.lo, q1);
        let (s, se) = two_sum(self.lo, ph.neg());
        let (r1h, e1) = two_sum(rho, s);
        let r1l = e1.add(se).sub(pl);
        let q2 = q(r1h);
        let r2 = b.hi.neg().fma(q2, r1h).add(b.lo.neg().fma(q2, r1l));
        let q3 = q(r2);
        let (h, l) = quick_two_sum(q1, q2);
        let (h, l) = quick_two_sum(h, l.add(q3));
        DV {
            hi: h,
            lo: l.add(V8::zero()),
        }
    }
    /// The square root on every lane, each lane bitwise `DD::sqrt` of its value: a zero, negative, infinite or NaN hi
    /// gives hi's root with lo = 0, and a hi below 2^-968 is scaled by 2^972 before the root and by 2^-486 after.
    #[inline]
    pub fn sqrt(self) -> Self {
        S::vectorize(
            #[inline(always)]
            || {
                let zero = V8::zero();
                let one = V8::splat(1.0);
                let regular = self.hi.gt(zero).and(self.hi.ne(V8::splat(f64::INFINITY)));
                // DD::sqrt's bound of the theorem's condition, 2^-968, and its exact scalings
                let small = V8::splat(f64::from_bits((1023 - 968) << 52)).gt(self.hi);
                let up = small.sel(V8::splat(pow2i(972)), one);
                let down = small.sel(V8::splat(pow2i(-486)), one);
                let (hi, lo) = (self.hi.mul(up), self.lo.mul(up));
                let sh = hi.sqrt();
                // exact: the remainder of a correctly rounded square root, by one fused multiply-add
                let rho1 = sh.neg().fma(sh, hi);
                let sl = lo.add(rho1).div(sh.add(sh));
                let (h, l) = quick_two_sum(sh, sl);
                DV {
                    hi: regular.sel(h.mul(down), self.hi.sqrt()),
                    lo: regular.sel(l.mul(down), zero),
                }
            },
        )
    }
}

impl<S: Simd> Add for DV<S> {
    type Output = Self;
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        let (s, e) = two_sum(self.hi, b.hi);
        let (t, f) = two_sum(self.lo, b.lo);
        let e = e.add(t);
        let (s, e) = quick_two_sum(s, e);
        let e = e.add(f);
        let (h, l) = quick_two_sum(s, e);
        DV { hi: h, lo: l }
    }
}

impl<S: Simd> Neg for DV<S> {
    type Output = Self;
    #[inline(always)]
    /// as DD's: the sign bit of hi flipped, lo as -lo + 0 (a zero lo is +0)
    fn neg(self) -> Self {
        DV {
            hi: self.hi.neg(),
            lo: self.lo.neg().add(V8::zero()),
        }
    }
}

impl<S: Simd> Sub for DV<S> {
    type Output = Self;
    #[inline(always)]
    fn sub(self, b: Self) -> Self {
        self + (-b)
    }
}

impl<S: Simd> Mul for DV<S> {
    type Output = Self;
    #[inline(always)]
    fn mul(self, b: Self) -> Self {
        let (p, e) = two_prod(self.hi, b.hi);
        let e = self.hi.fma(b.lo, e);
        let e = self.lo.fma(b.hi, e);
        let (h, l) = quick_two_sum(p, e);
        DV { hi: h, lo: l }
    }
}

impl<S: Simd> Div for DV<S> {
    type Output = Self;
    #[inline(always)]
    fn div(self, b: Self) -> Self {
        self.div_with(b, |x| x.div(b.hi))
    }
}

/// Accumulator for sums of double-double products (see the module doc).
#[derive(Clone, Copy, Debug)]
pub struct DDotAcc<S: Simd> {
    pub s: V8<S>,
    pub e: V8<S>,
}

impl<S: Simd> DDotAcc<S> {
    #[inline(always)]
    pub fn zero() -> Self {
        DDotAcc {
            s: V8::zero(),
            e: V8::zero(),
        }
    }
    /// self + a * b
    #[inline(always)]
    pub fn add_prod(self, a: DV<S>, b: DV<S>) -> Self {
        let (p, pe) = two_prod(a.hi, b.hi);
        let pe = a.hi.fma(b.lo, pe);
        let pe = a.lo.fma(b.hi, pe);
        let (s, t) = two_sum(self.s, p);
        DDotAcc {
            s,
            e: self.e.add(t.add(pe)),
        }
    }
    /// self + a
    #[inline(always)]
    pub fn add(self, a: DV<S>) -> Self {
        let (s, t) = two_sum(self.s, a.hi);
        DDotAcc {
            s,
            e: self.e.add(t.add(a.lo)),
        }
    }
    #[inline(always)]
    pub fn finish(self) -> DV<S> {
        // s and e may be of comparable size after cancellation: a full two-sum, not the quick one
        let (h, l) = two_sum(self.s, self.e);
        DV { hi: h, lo: l }
    }
}
