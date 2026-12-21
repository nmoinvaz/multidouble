//! Octo-double value and tangent.

use super::{dd_param, mutate, Lane, Tangents};
use crate::dd::DD;
use crate::dv::DV;
use crate::ov::{ODotAcc, OV};
use crate::qv::QV;
use crate::simd::Simd;
use std::ops::{Add, Div, Mul, Neg, Sub};
/// Forward-mode dual number over octo-double lanes: value `v` and one tangent `d`, both `OV`, as `Qu` is over
/// quad-double. The value runs the operations of `OV` as a `Lane`, bitwise, and the tangent their derivatives in
/// octo-double; one evaluation with a unit tangent on one unknown gives one Jacobian column to octo-double accuracy.
/// As for `OV`, the trait passes constants and inputs as double-double (they enter exactly), and `val`, `tan` round
/// back to double-double, `coef_qd` to quad-double. An octo-double input is built from its parts, `Ou { v, d }`
/// (`crate::field::Fl::from_vt_od` for a field), and read back from `v` and `d`, or `coef_od(0)` and `coef_od(1)`.
/// `VAL_OD` is set and `VAL_QD` is not: a solve with a double-double LU is refined for these lanes with the residual
/// in octo-double (`crate::field::FieldSolve::solve_lanes_refine_t`), with about twice the steps of `Qu`.
#[derive(Clone, Copy, Debug)]
pub struct Ou<S: Simd> {
    /// the value
    pub v: OV<S>,
    /// the tangent
    pub d: OV<S>,
}

impl<S: Simd> Add for Ou<S> {
    type Output = Self;
    /// value and tangent added
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn add(self, o: Ou<S>) -> Ou<S> {
        Ou {
            v: self.v + o.v,
            d: self.d + o.d,
        }
    }
}
impl<S: Simd> Sub for Ou<S> {
    type Output = Self;
    /// value and tangent subtracted
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sub(self, o: Ou<S>) -> Ou<S> {
        Ou {
            v: self.v - o.v,
            d: self.d - o.d,
        }
    }
}
impl<S: Simd> Neg for Ou<S> {
    type Output = Self;
    /// value and tangent negated
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> Ou<S> {
        Ou { v: -self.v, d: -self.d }
    }
}
impl<S: Simd> Mul for Ou<S> {
    type Output = Self;
    /// the product, its tangent v o.d + d o.v through the dot accumulator (feature `mutate`:
    /// `mutate::OU_TAN` drops the term d o.v)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul(self, o: Ou<S>) -> Ou<S> {
        let mut d = ODotAcc::zero();
        d.add_prod_mut(&self.v, &o.d);
        if !mutate::on(mutate::OU_TAN) {
            d.add_prod_mut(&self.d, &o.v);
        }
        Ou {
            v: self.v * o.v,
            d: d.finish(),
        }
    }
}
impl<S: Simd> Div for Ou<S> {
    type Output = Self;
    /// the quotient q = v / o.v, its tangent (d - q o.d) / o.v
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn div(self, o: Ou<S>) -> Ou<S> {
        let q = self.v / o.v;
        Ou {
            v: q,
            d: (self.d - q * o.d) / o.v,
        }
    }
}

impl<S: Simd> Lane for Ou<S> {
    /// the root s of the value, the tangent d / (2 s)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        let s = self.v.sqrt();
        Ou {
            v: s,
            d: self.d / s.mul_pwr2(2.0),
        }
    }
    /// the exponential y of the value, the tangent d y
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Ou { v: y, d: self.d * y }
    }
    /// the logarithm of the value, the tangent d / v
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        Ou {
            v: self.v.ln(),
            d: self.d / self.v,
        }
    }
    /// the power y of the value, the tangent d p y / (q v)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn powr(self, p: i32, q: u32) -> Self {
        let y = self.v.powr(p, q);
        // (y / v) (p / q), so that no product overflows where the factor does not
        let c = (y / self.v) * OV::splat(crate::od::OD::from_ratio(p as i64, q as u64));
        Ou { v: y, d: self.d * c }
    }
    const BLOCK_MIN: usize = 16;
    fn block_mul(x: &[Self], y: &[Self], acc: &mut [Self::Acc]) {
        crate::series::block_mul_dual::<S, OV<S>, Self>(x, y, acc, |u| u.split())
    }
    fn block_mul_kept(
        x: &[Self],
        y: &[Self],
        acc: &mut [Self::Acc],
        kept: &mut crate::series::Kept,
        fixed: crate::series::Fixed,
    ) {
        crate::series::block_mul_dual_kept::<S, OV<S>, Self>(x, y, acc, |u| u.split(), kept, fixed)
    }
    type S = S;
    type Acc = (ODotAcc<S>, ODotAcc<S>);
    dd_param!();
    const TANGENT: bool = true;
    const VAL_OD: bool = true;
    /// zero value and tangent
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        Ou {
            v: OV::zero(),
            d: OV::zero(),
        }
    }
    /// the constant c, exactly, with a zero tangent
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<S>) -> Self {
        Ou {
            v: OV::from_dv(c),
            d: OV::zero(),
        }
    }
    /// value and tangent times the constant c
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<S>) -> Self {
        Ou {
            v: self.v.mul_dv(c),
            d: self.d.mul_dv(c),
        }
    }
    /// value and tangent times an exact f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        Ou {
            v: self.v.mul_f(s),
            d: self.d.mul_f(s),
        }
    }
    /// value and tangent times a power of two, exactly
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        Ou {
            v: self.v.mul_pwr2(s),
            d: self.d.mul_pwr2(s),
        }
    }
    /// the value plus the constant c
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<S>) -> Self {
        Ou {
            v: self.v.add_dv(c),
            d: self.d,
        }
    }
    /// all 8 lanes of value and tangent = lane j
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        Ou {
            v: self.v.bcast(j),
            d: self.d.bcast(j),
        }
    }
    /// the value rounded to double-double
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn val(self) -> DV<S> {
        self.v.to_dv()
    }
    /// the tangent rounded to double-double
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan(self) -> DV<S> {
        self.d.to_dv()
    }
    /// value v and tangent t, exactly
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt(v: DV<S>, t: DV<S>) -> Self {
        Ou {
            v: OV::from_dv(v),
            d: OV::from_dv(t),
        }
    }
    /// the empty sums of the value and of the tangent
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> Self::Acc {
        (ODotAcc::zero(), ODotAcc::zero())
    }
    /// a + x y: the value's product and the tangent's two
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: Self::Acc, x: Self, y: Self) -> Self::Acc {
        let mut a = a;
        Self::acc_mut(&mut a, &x, &y);
        a
    }
    /// `acc` in place (`ODotAcc::add_prod_mut`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_mut(a: &mut Self::Acc, x: &Self, y: &Self) {
        a.0.add_prod_mut(&x.v, &y.v);
        a.1.add_prod_mut(&x.v, &y.d);
        a.1.add_prod_mut(&x.d, &y.v);
    }
    /// a + x c, c a constant lane vector
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc(a: Self::Acc, x: Self, c: DV<S>) -> Self::Acc {
        let mut a = a;
        a.0.add_prod_dv_mut(&x.v, &c);
        a.1.add_prod_dv_mut(&x.d, &c);
        a
    }
    /// a + x
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc1(a: Self::Acc, x: Self) -> Self::Acc {
        (a.0.add(x.v), a.1.add(x.d))
    }
    /// the sums of the value and of the tangent
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin(a: Self::Acc) -> Self {
        Ou {
            v: a.0.finish(),
            d: a.1.finish(),
        }
    }
    /// the value (k = 0) and tangent (k = 1) rounded to quad-double, zero past them
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef_qd(self, k: usize) -> QV<S> {
        self.coef_od(k).to_qv()
    }
    /// the octo-double value (k = 0) and tangent (k = 1), zero past them
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef_od(self, k: usize) -> OV<S> {
        match k {
            0 => self.v,
            1 => self.d,
            _ => OV::zero(),
        }
    }
}

/// Forward-mode dual number over octo-double lanes with N tangents: value `v` and tangents `d`, all `OV`, so that one
/// evaluation with a unit tangent on each of N unknowns gives N Jacobian columns, the value's operations done once
/// for all of them. Each tangent runs `Ou`'s operations on its own (`Ou`'s product, quotient and dot accumulators,
/// in the same order, and its squares `Lane::block_mul` of the relaxed products, from the same side `BLOCK_MIN`), so
/// tangent k is bit for bit the tangent of an `Ou` evaluation seeded as tangent k, and the value bit for bit its
/// value. Constants and inputs enter as double-double as for `Ou`; the octo-double value and tangents are built and
/// read through `Tangents`.
#[derive(Clone, Copy, Debug)]
pub struct Oun<S: Simd, const N: usize> {
    /// the value
    pub v: OV<S>,
    /// the tangents
    pub d: [OV<S>; N],
}

impl<S: Simd, const N: usize> Add for Oun<S, N> {
    type Output = Self;
    /// value and tangents added
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn add(self, o: Self) -> Self {
        Oun {
            v: self.v + o.v,
            d: std::array::from_fn(|k| self.d[k] + o.d[k]),
        }
    }
}
impl<S: Simd, const N: usize> Sub for Oun<S, N> {
    type Output = Self;
    /// value and tangents subtracted
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sub(self, o: Self) -> Self {
        Oun {
            v: self.v - o.v,
            d: std::array::from_fn(|k| self.d[k] - o.d[k]),
        }
    }
}
impl<S: Simd, const N: usize> Neg for Oun<S, N> {
    type Output = Self;
    /// value and tangents negated
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> Self {
        Oun {
            v: -self.v,
            d: crate::dual::map_t(&self.d, |x| -x),
        }
    }
}
impl<S: Simd, const N: usize> Mul for Oun<S, N> {
    type Output = Self;
    /// the product, each tangent v o.d + d o.v through the dot accumulator as `Ou`'s (feature `mutate`:
    /// `mutate::OU_TAN` drops the term d o.v)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul(self, o: Self) -> Self {
        let d = std::array::from_fn(|k| {
            let mut a = ODotAcc::zero();
            a.add_prod_mut(&self.v, &o.d[k]);
            if !mutate::on(mutate::OU_TAN) {
                a.add_prod_mut(&self.d[k], &o.v);
            }
            a.finish()
        });
        Oun { v: self.v * o.v, d }
    }
}
impl<S: Simd, const N: usize> Div for Oun<S, N> {
    type Output = Self;
    /// the quotient q = v / o.v, each tangent (d - q o.d) / o.v (the quotient rule, whose - and * the lint flags)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    #[allow(clippy::suspicious_arithmetic_impl)]
    fn div(self, o: Self) -> Self {
        let q = self.v / o.v;
        Oun {
            v: q,
            d: std::array::from_fn(|k| (self.d[k] - q * o.d[k]) / o.v),
        }
    }
}

impl<S: Simd, const N: usize> Lane for Oun<S, N> {
    /// the root s of the value, each tangent d / (2 s), as `Ou`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        let s = self.v.sqrt();
        let s2 = s.mul_pwr2(2.0);
        let r = s2.c[0].divisor();
        Oun {
            v: s,
            d: crate::dual::map_t(&self.d, |d| d.div_by(s2, r)),
        }
    }
    /// the exponential y of the value, each tangent d y, as `Ou`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Oun {
            v: y,
            d: crate::dual::map_t(&self.d, |d| d * y),
        }
    }
    /// the logarithm of the value, each tangent d / v, as `Ou`'s, the quotients sharing v's divisor
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        let r = self.v.c[0].divisor();
        Oun {
            v: self.v.ln(),
            d: crate::dual::map_t(&self.d, |d| d.div_by(self.v, r)),
        }
    }
    /// the power y of the value, each tangent d p y / (q v), as `Ou`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn powr(self, p: i32, q: u32) -> Self {
        let y = self.v.powr(p, q);
        // (y / v) (p / q), so that no product overflows where the factor does not
        let c = (y / self.v) * OV::splat(crate::od::OD::from_ratio(p as i64, q as u64));
        Oun {
            v: y,
            d: crate::dual::map_t(&self.d, |d| d * c),
        }
    }
    const BLOCK_MIN: usize = 16;
    /// the squares of the relaxed products: the value's and each tangent's two by `crate::series::mullow`, as `Ou`'s
    fn block_mul(x: &[Self], y: &[Self], acc: &mut [Self::Acc]) {
        crate::series::block_mul_dual_n::<S, OV<S>, Self, N>(x, y, acc, |u| (u.v, u.d))
    }
    fn block_mul_kept(
        x: &[Self],
        y: &[Self],
        acc: &mut [Self::Acc],
        kept: &mut crate::series::Kept,
        fixed: crate::series::Fixed,
    ) {
        crate::series::block_mul_dual_n_kept::<S, OV<S>, Self, N>(x, y, acc, |u| (u.v, u.d), kept, fixed)
    }
    type S = S;
    type Acc = (ODotAcc<S>, [ODotAcc<S>; N]);
    dd_param!();
    const TANGENT: bool = true;
    const VAL_OD: bool = true;
    const NTD: usize = N;
    /// zero value and tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        Oun {
            v: OV::zero(),
            d: [OV::zero(); N],
        }
    }
    /// the constant c, exactly, with zero tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<S>) -> Self {
        Oun {
            v: OV::from_dv(c),
            d: [OV::zero(); N],
        }
    }
    /// value and tangents times the constant c
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<S>) -> Self {
        Oun {
            v: self.v.mul_dv(c),
            d: crate::dual::map_t(&self.d, |x| x.mul_dv(c)),
        }
    }
    /// value and tangents times an exact f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        Oun {
            v: self.v.mul_f(s),
            d: crate::dual::map_t(&self.d, |x| x.mul_f(s)),
        }
    }
    /// value and tangents times a power of two, exactly
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        Oun {
            v: self.v.mul_pwr2(s),
            d: crate::dual::map_t(&self.d, |x| x.mul_pwr2(s)),
        }
    }
    /// the value plus the constant c
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<S>) -> Self {
        Oun {
            v: self.v.add_dv(c),
            d: self.d,
        }
    }
    /// all 8 lanes of value and tangents = lane j
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        Oun {
            v: self.v.bcast(j),
            d: crate::dual::map_t(&self.d, |x| x.bcast(j)),
        }
    }
    /// the value rounded to double-double
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn val(self) -> DV<S> {
        self.v.to_dv()
    }
    /// the first tangent rounded to double-double
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan(self) -> DV<S> {
        self.tan_k(0)
    }
    /// tangent k rounded to double-double
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan_k(self, k: usize) -> DV<S> {
        if k < N {
            self.d[k].to_dv()
        } else {
            DV::zero()
        }
    }
    /// value v and first tangent t, exactly, the other tangents zero
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt(v: DV<S>, t: DV<S>) -> Self {
        let mut x = Self::cst(v);
        if N > 0 {
            x.d[0] = OV::from_dv(t);
        }
        x
    }
    /// value v and tangents t, exactly (zero past t)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt_n(v: DV<S>, t: &[DV<S>]) -> Self {
        Oun {
            v: OV::from_dv(v),
            d: std::array::from_fn(|k| t.get(k).map_or_else(OV::zero, |&x| OV::from_dv(x))),
        }
    }
    /// the empty sums of the value and of the tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> Self::Acc {
        (ODotAcc::zero(), [ODotAcc::zero(); N])
    }
    /// a + x y: the value's product and each tangent's two, as `Ou`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: Self::Acc, x: Self, y: Self) -> Self::Acc {
        let mut a = a;
        Self::acc_mut(&mut a, &x, &y);
        a
    }
    /// `acc` in place
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_mut(a: &mut Self::Acc, x: &Self, y: &Self) {
        a.0.add_prod_mut(&x.v, &y.v);
        for k in 0..N {
            a.1[k].add_prod_mut(&x.v, &y.d[k]);
            a.1[k].add_prod_mut(&x.d[k], &y.v);
        }
    }
    /// a + x c, c a constant lane vector
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc(a: Self::Acc, x: Self, c: DV<S>) -> Self::Acc {
        let mut a = a;
        a.0.add_prod_dv_mut(&x.v, &c);
        for k in 0..N {
            a.1[k].add_prod_dv_mut(&x.d[k], &c);
        }
        a
    }
    /// a + x
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc1(a: Self::Acc, x: Self) -> Self::Acc {
        (a.0.add(x.v), std::array::from_fn(|k| a.1[k].add(x.d[k])))
    }
    /// the sums of the value and of the tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin(a: Self::Acc) -> Self {
        Oun {
            v: a.0.finish(),
            d: crate::dual::map_fin(&a.1, OV::zero(), |x| x.finish()),
        }
    }
    /// the value (k = 0) and tangent k - 1 (k = 1..=N) rounded to quad-double, zero past them
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef_qd(self, k: usize) -> QV<S> {
        self.coef_od(k).to_qv()
    }
    /// the octo-double value (k = 0) and tangent k - 1 (k = 1..=N), zero past them
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef_od(self, k: usize) -> OV<S> {
        match k {
            0 => self.v,
            k if k <= N => self.d[k - 1],
            _ => OV::zero(),
        }
    }
}

impl<S: Simd> Tangents for Ou<S> {
    type V = OV<S>;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_tangents(v: OV<S>, t: &[OV<S>]) -> Self {
        Ou {
            v,
            d: t.first().copied().unwrap_or_else(OV::zero),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn value(&self) -> OV<S> {
        self.v
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tangent(&self, k: usize) -> OV<S> {
        debug_assert_eq!(k, 0, "Ou has one tangent");
        self.d
    }
}

impl<S: Simd, const N: usize> Tangents for Oun<S, N> {
    type V = OV<S>;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_tangents(v: OV<S>, t: &[OV<S>]) -> Self {
        Oun {
            v,
            d: std::array::from_fn(|k| t.get(k).copied().unwrap_or_else(OV::zero)),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn value(&self) -> OV<S> {
        self.v
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tangent(&self, k: usize) -> OV<S> {
        self.d[k]
    }
}
