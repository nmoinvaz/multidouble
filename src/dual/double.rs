//! Double-double lanes: `DV` itself, value and tangent (`Du`), N tangents (`Dun`), and a complex tangent (`Dc`).

use super::{dd_param, Lane, Tangents};
use crate::dd::DD;
use crate::dv::{DDotAcc, DV};
use crate::simd::Simd;
use std::ops::{Add, Div, Mul, Neg, Sub};
impl<S: Simd> Lane for DV<S> {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        DV::sqrt(self)
    }
    fn exp(self) -> Self {
        DV::exp(self)
    }
    fn ln(self) -> Self {
        DV::ln(self)
    }
    fn powr(self, p: i32, q: u32) -> Self {
        DV::powr(self, p, q)
    }
    const BLOCK_MIN: usize = 512;
    fn block_mul(x: &[Self], y: &[Self], acc: &mut [Self::Acc]) {
        crate::series::block_mul_expansion(x, y, acc)
    }
    fn block_mul_kept(
        x: &[Self],
        y: &[Self],
        acc: &mut [Self::Acc],
        kept: &mut crate::series::Kept,
        fixed: crate::series::Fixed,
    ) {
        crate::series::block_mul_expansion_kept(x, y, acc, kept, fixed)
    }
    type S = S;
    type Acc = DDotAcc<S>;
    dd_param!();
    const TANGENT: bool = false;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        DV::zero()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<S>) -> Self {
        c
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<S>) -> Self {
        self * c
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        self.mul_f(s)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        DV::mul_pwr2(self, s)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<S>) -> Self {
        self + c
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        DV::bcast(self, j)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn val(self) -> DV<S> {
        self
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan(self) -> DV<S> {
        DV::zero()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt(v: DV<S>, _t: DV<S>) -> Self {
        v
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> DDotAcc<S> {
        DDotAcc::zero()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: DDotAcc<S>, x: Self, y: Self) -> DDotAcc<S> {
        a.add_prod(x, y)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc(a: DDotAcc<S>, x: Self, c: DV<S>) -> DDotAcc<S> {
        a.add_prod(x, c)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc1(a: DDotAcc<S>, x: Self) -> DDotAcc<S> {
        a.add(x)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin(a: DDotAcc<S>) -> Self {
        a.finish()
    }
}

/// Forward-mode dual number over double-double lanes.
#[derive(Clone, Copy, Debug)]
pub struct Du<S: Simd> {
    pub v: DV<S>,
    pub d: DV<S>,
}

impl<S: Simd> Add for Du<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn add(self, o: Du<S>) -> Du<S> {
        Du {
            v: self.v + o.v,
            d: self.d + o.d,
        }
    }
}
impl<S: Simd> Sub for Du<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sub(self, o: Du<S>) -> Du<S> {
        Du {
            v: self.v - o.v,
            d: self.d - o.d,
        }
    }
}
impl<S: Simd> Neg for Du<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> Du<S> {
        Du { v: -self.v, d: -self.d }
    }
}
impl<S: Simd> Mul for Du<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul(self, o: Du<S>) -> Du<S> {
        let d = DDotAcc::zero().add_prod(self.v, o.d).add_prod(self.d, o.v).finish();
        Du { v: self.v * o.v, d }
    }
}
impl<S: Simd> Div for Du<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn div(self, o: Du<S>) -> Du<S> {
        let q = self.v / o.v;
        Du {
            v: q,
            d: (self.d - q * o.d) / o.v,
        }
    }
}

impl<S: Simd> Lane for Du<S> {
    /// the root s of the value, the tangent d / (2 s)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        let s = self.v.sqrt();
        Du {
            v: s,
            d: self.d / s.mul_pwr2(2.0),
        }
    }
    /// the exponential y of the value, the tangent d y
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Du { v: y, d: self.d * y }
    }
    /// the logarithm of the value, the tangent d / v
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        Du {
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
        let c = (y / self.v) * DV::splat(DD::from_ratio(p as i64, q as u64));
        Du { v: y, d: self.d * c }
    }
    const BLOCK_MIN: usize = 512;
    fn block_mul(x: &[Self], y: &[Self], acc: &mut [Self::Acc]) {
        crate::series::block_mul_dual::<S, DV<S>, Self>(x, y, acc, |u| u.split())
    }
    fn block_mul_kept(
        x: &[Self],
        y: &[Self],
        acc: &mut [Self::Acc],
        kept: &mut crate::series::Kept,
        fixed: crate::series::Fixed,
    ) {
        crate::series::block_mul_dual_kept::<S, DV<S>, Self>(x, y, acc, |u| u.split(), kept, fixed)
    }
    type S = S;
    type Acc = (DDotAcc<S>, DDotAcc<S>);
    dd_param!();
    const TANGENT: bool = true;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        Du {
            v: DV::zero(),
            d: DV::zero(),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<S>) -> Self {
        Du { v: c, d: DV::zero() }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<S>) -> Self {
        Du {
            v: self.v * c,
            d: self.d * c,
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        Du {
            v: self.v.mul_f(s),
            d: self.d.mul_f(s),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        Du {
            v: self.v.mul_pwr2(s),
            d: self.d.mul_pwr2(s),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<S>) -> Self {
        Du {
            v: self.v + c,
            d: self.d,
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        Du {
            v: self.v.bcast(j),
            d: self.d.bcast(j),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn val(self) -> DV<S> {
        self.v
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan(self) -> DV<S> {
        self.d
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt(v: DV<S>, t: DV<S>) -> Self {
        Du { v, d: t }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> Self::Acc {
        (DDotAcc::zero(), DDotAcc::zero())
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: Self::Acc, x: Self, y: Self) -> Self::Acc {
        (a.0.add_prod(x.v, y.v), a.1.add_prod(x.v, y.d).add_prod(x.d, y.v))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc(a: Self::Acc, x: Self, c: DV<S>) -> Self::Acc {
        (a.0.add_prod(x.v, c), a.1.add_prod(x.d, c))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc1(a: Self::Acc, x: Self) -> Self::Acc {
        (a.0.add(x.v), a.1.add(x.d))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin(a: Self::Acc) -> Self {
        Du {
            v: a.0.finish(),
            d: a.1.finish(),
        }
    }
}

/// Forward-mode dual number over double-double lanes with N tangents: value `v` and tangents `d`, all `DV`, so
/// that one evaluation with a unit tangent on each of N unknowns gives N Jacobian columns, the value's operations
/// done once for all of them. Each tangent runs `Du`'s operations on its own (`Du`'s product, quotient, root and dot
/// accumulators, in the same order, and its squares `Lane::block_mul` of the relaxed products, from the same side
/// `BLOCK_MIN`), so tangent k is bit for bit the tangent of a `Du` evaluation seeded as tangent k, and the value bit
/// for bit its value. A series of N + 1 double-double coefficients per order holds the evaluation's sums, against 2 N
/// for N `Du` evaluations.
#[derive(Clone, Copy, Debug)]
pub struct Dun<S: Simd, const N: usize> {
    /// the value
    pub v: DV<S>,
    /// the tangents
    pub d: [DV<S>; N],
}

impl<S: Simd, const N: usize> Add for Dun<S, N> {
    type Output = Self;
    /// value and tangents added
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn add(self, o: Self) -> Self {
        Dun {
            v: self.v + o.v,
            d: std::array::from_fn(|k| self.d[k] + o.d[k]),
        }
    }
}
impl<S: Simd, const N: usize> Sub for Dun<S, N> {
    type Output = Self;
    /// value and tangents subtracted
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sub(self, o: Self) -> Self {
        Dun {
            v: self.v - o.v,
            d: std::array::from_fn(|k| self.d[k] - o.d[k]),
        }
    }
}
impl<S: Simd, const N: usize> Neg for Dun<S, N> {
    type Output = Self;
    /// value and tangents negated
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> Self {
        Dun {
            v: -self.v,
            d: crate::dual::map_t(&self.d, |x| -x),
        }
    }
}
impl<S: Simd, const N: usize> Mul for Dun<S, N> {
    type Output = Self;
    /// the product, each tangent v o.d + d o.v through the dot accumulator as `Du`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul(self, o: Self) -> Self {
        let d = std::array::from_fn(|k| {
            DDotAcc::zero()
                .add_prod(self.v, o.d[k])
                .add_prod(self.d[k], o.v)
                .finish()
        });
        Dun { v: self.v * o.v, d }
    }
}
impl<S: Simd, const N: usize> Div for Dun<S, N> {
    type Output = Self;
    /// the quotient q = v / o.v, each tangent (d - q o.d) / o.v (the quotient rule, whose - and * the lint flags)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    #[allow(clippy::suspicious_arithmetic_impl)]
    fn div(self, o: Self) -> Self {
        let q = self.v / o.v;
        Dun {
            v: q,
            d: std::array::from_fn(|k| (self.d[k] - q * o.d[k]) / o.v),
        }
    }
}

impl<S: Simd, const N: usize> Lane for Dun<S, N> {
    /// the root s of the value, each tangent d / (2 s), as `Du`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        let s = self.v.sqrt();
        let s2 = s.mul_pwr2(2.0);
        Dun {
            v: s,
            d: crate::dual::map_t(&self.d, |d| d / s2),
        }
    }
    /// the exponential y of the value, each tangent d y, as `Du`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Dun {
            v: y,
            d: crate::dual::map_t(&self.d, |d| d * y),
        }
    }
    /// the logarithm of the value, each tangent d / v, as `Du`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        Dun {
            v: self.v.ln(),
            d: crate::dual::map_t(&self.d, |d| d / self.v),
        }
    }
    /// the power y of the value, each tangent d p y / (q v), as `Du`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn powr(self, p: i32, q: u32) -> Self {
        let y = self.v.powr(p, q);
        // (y / v) (p / q), so that no product overflows where the factor does not
        let c = (y / self.v) * DV::splat(DD::from_ratio(p as i64, q as u64));
        Dun {
            v: y,
            d: crate::dual::map_t(&self.d, |d| d * c),
        }
    }
    const BLOCK_MIN: usize = 512;
    /// the squares of the relaxed products: the value's and each tangent's two by `crate::series::mullow`, as `Du`'s
    fn block_mul(x: &[Self], y: &[Self], acc: &mut [Self::Acc]) {
        crate::series::block_mul_dual_n::<S, DV<S>, Self, N>(x, y, acc, |u| (u.v, u.d))
    }
    fn block_mul_kept(
        x: &[Self],
        y: &[Self],
        acc: &mut [Self::Acc],
        kept: &mut crate::series::Kept,
        fixed: crate::series::Fixed,
    ) {
        crate::series::block_mul_dual_n_kept::<S, DV<S>, Self, N>(x, y, acc, |u| (u.v, u.d), kept, fixed)
    }
    type S = S;
    type Acc = (DDotAcc<S>, [DDotAcc<S>; N]);
    dd_param!();
    const TANGENT: bool = true;
    const NTD: usize = N;
    /// zero value and tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        Dun {
            v: DV::zero(),
            d: [DV::zero(); N],
        }
    }
    /// the constant c, exactly, with zero tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<S>) -> Self {
        Dun {
            v: c,
            d: [DV::zero(); N],
        }
    }
    /// value and tangents times the constant c
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<S>) -> Self {
        Dun {
            v: self.v * c,
            d: crate::dual::map_t(&self.d, |x| x * c),
        }
    }
    /// value and tangents times an exact f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        Dun {
            v: self.v.mul_f(s),
            d: crate::dual::map_t(&self.d, |x| x.mul_f(s)),
        }
    }
    /// value and tangents times a power of two, exactly
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        Dun {
            v: self.v.mul_pwr2(s),
            d: crate::dual::map_t(&self.d, |x| x.mul_pwr2(s)),
        }
    }
    /// the value plus the constant c
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<S>) -> Self {
        Dun {
            v: self.v + c,
            d: self.d,
        }
    }
    /// all 8 lanes of value and tangents = lane j
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        Dun {
            v: self.v.bcast(j),
            d: crate::dual::map_t(&self.d, |x| x.bcast(j)),
        }
    }
    /// the value rounded to double-double
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn val(self) -> DV<S> {
        self.v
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
            self.d[k]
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
            x.d[0] = t;
        }
        x
    }
    /// value v and tangents t, exactly (zero past t)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt_n(v: DV<S>, t: &[DV<S>]) -> Self {
        Dun {
            v,
            d: std::array::from_fn(|k| t.get(k).copied().unwrap_or_else(DV::zero)),
        }
    }
    /// the empty sums of the value and of the tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> Self::Acc {
        (DDotAcc::zero(), [DDotAcc::zero(); N])
    }
    /// a + x y: the value's product and each tangent's two, as `Du`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: Self::Acc, x: Self, y: Self) -> Self::Acc {
        (
            a.0.add_prod(x.v, y.v),
            std::array::from_fn(|k| a.1[k].add_prod(x.v, y.d[k]).add_prod(x.d[k], y.v)),
        )
    }
    /// a + x c, c a constant lane vector
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc(a: Self::Acc, x: Self, c: DV<S>) -> Self::Acc {
        (
            a.0.add_prod(x.v, c),
            std::array::from_fn(|k| a.1[k].add_prod(x.d[k], c)),
        )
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
        Dun {
            v: a.0.finish(),
            d: crate::dual::map_fin(&a.1, DV::zero(), |x| x.finish()),
        }
    }
    /// the value (k = 0) and tangent k - 1 (k = 1..=N), zero past them
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef(self, k: usize) -> DV<S> {
        match k {
            0 => self.v,
            k if k <= N => self.d[k - 1],
            _ => DV::zero(),
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// double-double value and complex tangent
// ---------------------------------------------------------------------------------------------------------------

/// Forward-mode dual number over double-double lanes with a complex tangent: value `v`, tangent `r + i i`, all
/// `DV`. A real function linearised about a real value is real-linear in the tangent, so the real and the imaginary
/// part obey the real dual rule separately: every operation is `Du`'s applied to `r` and to `i`. It gives the
/// derivative along a complex direction, e.g. the growth-mode matrix of a real background at a complex rate.
/// `tan` is the real part and `from_vt` sets the imaginary part to zero, so code written for `Du` runs unchanged with
/// a real tangent; the imaginary part is read and set through the fields (`crate::field::Fl::tan_im`, `from_vri`).
#[derive(Clone, Copy, Debug)]
pub struct Dc<S: Simd> {
    pub v: DV<S>,
    pub r: DV<S>,
    pub i: DV<S>,
}

impl<S: Simd> Add for Dc<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn add(self, o: Dc<S>) -> Dc<S> {
        Dc {
            v: self.v + o.v,
            r: self.r + o.r,
            i: self.i + o.i,
        }
    }
}
impl<S: Simd> Sub for Dc<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sub(self, o: Dc<S>) -> Dc<S> {
        Dc {
            v: self.v - o.v,
            r: self.r - o.r,
            i: self.i - o.i,
        }
    }
}
impl<S: Simd> Neg for Dc<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> Dc<S> {
        Dc {
            v: -self.v,
            r: -self.r,
            i: -self.i,
        }
    }
}
impl<S: Simd> Mul for Dc<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul(self, o: Dc<S>) -> Dc<S> {
        let r = DDotAcc::zero().add_prod(self.v, o.r).add_prod(self.r, o.v).finish();
        let i = DDotAcc::zero().add_prod(self.v, o.i).add_prod(self.i, o.v).finish();
        Dc { v: self.v * o.v, r, i }
    }
}
impl<S: Simd> Div for Dc<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn div(self, o: Dc<S>) -> Dc<S> {
        let q = self.v / o.v;
        Dc {
            v: q,
            r: (self.r - q * o.r) / o.v,
            i: (self.i - q * o.i) / o.v,
        }
    }
}

impl<S: Simd> Lane for Dc<S> {
    /// the root s of the value, both parts of the complex tangent over 2 s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        let s = self.v.sqrt();
        let s2 = s.mul_pwr2(2.0);
        // both quotients by 2 s share its divisor (on AVX-512 its reciprocal)
        let r = s2.hi.divisor();
        Dc {
            v: s,
            r: self.r.div_by(s2, r),
            i: self.i.div_by(s2, r),
        }
    }
    /// the exponential y of the value, both parts of the complex tangent times y
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Dc {
            v: y,
            r: self.r * y,
            i: self.i * y,
        }
    }
    /// the logarithm of the value, both parts of the complex tangent over v
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        // both quotients by v share its divisor (on AVX-512 its reciprocal)
        let r = self.v.hi.divisor();
        Dc {
            v: self.v.ln(),
            r: self.r.div_by(self.v, r),
            i: self.i.div_by(self.v, r),
        }
    }
    /// the power y of the value, both parts of the complex tangent times p y / (q v)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn powr(self, p: i32, q: u32) -> Self {
        let y = self.v.powr(p, q);
        // (y / v) (p / q), so that no product overflows where the factor does not
        let c = (y / self.v) * DV::splat(DD::from_ratio(p as i64, q as u64));
        Dc {
            v: y,
            r: self.r * c,
            i: self.i * c,
        }
    }
    type S = S;
    type Acc = (DDotAcc<S>, DDotAcc<S>, DDotAcc<S>);
    dd_param!();
    const TANGENT: bool = true;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        Dc {
            v: DV::zero(),
            r: DV::zero(),
            i: DV::zero(),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<S>) -> Self {
        Dc {
            v: c,
            r: DV::zero(),
            i: DV::zero(),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<S>) -> Self {
        Dc {
            v: self.v * c,
            r: self.r * c,
            i: self.i * c,
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        Dc {
            v: self.v.mul_f(s),
            r: self.r.mul_f(s),
            i: self.i.mul_f(s),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        Dc {
            v: self.v.mul_pwr2(s),
            r: self.r.mul_pwr2(s),
            i: self.i.mul_pwr2(s),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<S>) -> Self {
        Dc {
            v: self.v + c,
            r: self.r,
            i: self.i,
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        Dc {
            v: self.v.bcast(j),
            r: self.r.bcast(j),
            i: self.i.bcast(j),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn val(self) -> DV<S> {
        self.v
    }
    /// the real part of the tangent
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan(self) -> DV<S> {
        self.r
    }
    /// a real tangent (imaginary part zero)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt(v: DV<S>, t: DV<S>) -> Self {
        Dc { v, r: t, i: DV::zero() }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> Self::Acc {
        (DDotAcc::zero(), DDotAcc::zero(), DDotAcc::zero())
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: Self::Acc, x: Self, y: Self) -> Self::Acc {
        (
            a.0.add_prod(x.v, y.v),
            a.1.add_prod(x.v, y.r).add_prod(x.r, y.v),
            a.2.add_prod(x.v, y.i).add_prod(x.i, y.v),
        )
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc(a: Self::Acc, x: Self, c: DV<S>) -> Self::Acc {
        (a.0.add_prod(x.v, c), a.1.add_prod(x.r, c), a.2.add_prod(x.i, c))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc1(a: Self::Acc, x: Self) -> Self::Acc {
        (a.0.add(x.v), a.1.add(x.r), a.2.add(x.i))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin(a: Self::Acc) -> Self {
        Dc {
            v: a.0.finish(),
            r: a.1.finish(),
            i: a.2.finish(),
        }
    }
}

impl<S: Simd> Tangents for Du<S> {
    type V = DV<S>;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_tangents(v: DV<S>, t: &[DV<S>]) -> Self {
        Du {
            v,
            d: t.first().copied().unwrap_or_else(DV::zero),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn value(&self) -> DV<S> {
        self.v
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tangent(&self, k: usize) -> DV<S> {
        debug_assert_eq!(k, 0, "Du has one tangent");
        self.d
    }
}

impl<S: Simd, const N: usize> Tangents for Dun<S, N> {
    type V = DV<S>;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_tangents(v: DV<S>, t: &[DV<S>]) -> Self {
        Dun {
            v,
            d: std::array::from_fn(|k| t.get(k).copied().unwrap_or_else(DV::zero)),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn value(&self) -> DV<S> {
        self.v
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tangent(&self, k: usize) -> DV<S> {
        self.d[k]
    }
}
