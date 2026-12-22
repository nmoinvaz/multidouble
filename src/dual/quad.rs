//! Quad-double value and tangent.

use super::{dd_param, Lane, Tangents};
use crate::dd::DD;
use crate::dv::DV;
use crate::qv::{QDotAcc, QV};
use crate::simd::Simd;
use std::ops::{Add, Div, Mul, Neg, Sub};
/// Forward-mode dual number over quad-double lanes: value `v` and one tangent `d`, both `QV`. The value runs the
/// operations of `QV` as a `Lane`, bitwise, and the tangent their derivatives in quad-double; one evaluation with a
/// unit tangent on one unknown gives one Jacobian column to quad-double accuracy. As for `QV`, the trait passes
/// constants and inputs as double-double (they enter exactly) and `val`, `tan` round back to double-double; a
/// quad-double input is built from its parts, `Qu { v, d }`, and read back from `v` and `d`.
#[derive(Clone, Copy, Debug)]
pub struct Qu<S: Simd> {
    pub v: QV<S>,
    pub d: QV<S>,
}

impl<S: Simd> Add for Qu<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn add(self, o: Qu<S>) -> Qu<S> {
        Qu {
            v: self.v + o.v,
            d: self.d + o.d,
        }
    }
}
impl<S: Simd> Sub for Qu<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sub(self, o: Qu<S>) -> Qu<S> {
        Qu {
            v: self.v - o.v,
            d: self.d - o.d,
        }
    }
}
impl<S: Simd> Neg for Qu<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> Qu<S> {
        Qu { v: -self.v, d: -self.d }
    }
}
impl<S: Simd> Mul for Qu<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul(self, o: Qu<S>) -> Qu<S> {
        let mut a = QDotAcc::zero();
        a.add_prod_mut(&self.v, &o.d);
        a.add_prod_mut(&self.d, &o.v);
        Qu {
            v: self.v * o.v,
            d: a.finish(),
        }
    }
}
impl<S: Simd> Div for Qu<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn div(self, o: Qu<S>) -> Qu<S> {
        let q = self.v / o.v;
        Qu {
            v: q,
            d: (self.d - q * o.d) / o.v,
        }
    }
}

impl<S: Simd> Lane for Qu<S> {
    /// the root s of the value, the tangent d / (2 s)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        let s = self.v.sqrt();
        Qu {
            v: s,
            d: self.d / s.mul_pwr2(2.0),
        }
    }
    /// the exponential y of the value, the tangent d y
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Qu { v: y, d: self.d * y }
    }
    /// the logarithm of the value, the tangent d / v
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        Qu {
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
        let c = (y / self.v) * QV::splat(crate::qd::QD::from_ratio(p as i64, q as u64));
        Qu { v: y, d: self.d * c }
    }
    const BLOCK_MIN: usize = 64;
    fn block_mul(x: &[Self], y: &[Self], acc: &mut [Self::Acc]) {
        crate::series::block_mul_dual::<S, QV<S>, Self>(x, y, acc, |u| u.split())
    }
    fn block_mul_kept(
        x: &[Self],
        y: &[Self],
        acc: &mut [Self::Acc],
        kept: &mut crate::series::Kept,
        fixed: crate::series::Fixed,
    ) {
        crate::series::block_mul_dual_kept::<S, QV<S>, Self>(x, y, acc, |u| u.split(), kept, fixed)
    }
    type S = S;
    type Acc = (QDotAcc<S>, QDotAcc<S>);
    dd_param!();
    const TANGENT: bool = true;
    const VAL_QD: bool = true;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        Qu {
            v: QV::zero(),
            d: QV::zero(),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<S>) -> Self {
        Qu {
            v: QV::from_dv(c),
            d: QV::zero(),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<S>) -> Self {
        let c = QV::from_dv(c);
        Qu {
            v: self.v * c,
            d: self.d * c,
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        Qu {
            v: self.v.mul_f(s),
            d: self.d.mul_f(s),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        Qu {
            v: self.v.mul_pwr2(s),
            d: self.d.mul_pwr2(s),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<S>) -> Self {
        Qu {
            v: self.v + QV::from_dv(c),
            d: self.d,
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        Qu {
            v: self.v.bcast(j),
            d: self.d.bcast(j),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn val(self) -> DV<S> {
        self.v.to_dv()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan(self) -> DV<S> {
        self.d.to_dv()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt(v: DV<S>, t: DV<S>) -> Self {
        Qu {
            v: QV::from_dv(v),
            d: QV::from_dv(t),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> Self::Acc {
        (QDotAcc::zero(), QDotAcc::zero())
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: Self::Acc, x: Self, y: Self) -> Self::Acc {
        (a.0.add_prod(x.v, y.v), a.1.add_prod(x.v, y.d).add_prod(x.d, y.v))
    }
    /// `acc` in place (`QDotAcc::add_prod_mut`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_mut(a: &mut Self::Acc, x: &Self, y: &Self) {
        a.0.add_prod_mut(&x.v, &y.v);
        a.1.add_prod_mut(&x.v, &y.d);
        a.1.add_prod_mut(&x.d, &y.v);
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc(a: Self::Acc, x: Self, c: DV<S>) -> Self::Acc {
        let c = QV::from_dv(c);
        (a.0.add_prod(x.v, c), a.1.add_prod(x.d, c))
    }
    /// `accc` in place (`QDotAcc::add_prod_mut`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc_mut(a: &mut Self::Acc, x: &Self, c: &DV<S>) {
        let c = QV::from_dv(*c);
        a.0.add_prod_mut(&x.v, &c);
        a.1.add_prod_mut(&x.d, &c);
    }
    const SUM_STEP: bool = true;
    /// `accc_terms` as one `Simd::hot` step (`Lane::acc_terms`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc_terms<'a>(a: &mut Self::Acc, n: usize, xc: impl Fn(usize) -> (Self, &'a DV<S>))
    where
        S: 'a,
    {
        S::hot(
            #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
            #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
            || {
                let (mut s0, mut s1) = *a;
                for j in 0..n {
                    let (x, c) = xc(j);
                    let c = QV::from_dv(*c);
                    s0 = s0.plus_prod(&x.v, &c);
                    s1 = s1.plus_prod(&x.d, &c);
                }
                *a = (s0, s1);
            },
        )
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc1(a: Self::Acc, x: Self) -> Self::Acc {
        (a.0.add(x.v), a.1.add(x.d))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin(a: Self::Acc) -> Self {
        Qu {
            v: a.0.finish(),
            d: a.1.finish(),
        }
    }
    /// the quad-double value (k = 0) and tangent (k = 1), zero past them
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef_qd(self, k: usize) -> QV<S> {
        match k {
            0 => self.v,
            1 => self.d,
            _ => QV::zero(),
        }
    }
}

/// Forward-mode dual number over quad-double lanes with N tangents: value `v` and tangents `d`, all `QV`, so
/// that one evaluation with a unit tangent on each of N unknowns gives N Jacobian columns, the value's operations
/// done once for all of them. Each tangent runs `Qu`'s operations on its own (`Qu`'s product, quotient, root and dot
/// accumulators, in the same order, and its squares `Lane::block_mul` of the relaxed products, from the same side
/// `BLOCK_MIN`), so tangent k is bit for bit the tangent of a `Qu` evaluation seeded as tangent k, and the value bit
/// for bit its value. A series of N + 1 quad-double coefficients per order holds the evaluation's sums, against 2 N
/// for N `Qu` evaluations.
#[derive(Clone, Copy, Debug)]
pub struct Qun<S: Simd, const N: usize> {
    /// the value
    pub v: QV<S>,
    /// the tangents
    pub d: [QV<S>; N],
}

impl<S: Simd, const N: usize> Add for Qun<S, N> {
    type Output = Self;
    /// value and tangents added
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn add(self, o: Self) -> Self {
        Qun {
            v: self.v + o.v,
            d: std::array::from_fn(|k| self.d[k] + o.d[k]),
        }
    }
}
impl<S: Simd, const N: usize> Sub for Qun<S, N> {
    type Output = Self;
    /// value and tangents subtracted
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sub(self, o: Self) -> Self {
        Qun {
            v: self.v - o.v,
            d: std::array::from_fn(|k| self.d[k] - o.d[k]),
        }
    }
}
impl<S: Simd, const N: usize> Neg for Qun<S, N> {
    type Output = Self;
    /// value and tangents negated
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> Self {
        Qun {
            v: -self.v,
            d: crate::dual::map_t(&self.d, |x| -x),
        }
    }
}
impl<S: Simd, const N: usize> Mul for Qun<S, N> {
    type Output = Self;
    /// the product, each tangent v o.d + d o.v through the dot accumulator as `Qu`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul(self, o: Self) -> Self {
        let mut d = [QV::zero(); N];
        for (dk, (sk, ok)) in d.iter_mut().zip(self.d.iter().zip(&o.d)) {
            let mut a = QDotAcc::zero();
            a.add_prod_mut(&self.v, ok);
            a.add_prod_mut(sk, &o.v);
            *dk = a.finish();
        }
        Qun { v: self.v * o.v, d }
    }
}
impl<S: Simd, const N: usize> Div for Qun<S, N> {
    type Output = Self;
    /// the quotient q = v / o.v, each tangent (d - q o.d) / o.v (the quotient rule, whose - and * the lint flags)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    #[allow(clippy::suspicious_arithmetic_impl)]
    fn div(self, o: Self) -> Self {
        let q = self.v / o.v;
        Qun {
            v: q,
            d: std::array::from_fn(|k| (self.d[k] - q * o.d[k]) / o.v),
        }
    }
}

impl<S: Simd, const N: usize> Lane for Qun<S, N> {
    /// the root s of the value, each tangent d / (2 s), as `Qu`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        let s = self.v.sqrt();
        let s2 = s.mul_pwr2(2.0);
        Qun {
            v: s,
            d: crate::dual::map_t(&self.d, |d| d / s2),
        }
    }
    /// the exponential y of the value, each tangent d y, as `Qu`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Qun {
            v: y,
            d: crate::dual::map_t(&self.d, |d| d * y),
        }
    }
    /// the logarithm of the value, each tangent d / v, as `Qu`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        Qun {
            v: self.v.ln(),
            d: crate::dual::map_t(&self.d, |d| d / self.v),
        }
    }
    /// the power y of the value, each tangent d p y / (q v), as `Qu`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn powr(self, p: i32, q: u32) -> Self {
        let y = self.v.powr(p, q);
        // (y / v) (p / q), so that no product overflows where the factor does not
        let c = (y / self.v) * QV::splat(crate::qd::QD::from_ratio(p as i64, q as u64));
        Qun {
            v: y,
            d: crate::dual::map_t(&self.d, |d| d * c),
        }
    }
    const BLOCK_MIN: usize = 64;
    /// the squares of the relaxed products: the value's and each tangent's two by `crate::series::mullow`, as `Qu`'s
    fn block_mul(x: &[Self], y: &[Self], acc: &mut [Self::Acc]) {
        crate::series::block_mul_dual_n::<S, QV<S>, Self, N>(x, y, acc, |u| (u.v, u.d))
    }
    fn block_mul_kept(
        x: &[Self],
        y: &[Self],
        acc: &mut [Self::Acc],
        kept: &mut crate::series::Kept,
        fixed: crate::series::Fixed,
    ) {
        crate::series::block_mul_dual_n_kept::<S, QV<S>, Self, N>(x, y, acc, |u| (u.v, u.d), kept, fixed)
    }
    type S = S;
    type Acc = (QDotAcc<S>, [QDotAcc<S>; N]);
    dd_param!();
    const TANGENT: bool = true;
    const VAL_QD: bool = true;
    const NTD: usize = N;
    /// zero value and tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        Qun {
            v: QV::zero(),
            d: [QV::zero(); N],
        }
    }
    /// the constant c, exactly, with zero tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<S>) -> Self {
        Qun {
            v: QV::from_dv(c),
            d: [QV::zero(); N],
        }
    }
    /// value and tangents times the constant c
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<S>) -> Self {
        let c = QV::from_dv(c);
        Qun {
            v: self.v * c,
            d: crate::dual::map_t(&self.d, |x| x * c),
        }
    }
    /// value and tangents times an exact f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        Qun {
            v: self.v.mul_f(s),
            d: crate::dual::map_t(&self.d, |x| x.mul_f(s)),
        }
    }
    /// value and tangents times a power of two, exactly
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        Qun {
            v: self.v.mul_pwr2(s),
            d: crate::dual::map_t(&self.d, |x| x.mul_pwr2(s)),
        }
    }
    /// the value plus the constant c
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<S>) -> Self {
        Qun {
            v: self.v + QV::from_dv(c),
            d: self.d,
        }
    }
    /// all 8 lanes of value and tangents = lane j
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        Qun {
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
            x.d[0] = QV::from_dv(t);
        }
        x
    }
    /// value v and tangents t, exactly (zero past t)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt_n(v: DV<S>, t: &[DV<S>]) -> Self {
        Qun {
            v: QV::from_dv(v),
            d: std::array::from_fn(|k| t.get(k).map_or_else(QV::zero, |&x| QV::from_dv(x))),
        }
    }
    /// the empty sums of the value and of the tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> Self::Acc {
        (QDotAcc::zero(), [QDotAcc::zero(); N])
    }
    /// a + x y: the value's product and each tangent's two, as `Qu`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: Self::Acc, x: Self, y: Self) -> Self::Acc {
        (
            a.0.add_prod(x.v, y.v),
            std::array::from_fn(|k| a.1[k].add_prod(x.v, y.d[k]).add_prod(x.d[k], y.v)),
        )
    }
    /// `acc` in place (`QDotAcc::add_prod_mut`)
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
        let c = QV::from_dv(c);
        (
            a.0.add_prod(x.v, c),
            std::array::from_fn(|k| a.1[k].add_prod(x.d[k], c)),
        )
    }
    /// `accc` in place (`QDotAcc::add_prod_mut`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc_mut(a: &mut Self::Acc, x: &Self, c: &DV<S>) {
        let c = QV::from_dv(*c);
        a.0.add_prod_mut(&x.v, &c);
        for k in 0..N {
            a.1[k].add_prod_mut(&x.d[k], &c);
        }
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
        Qun {
            v: a.0.finish(),
            d: crate::dual::map_fin(&a.1, QV::zero(), |x| x.finish()),
        }
    }
    /// the value (k = 0) and tangent k - 1 (k = 1..=N) rounded to double-double, zero past them
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef(self, k: usize) -> DV<S> {
        self.coef_qd(k).to_dv()
    }
    /// the quad-double value (k = 0) and tangent k - 1 (k = 1..=N), zero past them
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef_qd(self, k: usize) -> QV<S> {
        match k {
            0 => self.v,
            k if k <= N => self.d[k - 1],
            _ => QV::zero(),
        }
    }
}

impl<S: Simd> Tangents for Qu<S> {
    type V = QV<S>;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_tangents(v: QV<S>, t: &[QV<S>]) -> Self {
        Qu {
            v,
            d: t.first().copied().unwrap_or_else(QV::zero),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn value(&self) -> QV<S> {
        self.v
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tangent(&self, k: usize) -> QV<S> {
        debug_assert_eq!(k, 0, "Qu has one tangent");
        self.d
    }
}

impl<S: Simd, const N: usize> Tangents for Qun<S, N> {
    type V = QV<S>;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_tangents(v: QV<S>, t: &[QV<S>]) -> Self {
        Qun {
            v,
            d: std::array::from_fn(|k| t.get(k).copied().unwrap_or_else(QV::zero)),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn value(&self) -> QV<S> {
        self.v
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tangent(&self, k: usize) -> QV<S> {
        self.d[k]
    }
}
