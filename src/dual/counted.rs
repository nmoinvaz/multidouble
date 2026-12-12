//! Counting lanes.

use super::Lane;
use crate::dd::DD;
use crate::dv::DV;
use crate::ov::OV;
use crate::qv::QV;
use crate::v8::V8;
use std::ops::{Add, Div, Mul, Neg, Sub};
/// The kinds of lane operation `Counted` counts; `take_counts()[i]` is the count of `COUNTED_OPS[i]` (`op` names the
/// indices). "x f64" covers `mulf`, `mul_pwr2` and `mulf_upto`, "x const" `mulc`, `muls` and `mulp`, "+ const" `addc`
/// and `addp`; `cst`, `splat`,
/// `bcast`, `val`, `tan`, `from_vt` and the f64 tangent accessors move data and are not counted.
pub const COUNTED_OPS: [&str; 11] = [
    "add/sub", "mul", "div", "neg", "x const", "x f64", "+ const", "acc a b", "acc a c", "acc a", "finish",
];

/// The index of each kind of operation in `take_counts()` and `COUNTED_OPS`.
pub mod op {
    pub const ADD_SUB: usize = 0;
    pub const MUL: usize = 1;
    pub const DIV: usize = 2;
    pub const NEG: usize = 3;
    /// `mulc`, `muls`, `mulp`
    pub const MULC: usize = 4;
    /// `mulf`, `mul_pwr2`, `mulf_upto`
    pub const MULF: usize = 5;
    /// `addc`, `addp`
    pub const ADDC: usize = 6;
    pub const ACC: usize = 7;
    pub const ACCC: usize = 8;
    pub const ACC1: usize = 9;
    pub const FIN: usize = 10;
}

std::thread_local!(static COUNTS: std::cell::RefCell<[u64; 11]> = const { std::cell::RefCell::new([0; 11]) });

#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn count(i: usize) {
    COUNTS.with(|c| c.borrow_mut()[i] += 1);
}

/// add n to count i (for operations counted as a whole, as `field::MatLane::dmat_apply` on `Counted`)
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub(crate) fn count_n(i: usize, n: u64) {
    COUNTS.with(|c| c.borrow_mut()[i] += n);
}

/// This thread's operation counts since the last call (in the order of `COUNTED_OPS`), and reset them. The counts
/// are per thread: run the computation to be counted on one thread.
pub fn take_counts() -> [u64; 11] {
    COUNTS.with(|c| std::mem::take(&mut *c.borrow_mut()))
}

/// A lane type L with every arithmetic operation counted (one count per 8-lane operation, by kind: `COUNTED_OPS`),
/// for operation counts of code generic over `Lane`: what a computation would cost in another lane type is the
/// counts times that type's cost per operation. The results are bitwise L's.
#[derive(Clone, Copy, Debug)]
pub struct Counted<L: Lane>(pub L);

macro_rules! counted_binop {
    ($tr:ident, $f:ident, $i:expr) => {
        impl<L: Lane> $tr for Counted<L> {
            type Output = Self;
            #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
            #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
            fn $f(self, o: Self) -> Self {
                count($i);
                Counted($tr::$f(self.0, o.0))
            }
        }
    };
}
counted_binop!(Add, add, op::ADD_SUB);
counted_binop!(Sub, sub, op::ADD_SUB);
counted_binop!(Mul, mul, op::MUL);
counted_binop!(Div, div, op::DIV);

impl<L: Lane> Neg for Counted<L> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> Self {
        count(op::NEG);
        Counted(-self.0)
    }
}

impl<L: Lane> Lane for Counted<L> {
    /// counted as a division, whose recurrence a root's tangents and coefficients take
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        count(op::DIV);
        Counted(self.0.sqrt())
    }
    /// counted as `sqrt`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt_at(x: &Self, k: usize, into: &mut Self) {
        count(op::DIV);
        L::sqrt_at(&x.0, k, &mut into.0)
    }
    /// counted as a multiplication, whose recurrence an exponential's tangents and coefficients take
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        count(op::MUL);
        Counted(self.0.exp())
    }
    /// counted as `exp`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp_at(x: &Self, k: usize, into: &mut Self) {
        count(op::MUL);
        L::exp_at(&x.0, k, &mut into.0)
    }
    /// counted as a division, whose recurrence a logarithm's tangents and coefficients take
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        count(op::DIV);
        Counted(self.0.ln())
    }
    /// counted as `ln`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln_at(x: &Self, k: usize, into: &mut Self) {
        count(op::DIV);
        L::ln_at(&x.0, k, &mut into.0)
    }
    /// counted as a division, whose recurrence a power's tangents and coefficients take
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn powr(self, p: i32, q: u32) -> Self {
        count(op::DIV);
        Counted(self.0.powr(p, q))
    }
    /// counted as `powr`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn powr_at(x: &Self, p: i32, q: u32, k: usize, into: &mut Self) {
        count(op::DIV);
        L::powr_at(&x.0, p, q, k, &mut into.0)
    }
    type S = L::S;
    type Acc = L::Acc;
    const TANGENT: bool = L::TANGENT;
    const VAL_F64: bool = L::VAL_F64;
    const TAN_F64: bool = L::TAN_F64;
    const NT: usize = L::NT;
    const VAL_QD: bool = L::VAL_QD;
    const VAL_OD: bool = L::VAL_OD;
    const NJ: usize = L::NJ;
    const NTD: usize = L::NTD;
    type P = L::P;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn var(c: DD) -> Self {
        Counted(L::var(c))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulp(self, p: L::P) -> Self {
        count(op::MULC);
        Counted(self.0.mulp(p))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addp(self, p: L::P) -> Self {
        count(op::ADDC);
        Counted(self.0.addp(p))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef(self, k: usize) -> DV<Self::S> {
        self.0.coef(k)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn set_coef(&mut self, k: usize, c: DV<Self::S>) {
        self.0.set_coef(k, c)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef_qd(self, k: usize) -> QV<Self::S> {
        self.0.coef_qd(k)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn set_coef_qd(&mut self, k: usize, c: QV<Self::S>) {
        self.0.set_coef_qd(k, c)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef_od(self, k: usize) -> OV<Self::S> {
        self.0.coef_od(k)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn set_coef_od(&mut self, k: usize, c: OV<Self::S>) {
        self.0.set_coef_od(k, c)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        Counted(L::zero())
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<Self::S>) -> Self {
        Counted(L::cst(c))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn splat(x: DD) -> Self {
        Counted(L::splat(x))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<Self::S>) -> Self {
        count(op::MULC);
        Counted(self.0.mulc(c))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn muls(self, s: DD) -> Self {
        count(op::MULC);
        Counted(self.0.muls(s))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        count(op::MULF);
        Counted(self.0.mulf(s))
    }
    /// counted as `mulf`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf_upto(self, s: f64, k: usize) -> Self {
        count(op::MULF);
        Counted(self.0.mulf_upto(s, k))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        count(op::MULF);
        Counted(self.0.mul_pwr2(s))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<Self::S>) -> Self {
        count(op::ADDC);
        Counted(self.0.addc(c))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        Counted(self.0.bcast(j))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn val(self) -> DV<Self::S> {
        self.0.val()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan(self) -> DV<Self::S> {
        self.0.tan()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt(v: DV<Self::S>, t: DV<Self::S>) -> Self {
        Counted(L::from_vt(v, t))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan_k(self, k: usize) -> DV<Self::S> {
        self.0.tan_k(k)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt_n(v: DV<Self::S>, t: &[DV<Self::S>]) -> Self {
        Counted(L::from_vt_n(v, t))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> Self::Acc {
        L::acc0()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: Self::Acc, x: Self, y: Self) -> Self::Acc {
        count(op::ACC);
        L::acc(a, x.0, y.0)
    }
    /// counted as `acc`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_mut(a: &mut Self::Acc, x: &Self, y: &Self) {
        count(op::ACC);
        L::acc_mut(a, &x.0, &y.0)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc(a: Self::Acc, x: Self, c: DV<Self::S>) -> Self::Acc {
        count(op::ACCC);
        L::accc(a, x.0, c)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc1(a: Self::Acc, x: Self) -> Self::Acc {
        count(op::ACC1);
        L::acc1(a, x.0)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin(a: Self::Acc) -> Self {
        count(op::FIN);
        Counted(L::fin(a))
    }
    /// counted as `acc`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_at(a: &mut Self::Acc, x: &Self, y: &Self, k: usize) {
        count(op::ACC);
        L::acc_at(a, &x.0, &y.0, k)
    }
    /// counted as `fin`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin_at(a: &Self::Acc, k: usize, into: &mut Self) {
        count(op::FIN);
        L::fin_at(a, k, &mut into.0)
    }
    /// counted as `*`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_at(x: &Self, y: &Self, k: usize, into: &mut Self) {
        count(op::MUL);
        L::mul_at(&x.0, &y.0, k, &mut into.0)
    }
    /// counted as `/`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn div_at(x: &Self, y: &Self, k: usize, into: &mut Self) {
        count(op::DIV);
        L::div_at(&x.0, &y.0, k, &mut into.0)
    }
    /// counted as `mulp`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulp_at(x: &Self, p: &L::P, k: usize, into: &mut Self) {
        count(op::MULC);
        L::mulp_at(&x.0, p, k, &mut into.0)
    }
    /// not counted, as `coef` and `set_coef`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn copy_at(from: &Self, k: usize, into: &mut Self) {
        L::copy_at(&from.0, k, &mut into.0)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan64(self, k: usize) -> V8<Self::S> {
        self.0.tan64(k)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn set_tan64(&mut self, k: usize, t: V8<Self::S>) {
        self.0.set_tan64(k, t)
    }
}
