//! Lane types for code that is written once and run in several arithmetics, with or without derivatives: the trait
//! [`Lane`] is 8 values of a computation (8 grid points, 8 independent problems, ...), and its implementations are
//!
//! * `DV`: values (double-double).
//! * `Du`: value + one forward-mode tangent (v + d eps, eps^2 = 0), both double-double. One evaluation with a
//!   unit tangent on one unknown gives one exact Jacobian column.
//! * `F8`, `Fu`: the same in plain f64 (one `V8` per value / tangent), for the mixed-precision Newton's f64 Jacobian.
//!   Constants and inputs, which the trait passes as double-double, enter as their hi parts.
//! * `Dun<N>`: a double-double value with N double-double tangents, each bit for bit the tangent of a `Du` evaluation.
//! * `Dtn<N>`: a double-double value with N plain-f64 tangents: N Jacobian columns from one evaluation, the base
//!   trajectory computed once (and to double-double accuracy) for all of them. `Fun<N>` is the same in plain f64.
//! * `Qu`: value + one tangent, both quad-double (`QV`): exact Jacobian columns to quad-double accuracy.
//!   `Qun<N>` carries N quad-double tangents, each bit for bit a `Qu` evaluation's.
//! * `Ou`: value + one tangent, both octo-double (`crate::ov::OV`): exact Jacobian columns to octo-double accuracy.
//!   `Oun<N>` carries N octo-double tangents, each bit for bit an `Ou` evaluation's.
//! * `crate::ov::OV`: values in octo-double (`VAL_OD`), with double-double constants and inputs, as `QV` is.
//! * `Dc`: a double-double value with a complex tangent (real and imaginary parts, each double-double): the
//!   derivative along a complex direction, e.g. the growth-mode matrix of a real background at a complex rate.
//! * `jet::Jet<N>`: a truncated power series, N double-double coefficients in one variable: the computation's own
//!   Taylor coefficients in a parameter entered as `Lane::var` or, for the constants formed from the parameter,
//!   through [`Param`] (`Lane::P`: `DD` on every other lane, `jet::Series<N>` on a jet).
//! * `jet::QJet<N>`: the same with N quad-double coefficients (`Lane::P` is `jet::QSeries<N>`), read and set in
//!   quad-double through `Lane::coef_qd` and `set_coef_qd`.
//! * `jet::OJet<N>`: the same with N octo-double coefficients (`Lane::P` is `jet::OSeries<N>`), read and set in
//!   octo-double through `Lane::coef_od` and `set_coef_od`.
//!
//! `Counted<L>` wraps any of them and counts every operation by kind (`take_counts`), for operation counts of the
//! generic code.
//!
//! Each lane type is generic over the backend (`crate::simd`), which `Lane::S` names, so that code generic over
//! `Lane` runs on the instruction set [`crate::simd::dispatch`] picks.
use crate::dd::DD;
use crate::dv::{DDotAcc, DV};
use crate::ov::{ODotAcc, OV};
use crate::qv::{QDotAcc, QV};
use crate::simd::Simd;
use crate::v8::V8;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// Deliberate breakage of the octo-double jet and dual lanes for the controls of their tests (feature `mutate`; ids below, 0 =
/// none), as `crate::od::mutate` breaks the octo-double arithmetic: `set(id)` selects one in the current thread, and
/// without the feature the hooks are compile-time `false`.
pub mod mutate {
    /// `crate::jet::OJet`'s product: the last term of each convolution, x_k y_0, dropped (orders k >= 1)
    pub const OJET_CONV: u32 = 1;
    /// `crate::field::FieldSolve::solve_lanes_jet_refine_od`: each refinement residual formed at the iterate rounded
    /// to quad-double
    pub const OJET_REFINE_QD: u32 = 2;
    /// `crate::dual::Ou`'s product: the tangent's term d o.v dropped
    pub const OU_TAN: u32 = 3;
    /// `crate::field::cs_range_at_par`'s, `cs_w_at_par`'s and `sums_at_par`'s split sums: the last lane vector's
    /// coefficient k moved by one ulp of the leading part of its lane 0
    pub const CS_AT_SPLIT: u32 = 4;
    /// `crate::dual::Lane::mulf_upto` on the jets: coefficient k left unweighted, so that a weighted order-k sum
    /// (`crate::field::cs_w_at`) takes the products of order k with x_k unweighted
    pub const MULF_UPTO: u32 = 5;
    /// `crate::field::MatLane::dmat_apply` on the f64 lanes (`F8`, `Fu`, `Fun`, `Dtn`): the last lane vector's value
    /// moved by one ulp in lane 0
    pub const DMAT_CHUNK: u32 = 6;
    /// number of ids
    pub const N: u32 = 6;
    /// the mutations' descriptions, by id
    pub const NAMES: [&str; 7] = [
        "none",
        "octo-double jet product: last convolution term dropped",
        "octo-double jet solve: residual at the iterate rounded to quad-double",
        "octo-double dual product: tangent term d o.v dropped",
        "split order-k Cauchy sum: last lane vector moved by an ulp",
        "jet times an f64 to order k: coefficient k left unweighted",
        "f64 lanes' matrix product: last lane vector moved by an ulp",
    ];

    #[cfg(feature = "mutate")]
    thread_local!(static ID: std::cell::Cell<u32> = const { std::cell::Cell::new(0) });

    /// select the mutation for the current thread (0 = none)
    #[cfg(feature = "mutate")]
    pub fn set(id: u32) {
        ID.with(|m| m.set(id));
    }

    /// whether mutation id is selected in the current thread
    #[cfg(feature = "mutate")]
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn on(id: u32) -> bool {
        ID.with(|m| m.get() == id)
    }

    /// whether mutation id is selected: never, without the feature `mutate`
    #[cfg(not(feature = "mutate"))]
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn on(_id: u32) -> bool {
        false
    }
}

/// The arithmetic of a parameter a computation over [`Lane`] is continued in ([`Lane::P`]): the scalar double-double
/// on every lane that is not a jet, where a constant formed from the parameter is bit for bit the scalar operations
/// it was, and a scalar truncated power series (`crate::jet::Series<N>`, `crate::jet::QSeries<N>` in quad-double,
/// `crate::jet::OSeries<N>` in octo-double) on a jet lane, whose constants then carry their own Taylor coefficients in
/// the parameter.
pub trait Param:
    Copy
    + Send
    + Sync
    + 'static
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + Div<Output = Self>
    + Neg<Output = Self>
{
    fn one() -> Self;
    fn from_f64(x: f64) -> Self;
    fn from_dd(x: DD) -> Self;
    /// times an exact f64
    fn mul_f(self, s: f64) -> Self;
    /// the parameter itself: c, and c + h on a series
    fn var(c: DD) -> Self;
}

impl Param for DD {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn one() -> Self {
        DD::ONE
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_f64(x: f64) -> Self {
        DD::from_f64(x)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_dd(x: DD) -> Self {
        x
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_f(self, s: f64) -> Self {
        DD::mul_f(self, s)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn var(c: DD) -> Self {
        c
    }
}

/// the parameter arithmetic of a lane that is not a jet: double-double scalars, `mulp` the lane's own `muls`
macro_rules! dd_param {
    () => {
        type P = DD;
        #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
        #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
        fn mulp(self, p: DD) -> Self {
            self.muls(p)
        }
        #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
        #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
        fn addp(self, p: DD) -> Self {
            self.addc(DV::splat(p))
        }
    };
}
pub(crate) use dd_param;

pub trait Lane:
    Copy
    + Send
    + Sync
    + 'static
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + Div<Output = Self>
    + Neg<Output = Self>
{
    /// the backend the lanes run on
    type S: Simd;
    /// the accumulator of sums of products (`acc`, `fin`); Send and Sync, so that sums can run on threads
    type Acc: Copy + Send + Sync;
    const TANGENT: bool;
    /// values in plain f64 (`F8`, `Fu`, `Fun`): double-double constants and inputs enter rounded to their hi parts
    const VAL_F64: bool = false;
    /// tangents in plain f64 (`Fu`, `Fun`, `Dtn`)
    const TAN_F64: bool = false;
    /// number of f64 tangents (`tan64`; 0 unless TAN_F64)
    const NT: usize = 0;
    /// values in quad-double (`QV`, `Qu`, `Qun`, `crate::jet::QJet<N>`): a solve with a double-double LU is refined for
    /// such a lane with the residual formed in its arithmetic (`crate::field::FieldSolve::solve_lanes_refine`, and
    /// `solve_lanes_refine_t` for a lane with tangents, which `solve_lanes_refine` rejects; a jet's solve goes order
    /// by order, `NJ`)
    const VAL_QD: bool = false;
    /// values in octo-double (`crate::ov::OV`, `Ou`, `Oun`, `crate::jet::OJet<N>`): as for `VAL_QD`, a solve with a
    /// double-double LU is refined for such a lane with the residual formed in its arithmetic, with about twice the
    /// steps, as each gains about cond(A) 2^-104 (a jet's solve goes order by order,
    /// `crate::field::FieldSolve::solve_lanes_jet_refine_od`). Lanes that set it leave `VAL_QD` unset, so code that
    /// refines quad-double lanes a fixed number of steps does not apply that count to them.
    const VAL_OD: bool = false;
    /// number of coefficients of a jet (`crate::jet::Jet<N>`, `crate::jet::QJet<N>`, `crate::jet::OJet<N>`), 0 for
    /// every other lane: code with a branch for jets, such as an order-by-order solve, tests it
    const NJ: usize = 0;
    /// the parameter arithmetic: `DD` on every lane that is not a jet, `crate::jet::Series<N>` on `Jet<N>`,
    /// `crate::jet::QSeries<N>` on `QJet<N>` and `crate::jet::OSeries<N>` on `OJet<N>`
    type P: Param;
    /// times a parameter constant (`muls` on every lane that is not a jet)
    fn mulp(self, p: Self::P) -> Self;
    /// plus a parameter constant (`addc` of the splat constant on every lane that is not a jet)
    fn addp(self, p: Self::P) -> Self;
    /// coefficient k of a jet; on every other lane the value (k = 0), the tangent (k = 1, tangent lanes) and zero
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef(self, k: usize) -> DV<Self::S> {
        match k {
            0 => self.val(),
            1 if Self::TANGENT => self.tan(),
            _ => DV::zero(),
        }
    }
    /// set coefficient k of a jet
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn set_coef(&mut self, _k: usize, _c: DV<Self::S>) {
        unreachable!("no jet coefficients")
    }
    /// coefficient k in quad-double, for code generic over `Lane` that reads a quad-double jet's coefficients without
    /// rounding them to double-double (`coef` does): the jet's own on `crate::jet::QJet<N>`, the quad-double value and
    /// tangent on `QV` and `Qu`, and `coef(k)`, exactly, on every other lane
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef_qd(self, k: usize) -> QV<Self::S> {
        QV::from_dv(self.coef(k))
    }
    /// set coefficient k of a jet from quad-double: exactly on `crate::jet::QJet<N>`, rounded to double-double
    /// (`QV::to_dv`) on `crate::jet::Jet<N>`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn set_coef_qd(&mut self, k: usize, c: QV<Self::S>) {
        self.set_coef(k, c.to_dv())
    }
    /// coefficient k in octo-double, for code generic over `Lane` that reads an octo-double jet's coefficients without
    /// rounding them (`coef` and `coef_qd` do): the jet's own on `crate::jet::OJet<N>`, the octo-double value on `OV`,
    /// value and tangents on `Ou` and `Oun`, and `coef_qd(k)`, exactly, on every other lane
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coef_od(self, k: usize) -> OV<Self::S> {
        OV::from_qv(self.coef_qd(k))
    }
    /// set coefficient k of a jet from octo-double: exactly on `crate::jet::OJet<N>`, rounded to quad-double
    /// (`OV::to_qv`) on `crate::jet::QJet<N>` and to double-double (`OV::to_dv`) on `crate::jet::Jet<N>`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn set_coef_od(&mut self, k: usize, c: OV<Self::S>) {
        self.set_coef_qd(k, c.to_qv())
    }
    fn zero() -> Self;
    /// a constant (zero tangent)
    fn cst(c: DV<Self::S>) -> Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn splat(x: DD) -> Self {
        Self::cst(DV::splat(x))
    }
    /// a parameter the computation is continued in: `splat(c)` on every lane, the series variable c + h on a jet
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn var(c: DD) -> Self {
        Self::splat(c)
    }
    /// times a constant lane vector
    fn mulc(self, c: DV<Self::S>) -> Self;
    /// times a scalar constant
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn muls(self, s: DD) -> Self {
        self.mulc(DV::splat(s))
    }
    /// times an exact f64 (small integers, 1/2)
    fn mulf(self, s: f64) -> Self;
    /// `mulf(s)`'s coefficients 0..=k on a jet, the others left as they are (a weighted order-k sum reads no others,
    /// `crate::field::cs_w_at`); on every other lane `mulf(s)`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf_upto(self, s: f64, k: usize) -> Self {
        let _ = k;
        self.mulf(s)
    }
    /// times a power of two s (`dd::is_pwr2`): every part, value and tangents, scaled exactly (barring overflow and
    /// underflow), so bitwise `mulf(s)`; for computing in a variable rescaled by 2^k, e.g. a power series in x / 2^k
    /// whose coefficients would overflow in x
    fn mul_pwr2(self, s: f64) -> Self;
    /// plus a constant lane vector
    fn addc(self, c: DV<Self::S>) -> Self;
    /// all 8 lanes = lane j
    fn bcast(self, j: usize) -> Self;
    fn val(self) -> DV<Self::S>;
    /// the tangent (derivative part) rounded to double-double, zero on a lane without one. `DV`, `QV` and `OV` also
    /// have an inherent `tan`, the trigonometric tangent, which a method call on the concrete type resolves to:
    /// write `Lane::tan(x)` for this one there.
    fn tan(self) -> DV<Self::S>;
    fn from_vt(v: DV<Self::S>, t: DV<Self::S>) -> Self;
    fn acc0() -> Self::Acc;
    /// a + x y
    fn acc(a: Self::Acc, x: Self, y: Self) -> Self::Acc;
    /// a + x y into a, with the accumulator and the operands borrowed: bitwise `acc`. Moving them copies the jets'
    /// accumulators and coefficients, several kilobytes each (`[QDotAcc; N]` and N quad-double coefficients for
    /// `crate::jet::QJet<N>`), once per term of a sum. The default is `acc`. The jets, `Dtn` and `Fun` add in place,
    /// `QV`, `Qu` and `Qun` through `QDotAcc::add_prod_mut`, `crate::ov::OV`, `Ou` and `Oun` through
    /// `crate::ov::ODotAcc::add_prod_mut`.
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_mut(a: &mut Self::Acc, x: &Self, y: &Self) {
        *a = Self::acc(*a, *x, *y);
    }
    /// a + x c, c constant
    fn accc(a: Self::Acc, x: Self, c: DV<Self::S>) -> Self::Acc;
    /// a + x
    fn acc1(a: Self::Acc, x: Self) -> Self::Acc;
    fn fin(a: Self::Acc) -> Self;
    /// `acc_mut` for the coefficient of order k alone: on a jet the products x_i y_(k-i), i = 0..=k, added into
    /// accumulator k in `acc`'s order, so that `fin_at` gives coefficient k of `fin` bit for bit; the other
    /// accumulators are left as they are. On every other lane, `acc_mut`. The order-k operations (`acc_at`, `fin_at`,
    /// `mul_at`, `div_at`, `mulp_at`) form a series one order at a time, its lower orders kept from the calls before.
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_at(a: &mut Self::Acc, x: &Self, y: &Self, k: usize) {
        let _ = k;
        Self::acc_mut(a, x, y)
    }
    /// coefficient k of `fin(a)` into coefficient k of `into`, its other coefficients unchanged (jets); on every other
    /// lane `fin(a)`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin_at(a: &Self::Acc, k: usize, into: &mut Self) {
        let _ = k;
        *into = Self::fin(*a)
    }
    /// coefficient k of x y into coefficient k of `into`, bit for bit that of `x * y`, the other coefficients
    /// unchanged (jets); on every other lane `x * y`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_at(x: &Self, y: &Self, k: usize, into: &mut Self) {
        let _ = k;
        *into = *x * *y
    }
    /// coefficient k of x / y into coefficient k of `into`, from the quotient's coefficients 0..k - 1 already in
    /// `into`: bit for bit that of `x / y` when they are its (jets). On every other lane `x / y`.
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn div_at(x: &Self, y: &Self, k: usize, into: &mut Self) {
        let _ = k;
        *into = *x / *y
    }
    /// The square root: the value's root (`DV::sqrt`, `QV::sqrt` and `crate::ov::OV::sqrt`, each lane bitwise the
    /// scalar root; f64's on the f64 values), each tangent t / (2 s) with s the value's root, and on a jet the
    /// coefficients s_k = (x_k - sum_(0<i<k) s_i s_(k-i)) / (2 s_0), from (sum s_i h^i)^2 = x. A zero value gives
    /// infinite or NaN tangents and higher coefficients, as the root has no derivative there; a negative value gives
    /// NaN.
    fn sqrt(self) -> Self;
    /// coefficient k of `x.sqrt()` into coefficient k of `into`, from the root's coefficients 0..k - 1 already in
    /// `into`: bit for bit that of `x.sqrt()` when they are its (jets). On every other lane `x.sqrt()`.
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt_at(x: &Self, k: usize, into: &mut Self) {
        let _ = k;
        *into = x.sqrt()
    }
    /// The exponential: the value's (`DV::exp`, `QV::exp` and `crate::ov::OV::exp`, each lane bitwise the scalar
    /// function; `V8::exp` on the f64 values), each tangent t y with y the value's exponential, and on a jet the
    /// coefficients y_k = sum_(0<j<=k) j x_j y_(k-j) / k, from y' = x' y.
    fn exp(self) -> Self;
    /// coefficient k of `x.exp()` into coefficient k of `into`, from the exponential's coefficients 0..k - 1 already in
    /// `into`: bit for bit that of `x.exp()` when they are its (jets). On every other lane `x.exp()`.
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp_at(x: &Self, k: usize, into: &mut Self) {
        let _ = k;
        *into = x.exp()
    }
    /// The natural logarithm: the value's (`DV::ln`, `QV::ln` and `crate::ov::OV::ln`, each lane bitwise the scalar
    /// function; `V8::ln` on the f64 values), each tangent t / x, and on a jet the coefficients y_k = (k x_k -
    /// sum_(0<j<k) j y_j x_(k-j)) / (k x_0), from x y' = x'. A zero value gives -inf and infinite or NaN tangents and
    /// higher coefficients; a negative value gives NaN.
    fn ln(self) -> Self;
    /// coefficient k of `x.ln()` into coefficient k of `into`, from the logarithm's coefficients 0..k - 1 already in
    /// `into`: bit for bit that of `x.ln()` when they are its (jets). On every other lane `x.ln()`.
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln_at(x: &Self, k: usize, into: &mut Self) {
        let _ = k;
        *into = x.ln()
    }
    /// The rational power x^(p/q), q >= 1: the value's power (`DV::powr`, `QV::powr` and `crate::ov::OV::powr`, each
    /// lane bitwise the scalar power; `V8::powr` on the f64 values), each tangent t p y / (q x) with y the value's
    /// power, and on a jet the coefficients y_k = sum_(0<j<=k) (p j - q (k - j)) x_j y_(k-j) / (q k x_0), from q x y' =
    /// p x' y. A zero value gives infinite or NaN tangents and higher coefficients; a negative value gives NaN.
    fn powr(self, p: i32, q: u32) -> Self;
    /// coefficient k of `x.powr(p, q)` into coefficient k of `into`, from the power's coefficients 0..k - 1 already in
    /// `into`: bit for bit that of `x.powr(p, q)` when they are its (jets). On every other lane `x.powr(p, q)`.
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn powr_at(x: &Self, p: i32, q: u32, k: usize, into: &mut Self) {
        let _ = k;
        *into = x.powr(p, q)
    }
    /// coefficient k of `x.mulp(p)` into coefficient k of `into`, bit for bit, the other coefficients unchanged
    /// (jets); on every other lane `x.mulp(p)`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulp_at(x: &Self, p: &Self::P, k: usize, into: &mut Self) {
        let _ = k;
        *into = x.mulp(*p)
    }
    /// coefficient k of `from` into coefficient k of `into`, the others unchanged (jets); on every other lane `from`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn copy_at(from: &Self, k: usize, into: &mut Self) {
        let _ = k;
        *into = *from
    }
    /// number of tangents carried in the value's arithmetic (`tan_k`, `from_vt_n`): one on a dual lane with a
    /// tangent of its value's precision, N on `Dun<N>`, `Qun<N>` and `Oun<N>`, none on every other lane (jets; the f64
    /// tangents of `TAN_F64` lanes are `NT`'s)
    const NTD: usize = (Self::TANGENT && !Self::TAN_F64 && Self::NJ == 0) as usize;
    /// tangent k < NTD rounded to double-double; by default `tan()` for k = 0
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan_k(self, k: usize) -> DV<Self::S> {
        debug_assert!(k < Self::NTD.max(1), "tan_k: tangent {k} of {}", Self::NTD);
        self.tan()
    }
    /// value v and the tangents t (NTD of them), exactly; by default `from_vt` with t's first (zero when empty)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt_n(v: DV<Self::S>, t: &[DV<Self::S>]) -> Self {
        Self::from_vt(v, t.first().copied().unwrap_or_else(DV::zero))
    }
    /// f64 tangent k < NT (TAN_F64 lanes)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan64(self, _k: usize) -> V8<Self::S> {
        unreachable!("no f64 tangents")
    }
    /// set f64 tangent k < NT (TAN_F64 lanes)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn set_tan64(&mut self, _k: usize, _t: V8<Self::S>) {
        unreachable!("no f64 tangents")
    }
    /// the smallest side of a square for which `block_mul` is faster than its terms one by one, a power of two; 0
    /// where it is not, so that `crate::series::Relaxed` sums every term directly
    const BLOCK_MIN: usize = 0;
    /// Every product x_i y_j with i + j < acc.len() added into acc\[i + j\]: a square of a relaxed product
    /// (`crate::series::Relaxed`). By default term by term with `acc_mut`, each index's terms in the order of x's; on
    /// `DV`, `QV`, `crate::ov::OV` and their dual lanes `Du`, `Qu`, `Ou` by `crate::series::mullow`, accurate to the
    /// lane's precision relative to sum |x_i| |y_j|, with other bits than the terms' sum.
    fn block_mul(x: &[Self], y: &[Self], acc: &mut [Self::Acc]) {
        if x.is_empty() || y.is_empty() {
            return;
        }
        for (k, a) in acc.iter_mut().enumerate() {
            for i in k.saturating_sub(y.len() - 1)..x.len().min(k + 1) {
                Self::acc_mut(a, &x[i], &y[k - i]);
            }
        }
    }
}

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
            d: self.d.map(|x| -x),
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
            d: self.d.map(|d| d / s2),
        }
    }
    /// the exponential y of the value, each tangent d y, as `Du`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Dun {
            v: y,
            d: self.d.map(|d| d * y),
        }
    }
    /// the logarithm of the value, each tangent d / v, as `Du`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        Dun {
            v: self.v.ln(),
            d: self.d.map(|d| d / self.v),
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
            d: self.d.map(|d| d * c),
        }
    }
    const BLOCK_MIN: usize = 512;
    /// the squares of the relaxed products: the value's and each tangent's two by `crate::series::mullow`, as `Du`'s
    fn block_mul(x: &[Self], y: &[Self], acc: &mut [Self::Acc]) {
        crate::series::block_mul_dual_n::<S, DV<S>, Self, N>(x, y, acc, |u| (u.v, u.d))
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
            d: self.d.map(|x| x * c),
        }
    }
    /// value and tangents times an exact f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        Dun {
            v: self.v.mul_f(s),
            d: self.d.map(|x| x.mul_f(s)),
        }
    }
    /// value and tangents times a power of two, exactly
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        Dun {
            v: self.v.mul_pwr2(s),
            d: self.d.map(|x| x.mul_pwr2(s)),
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
            d: self.d.map(|x| x.bcast(j)),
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
            d: a.1.map(|x| x.finish()),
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

// ---------------------------------------------------------------------------------------------------------------
// quad-double value and tangent
// ---------------------------------------------------------------------------------------------------------------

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
        let d = QDotAcc::zero().add_prod(self.v, o.d).add_prod(self.d, o.v).finish();
        Qu { v: self.v * o.v, d }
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
            d: self.d.map(|x| -x),
        }
    }
}
impl<S: Simd, const N: usize> Mul for Qun<S, N> {
    type Output = Self;
    /// the product, each tangent v o.d + d o.v through the dot accumulator as `Qu`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul(self, o: Self) -> Self {
        let d = std::array::from_fn(|k| {
            QDotAcc::zero()
                .add_prod(self.v, o.d[k])
                .add_prod(self.d[k], o.v)
                .finish()
        });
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
            d: self.d.map(|d| d / s2),
        }
    }
    /// the exponential y of the value, each tangent d y, as `Qu`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Qun {
            v: y,
            d: self.d.map(|d| d * y),
        }
    }
    /// the logarithm of the value, each tangent d / v, as `Qu`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        Qun {
            v: self.v.ln(),
            d: self.d.map(|d| d / self.v),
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
            d: self.d.map(|d| d * c),
        }
    }
    const BLOCK_MIN: usize = 64;
    /// the squares of the relaxed products: the value's and each tangent's two by `crate::series::mullow`, as `Qu`'s
    fn block_mul(x: &[Self], y: &[Self], acc: &mut [Self::Acc]) {
        crate::series::block_mul_dual_n::<S, QV<S>, Self, N>(x, y, acc, |u| (u.v, u.d))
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
            d: self.d.map(|x| x * c),
        }
    }
    /// value and tangents times an exact f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        Qun {
            v: self.v.mul_f(s),
            d: self.d.map(|x| x.mul_f(s)),
        }
    }
    /// value and tangents times a power of two, exactly
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        Qun {
            v: self.v.mul_pwr2(s),
            d: self.d.map(|x| x.mul_pwr2(s)),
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
            d: self.d.map(|x| x.bcast(j)),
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
            d: a.1.map(|x| x.finish()),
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

// ---------------------------------------------------------------------------------------------------------------
// octo-double value and tangent
// ---------------------------------------------------------------------------------------------------------------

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
/// in the same order), so tangent k is bit for bit the tangent of an `Ou` evaluation seeded as tangent k, and the
/// value bit for bit its value. Constants and inputs enter as double-double as for `Ou`; the octo-double value and
/// tangents are built and read through `Tangents`.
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
            d: self.d.map(|x| -x),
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
            d: self.d.map(|d| d.div_by(s2, r)),
        }
    }
    /// the exponential y of the value, each tangent d y, as `Ou`'s
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Oun {
            v: y,
            d: self.d.map(|d| d * y),
        }
    }
    /// the logarithm of the value, each tangent d / v, as `Ou`'s, the quotients sharing v's divisor
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        let r = self.v.c[0].divisor();
        Oun {
            v: self.v.ln(),
            d: self.d.map(|d| d.div_by(self.v, r)),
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
            d: self.d.map(|d| d * c),
        }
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
            d: self.d.map(|x| x.mul_dv(c)),
        }
    }
    /// value and tangents times an exact f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        Oun {
            v: self.v.mul_f(s),
            d: self.d.map(|x| x.mul_f(s)),
        }
    }
    /// value and tangents times a power of two, exactly
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        Oun {
            v: self.v.mul_pwr2(s),
            d: self.d.map(|x| x.mul_pwr2(s)),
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
            d: self.d.map(|x| x.bcast(j)),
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
            d: a.1.map(|x| x.finish()),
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

/// A dual lane whose value and tangents are in one lane type `V` (double-double for `Du` and `Dun<N>`, quad-double for
/// `Qu` and `Qun<N>`, octo-double for `Ou` and `Oun<N>`): built from them exactly and read back exactly, for code
/// that seeds several tangents at once (a Jacobian's columns)
pub trait Tangents: Lane {
    /// the lane type of the value and of each tangent
    type V: Lane<S = Self::S>;
    /// value v and tangents t (`NTD` of them, zero past t), exactly
    fn from_tangents(v: Self::V, t: &[Self::V]) -> Self;
    /// the value
    fn value(&self) -> Self::V;
    /// tangent k < `NTD`
    fn tangent(&self, k: usize) -> Self::V;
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

// ---------------------------------------------------------------------------------------------------------------
// plain f64 lanes
// ---------------------------------------------------------------------------------------------------------------

/// 8 lanes of plain f64 (values).
#[derive(Clone, Copy, Debug)]
pub struct F8<S: Simd>(pub V8<S>);

impl<S: Simd> Add for F8<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn add(self, o: F8<S>) -> F8<S> {
        F8(self.0.add(o.0))
    }
}
impl<S: Simd> Sub for F8<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sub(self, o: F8<S>) -> F8<S> {
        F8(self.0.sub(o.0))
    }
}
impl<S: Simd> Neg for F8<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> F8<S> {
        F8(self.0.neg())
    }
}
impl<S: Simd> Mul for F8<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul(self, o: F8<S>) -> F8<S> {
        F8(self.0.mul(o.0))
    }
}
impl<S: Simd> Div for F8<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn div(self, o: F8<S>) -> F8<S> {
        F8(self.0.div(o.0))
    }
}

impl<S: Simd> Lane for F8<S> {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        F8(self.0.sqrt())
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        F8(self.0.exp())
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        F8(self.0.ln())
    }
    fn powr(self, p: i32, q: u32) -> Self {
        F8(self.0.powr(p, q))
    }
    type S = S;
    type Acc = V8<S>;
    dd_param!();
    const TANGENT: bool = false;
    const VAL_F64: bool = true;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        F8(V8::zero())
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<S>) -> Self {
        F8(c.hi)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn splat(x: DD) -> Self {
        F8(V8::splat(x.hi))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<S>) -> Self {
        F8(self.0.mul(c.hi))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn muls(self, s: DD) -> Self {
        F8(self.0.mul(V8::splat(s.hi)))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        F8(self.0.mul(V8::splat(s)))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        debug_assert!(crate::dd::is_pwr2(s), "mul_pwr2: {s} is not a power of two");
        F8(self.0.mul(V8::splat(s)))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<S>) -> Self {
        F8(self.0.add(c.hi))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        F8(self.0.bcast(j))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn val(self) -> DV<S> {
        DV {
            hi: self.0,
            lo: V8::zero(),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan(self) -> DV<S> {
        DV::zero()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt(v: DV<S>, _t: DV<S>) -> Self {
        F8(v.hi)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> V8<S> {
        V8::zero()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: V8<S>, x: Self, y: Self) -> V8<S> {
        x.0.fma(y.0, a)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc(a: V8<S>, x: Self, c: DV<S>) -> V8<S> {
        x.0.fma(c.hi, a)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc1(a: V8<S>, x: Self) -> V8<S> {
        a.add(x.0)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin(a: V8<S>) -> Self {
        F8(a)
    }
}

/// Forward-mode dual number over plain f64 lanes.
#[derive(Clone, Copy, Debug)]
pub struct Fu<S: Simd> {
    pub v: V8<S>,
    pub d: V8<S>,
}

impl<S: Simd> Add for Fu<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn add(self, o: Fu<S>) -> Fu<S> {
        Fu {
            v: self.v.add(o.v),
            d: self.d.add(o.d),
        }
    }
}
impl<S: Simd> Sub for Fu<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sub(self, o: Fu<S>) -> Fu<S> {
        Fu {
            v: self.v.sub(o.v),
            d: self.d.sub(o.d),
        }
    }
}
impl<S: Simd> Neg for Fu<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> Fu<S> {
        Fu {
            v: self.v.neg(),
            d: self.d.neg(),
        }
    }
}
impl<S: Simd> Mul for Fu<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul(self, o: Fu<S>) -> Fu<S> {
        Fu {
            v: self.v.mul(o.v),
            d: self.v.fma(o.d, self.d.mul(o.v)),
        }
    }
}
impl<S: Simd> Div for Fu<S> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn div(self, o: Fu<S>) -> Fu<S> {
        // (d - q o.d) / o.v, with d - q o.d as one fused operation (negated q o.d - d)
        // both divisions by o.v share its divisor (on AVX-512 its reciprocal)
        let r = o.v.divisor();
        let q = self.v.div_by(r);
        Fu {
            v: q,
            d: V8::zero().sub(q.fms(o.d, self.d)).div_by(r),
        }
    }
}

impl<S: Simd> Lane for Fu<S> {
    /// the root s of the value, the tangent d / (2 s), in f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        let s = self.v.sqrt();
        Fu {
            v: s,
            d: self.d.div(s.add(s)),
        }
    }
    /// the exponential y of the value, the tangent d y, in f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Fu { v: y, d: self.d.mul(y) }
    }
    /// the logarithm of the value, the tangent d / v, in f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        Fu {
            v: self.v.ln(),
            d: self.d.div(self.v),
        }
    }
    /// the power y of the value, the tangent d p y / (q v), in f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn powr(self, p: i32, q: u32) -> Self {
        let y = self.v.powr(p, q);
        let c = y.div(self.v).mul(V8::splat(p as f64 / q as f64));
        Fu { v: y, d: self.d.mul(c) }
    }
    type S = S;
    type Acc = (V8<S>, V8<S>);
    dd_param!();
    const TANGENT: bool = true;
    const VAL_F64: bool = true;
    const TAN_F64: bool = true;
    const NT: usize = 1;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan64(self, _k: usize) -> V8<S> {
        self.d
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn set_tan64(&mut self, _k: usize, t: V8<S>) {
        self.d = t;
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        Fu {
            v: V8::zero(),
            d: V8::zero(),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<S>) -> Self {
        Fu { v: c.hi, d: V8::zero() }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn splat(x: DD) -> Self {
        Fu {
            v: V8::splat(x.hi),
            d: V8::zero(),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<S>) -> Self {
        Fu {
            v: self.v.mul(c.hi),
            d: self.d.mul(c.hi),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn muls(self, s: DD) -> Self {
        let c = V8::splat(s.hi);
        Fu {
            v: self.v.mul(c),
            d: self.d.mul(c),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        let c = V8::splat(s);
        Fu {
            v: self.v.mul(c),
            d: self.d.mul(c),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        debug_assert!(crate::dd::is_pwr2(s), "mul_pwr2: {s} is not a power of two");
        let c = V8::splat(s);
        Fu {
            v: self.v.mul(c),
            d: self.d.mul(c),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<S>) -> Self {
        Fu {
            v: self.v.add(c.hi),
            d: self.d,
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        Fu {
            v: self.v.bcast(j),
            d: self.d.bcast(j),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn val(self) -> DV<S> {
        DV {
            hi: self.v,
            lo: V8::zero(),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan(self) -> DV<S> {
        DV {
            hi: self.d,
            lo: V8::zero(),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt(v: DV<S>, t: DV<S>) -> Self {
        Fu { v: v.hi, d: t.hi }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> Self::Acc {
        (V8::zero(), V8::zero())
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: Self::Acc, x: Self, y: Self) -> Self::Acc {
        (x.v.fma(y.v, a.0), x.d.fma(y.v, x.v.fma(y.d, a.1)))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc(a: Self::Acc, x: Self, c: DV<S>) -> Self::Acc {
        (x.v.fma(c.hi, a.0), x.d.fma(c.hi, a.1))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc1(a: Self::Acc, x: Self) -> Self::Acc {
        (a.0.add(x.v), a.1.add(x.d))
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin(a: Self::Acc) -> Self {
        Fu { v: a.0, d: a.1 }
    }
}

/// Dual number with a double-double value and N plain-f64 tangents: the base trajectory to double-double accuracy,
/// computed once for N Jacobian columns.
#[derive(Clone, Copy, Debug)]
pub struct Dtn<S: Simd, const N: usize> {
    pub v: DV<S>,
    pub d: [V8<S>; N],
}

impl<S: Simd, const N: usize> Add for Dtn<S, N> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn add(self, o: Self) -> Self {
        let mut d = self.d;
        for i in 0..N {
            d[i] = self.d[i].add(o.d[i]);
        }
        Dtn { v: self.v + o.v, d }
    }
}
impl<S: Simd, const N: usize> Sub for Dtn<S, N> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sub(self, o: Self) -> Self {
        let mut d = self.d;
        for i in 0..N {
            d[i] = self.d[i].sub(o.d[i]);
        }
        Dtn { v: self.v - o.v, d }
    }
}
impl<S: Simd, const N: usize> Neg for Dtn<S, N> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> Self {
        let mut d = self.d;
        for i in 0..N {
            d[i] = self.d[i].neg();
        }
        Dtn { v: -self.v, d }
    }
}
impl<S: Simd, const N: usize> Mul for Dtn<S, N> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul(self, o: Self) -> Self {
        let mut d = self.d;
        for i in 0..N {
            d[i] = self.v.hi.fma(o.d[i], self.d[i].mul(o.v.hi));
        }
        Dtn { v: self.v * o.v, d }
    }
}
impl<S: Simd, const N: usize> Div for Dtn<S, N> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn div(self, o: Self) -> Self {
        // d_i = (d_i - q o.d_i) / o.v, as in Fu
        let q = self.v / o.v;
        let mut d = self.d;
        for i in 0..N {
            d[i] = V8::zero().sub(q.hi.fms(o.d[i], self.d[i])).div(o.v.hi);
        }
        Dtn { v: q, d }
    }
}

impl<S: Simd, const N: usize> Lane for Dtn<S, N> {
    /// the root s of the value, each f64 tangent d_i / (2 s.hi), as `Dtn`'s quotient forms its tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        let s = self.v.sqrt();
        let r = s.hi.add(s.hi).divisor();
        Dtn {
            v: s,
            d: self.d.map(|d| d.div_by(r)),
        }
    }
    /// the exponential y of the value, each f64 tangent d_i y.hi, as `Dtn`'s product forms its tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Dtn {
            v: y,
            d: self.d.map(|d| d.mul(y.hi)),
        }
    }
    /// the logarithm of the value, each f64 tangent d_i / v.hi, as `Dtn`'s quotient forms its tangents
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        let r = self.v.hi.divisor();
        Dtn {
            v: self.v.ln(),
            d: self.d.map(|d| d.div_by(r)),
        }
    }
    /// the power y of the value, each f64 tangent d_i times the f64 factor p y / (q v)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn powr(self, p: i32, q: u32) -> Self {
        let y = self.v.powr(p, q);
        let c = ((y / self.v) * DV::splat(DD::from_ratio(p as i64, q as u64))).hi;
        Dtn {
            v: y,
            d: self.d.map(|d| d.mul(c)),
        }
    }
    type S = S;
    type Acc = (DDotAcc<S>, [V8<S>; N]);
    dd_param!();
    const TANGENT: bool = true;
    const TAN_F64: bool = true;
    const NT: usize = N;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        Dtn {
            v: DV::zero(),
            d: [V8::zero(); N],
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<S>) -> Self {
        Dtn {
            v: c,
            d: [V8::zero(); N],
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<S>) -> Self {
        Dtn {
            v: self.v * c,
            d: self.d.map(|x| x.mul(c.hi)),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        let c = V8::splat(s);
        Dtn {
            v: self.v.mul_f(s),
            d: self.d.map(|x| x.mul(c)),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        let c = V8::splat(s);
        Dtn {
            v: self.v.mul_pwr2(s),
            d: self.d.map(|x| x.mul(c)),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<S>) -> Self {
        Dtn {
            v: self.v + c,
            d: self.d,
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        Dtn {
            v: self.v.bcast(j),
            d: self.d.map(|x| x.bcast(j)),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn val(self) -> DV<S> {
        self.v
    }
    /// the first tangent
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan(self) -> DV<S> {
        DV {
            hi: self.d[0],
            lo: V8::zero(),
        }
    }
    /// value v, first tangent t, the others zero
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt(v: DV<S>, t: DV<S>) -> Self {
        let mut d = [V8::zero(); N];
        d[0] = t.hi;
        Dtn { v, d }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> Self::Acc {
        (DDotAcc::zero(), [V8::zero(); N])
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: Self::Acc, x: Self, y: Self) -> Self::Acc {
        let mut d = a.1;
        for i in 0..N {
            d[i] = x.v.hi.fma(y.d[i], x.d[i].fma(y.v.hi, a.1[i]));
        }
        (a.0.add_prod(x.v, y.v), d)
    }
    /// `acc` in place: the same operations on each tangent and the value
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_mut(a: &mut Self::Acc, x: &Self, y: &Self) {
        for i in 0..N {
            a.1[i] = x.v.hi.fma(y.d[i], x.d[i].fma(y.v.hi, a.1[i]));
        }
        a.0 = a.0.add_prod(x.v, y.v);
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc(a: Self::Acc, x: Self, c: DV<S>) -> Self::Acc {
        let mut d = a.1;
        for i in 0..N {
            d[i] = x.d[i].fma(c.hi, a.1[i]);
        }
        (a.0.add_prod(x.v, c), d)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc1(a: Self::Acc, x: Self) -> Self::Acc {
        let mut d = a.1;
        for i in 0..N {
            d[i] = a.1[i].add(x.d[i]);
        }
        (a.0.add(x.v), d)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin(a: Self::Acc) -> Self {
        Dtn {
            v: a.0.finish(),
            d: a.1,
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan64(self, k: usize) -> V8<S> {
        self.d[k]
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn set_tan64(&mut self, k: usize, t: V8<S>) {
        self.d[k] = t;
    }
}

/// Dual number with a plain-f64 value and N plain-f64 tangents (Fu with N columns per evaluation).
#[derive(Clone, Copy, Debug)]
pub struct Fun<S: Simd, const N: usize> {
    pub v: V8<S>,
    pub d: [V8<S>; N],
}

impl<S: Simd, const N: usize> Add for Fun<S, N> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn add(self, o: Self) -> Self {
        let mut d = self.d;
        for i in 0..N {
            d[i] = self.d[i].add(o.d[i]);
        }
        Fun { v: self.v.add(o.v), d }
    }
}
impl<S: Simd, const N: usize> Sub for Fun<S, N> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sub(self, o: Self) -> Self {
        let mut d = self.d;
        for i in 0..N {
            d[i] = self.d[i].sub(o.d[i]);
        }
        Fun { v: self.v.sub(o.v), d }
    }
}
impl<S: Simd, const N: usize> Neg for Fun<S, N> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn neg(self) -> Self {
        Fun {
            v: self.v.neg(),
            d: self.d.map(|x| x.neg()),
        }
    }
}
impl<S: Simd, const N: usize> Mul for Fun<S, N> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul(self, o: Self) -> Self {
        let mut d = self.d;
        for i in 0..N {
            d[i] = self.v.fma(o.d[i], self.d[i].mul(o.v));
        }
        Fun { v: self.v.mul(o.v), d }
    }
}
impl<S: Simd, const N: usize> Div for Fun<S, N> {
    type Output = Self;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn div(self, o: Self) -> Self {
        // the N + 1 divisions by o.v share its divisor (on AVX-512 its reciprocal)
        let r = o.v.divisor();
        let q = self.v.div_by(r);
        let mut d = self.d;
        for i in 0..N {
            d[i] = V8::zero().sub(q.fms(o.d[i], self.d[i])).div_by(r);
        }
        Fun { v: q, d }
    }
}

impl<S: Simd, const N: usize> Lane for Fun<S, N> {
    /// the root s of the value, each tangent d_i / (2 s), in f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn sqrt(self) -> Self {
        let s = self.v.sqrt();
        let r = s.add(s).divisor();
        Fun {
            v: s,
            d: self.d.map(|d| d.div_by(r)),
        }
    }
    /// the exponential y of the value, each tangent d_i y, in f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn exp(self) -> Self {
        let y = self.v.exp();
        Fun {
            v: y,
            d: self.d.map(|d| d.mul(y)),
        }
    }
    /// the logarithm of the value, each tangent d_i / v, in f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn ln(self) -> Self {
        let r = self.v.divisor();
        Fun {
            v: self.v.ln(),
            d: self.d.map(|d| d.div_by(r)),
        }
    }
    /// the power y of the value, each tangent d_i p y / (q v), in f64
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn powr(self, p: i32, q: u32) -> Self {
        let y = self.v.powr(p, q);
        let c = y.div(self.v).mul(V8::splat(p as f64 / q as f64));
        Fun {
            v: y,
            d: self.d.map(|d| d.mul(c)),
        }
    }
    type S = S;
    type Acc = (V8<S>, [V8<S>; N]);
    dd_param!();
    const TANGENT: bool = true;
    const VAL_F64: bool = true;
    const TAN_F64: bool = true;
    const NT: usize = N;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn zero() -> Self {
        Fun {
            v: V8::zero(),
            d: [V8::zero(); N],
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn cst(c: DV<S>) -> Self {
        Fun {
            v: c.hi,
            d: [V8::zero(); N],
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn splat(x: DD) -> Self {
        Fun {
            v: V8::splat(x.hi),
            d: [V8::zero(); N],
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulc(self, c: DV<S>) -> Self {
        Fun {
            v: self.v.mul(c.hi),
            d: self.d.map(|x| x.mul(c.hi)),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn muls(self, s: DD) -> Self {
        let c = V8::splat(s.hi);
        Fun {
            v: self.v.mul(c),
            d: self.d.map(|x| x.mul(c)),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mulf(self, s: f64) -> Self {
        let c = V8::splat(s);
        Fun {
            v: self.v.mul(c),
            d: self.d.map(|x| x.mul(c)),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn mul_pwr2(self, s: f64) -> Self {
        debug_assert!(crate::dd::is_pwr2(s), "mul_pwr2: {s} is not a power of two");
        let c = V8::splat(s);
        Fun {
            v: self.v.mul(c),
            d: self.d.map(|x| x.mul(c)),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn addc(self, c: DV<S>) -> Self {
        Fun {
            v: self.v.add(c.hi),
            d: self.d,
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn bcast(self, j: usize) -> Self {
        Fun {
            v: self.v.bcast(j),
            d: self.d.map(|x| x.bcast(j)),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn val(self) -> DV<S> {
        DV {
            hi: self.v,
            lo: V8::zero(),
        }
    }
    /// the first tangent
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan(self) -> DV<S> {
        DV {
            hi: self.d[0],
            lo: V8::zero(),
        }
    }
    /// value v, first tangent t, the others zero
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_vt(v: DV<S>, t: DV<S>) -> Self {
        let mut d = [V8::zero(); N];
        d[0] = t.hi;
        Fun { v: v.hi, d }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc0() -> Self::Acc {
        (V8::zero(), [V8::zero(); N])
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc(a: Self::Acc, x: Self, y: Self) -> Self::Acc {
        let mut d = a.1;
        for i in 0..N {
            d[i] = x.v.fma(y.d[i], x.d[i].fma(y.v, a.1[i]));
        }
        (x.v.fma(y.v, a.0), d)
    }
    /// `acc` in place: the same operations on each tangent and the value
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_mut(a: &mut Self::Acc, x: &Self, y: &Self) {
        for i in 0..N {
            a.1[i] = x.v.fma(y.d[i], x.d[i].fma(y.v, a.1[i]));
        }
        a.0 = x.v.fma(y.v, a.0);
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc(a: Self::Acc, x: Self, c: DV<S>) -> Self::Acc {
        let mut d = a.1;
        for i in 0..N {
            d[i] = x.d[i].fma(c.hi, a.1[i]);
        }
        (x.v.fma(c.hi, a.0), d)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc1(a: Self::Acc, x: Self) -> Self::Acc {
        let mut d = a.1;
        for i in 0..N {
            d[i] = a.1[i].add(x.d[i]);
        }
        (a.0.add(x.v), d)
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn fin(a: Self::Acc) -> Self {
        Fun { v: a.0, d: a.1 }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn tan64(self, k: usize) -> V8<S> {
        self.d[k]
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn set_tan64(&mut self, k: usize, t: V8<S>) {
        self.d[k] = t;
    }
}

// ---------------------------------------------------------------------------------------------------------------
// counting lanes
// ---------------------------------------------------------------------------------------------------------------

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
