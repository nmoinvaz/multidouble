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
use crate::dv::DV;
use crate::ov::OV;
use crate::qv::QV;
use crate::simd::Simd;
use crate::v8::V8;
use std::ops::{Add, Div, Mul, Neg, Sub};

mod counted;
mod double;
mod octo;
mod plain;
mod quad;

pub(crate) use counted::count_n;
pub use counted::{op, take_counts, Counted, COUNTED_OPS};
pub use double::{Dc, Du, Dun};
pub use octo::{Ou, Oun};
pub use plain::{Dtn, Fu, Fun, F8};
pub use quad::{Qu, Qun};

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
    /// `crate::field::DMat::use_halves`' products on the f64 lanes: each lane vector's mirror taken with its lanes in
    /// order, not reversed
    pub const DMAT_HALVES: u32 = 7;
    /// `crate::field::DMat::use_fft`'s products on the f64 lanes: the forward 8-point DFT's odd twiddles 1 and 3 of
    /// the inverse direction
    pub const DMAT_FFT: u32 = 8;
    /// `crate::field::Middles`: the products of x's order 1 left out of the terms formed ahead
    pub const JET_MIDDLE: u32 = 9;
    /// number of ids
    pub const N: u32 = 9;
    /// the mutations' descriptions, by id
    pub const NAMES: [&str; N as usize + 1] = [
        "none",
        "octo-double jet product: last convolution term dropped",
        "octo-double jet solve: residual at the iterate rounded to quad-double",
        "octo-double dual product: tangent term d o.v dropped",
        "split order-k Cauchy sum: last lane vector moved by an ulp",
        "jet times an f64 to order k: coefficient k left unweighted",
        "f64 lanes' matrix product: last lane vector moved by an ulp",
        "f64 lanes' product by a matrix's halves: mirror lanes not reversed",
        "f64 lanes' product by FFTs: forward 8-point twiddles of the inverse direction",
        "sums of a jet recurrence: the products of x's order 1 left out of the middle terms",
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

/// `d.map(f)` over a lane's tangents as a loop: the same operations, without `array::map`, which the compiler leaves
/// out of line for arrays of several vectors and copies through memory
#[inline(always)]
pub(crate) fn map_t<T: Copy, const N: usize>(d: &[T; N], f: impl Fn(T) -> T) -> [T; N] {
    let mut o = *d;
    for (oi, &di) in o.iter_mut().zip(d) {
        *oi = f(di);
    }
    o
}

/// `a.map(f)` from accumulators to values as a loop, as `map_t`
#[inline(always)]
pub(crate) fn map_fin<A: Copy, T: Copy, const N: usize>(a: &[A; N], zero: T, f: impl Fn(A) -> T) -> [T; N] {
    let mut o = [zero; N];
    for (oi, &ai) in o.iter_mut().zip(a) {
        *oi = f(ai);
    }
    o
}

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
    /// a jet's coefficients, the lowest order first, borrowed in the precision they are kept in; none on every other
    /// lane, `Counted` included
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn coefs(&self) -> Coefs<'_, Self::S> {
        Coefs::None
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
    /// a + x c into a, with the accumulator, x and c borrowed: bitwise `accc`, without the copies of the accumulator
    /// and x around an accumulation step that runs out of line (`QV`, `Qu` and `Qun` through
    /// `QDotAcc::add_prod_mut`). The default is `accc`.
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc_mut(a: &mut Self::Acc, x: &Self, c: &DV<Self::S>) {
        *a = Self::accc(*a, *x, *c);
    }
    /// whether `acc_terms` and `accc_terms` run a sum as one step (`QV`, `Qu`): `crate::field::DMat::apply_dd` then
    /// forms each lane vector's sum on its own, and otherwise advances the B sums together, column by column
    const SUM_STEP: bool = false;
    /// `acc_mut` on the terms `xy(j)`, j = lo..=hi in that order: bitwise that loop, the default. `QV` and `Qu` run
    /// the loop as one `Simd::hot` step with each product's step inlined in it, so that where the compiler keeps
    /// the step out of line (NEON, SSE2, portable) one call per sum remains, not one per term.
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_terms<'a>(a: &mut Self::Acc, lo: usize, hi: usize, xy: impl Fn(usize) -> (&'a Self, &'a Self))
    where
        Self: 'a,
    {
        for j in lo..=hi {
            let (x, y) = xy(j);
            Self::acc_mut(a, x, y);
        }
    }
    /// `accc_mut` on the terms `xc(j)`, j = 0..n in that order, as `acc_terms`
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc_terms<'a>(a: &mut Self::Acc, n: usize, xc: impl Fn(usize) -> (Self, &'a DV<Self::S>))
    where
        Self::S: 'a,
    {
        for j in 0..n {
            let (x, c) = xc(j);
            Self::accc_mut(a, &x, c);
        }
    }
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
    /// `DV`, `QV`, `crate::ov::OV` and their dual lanes `Du`, `Dun`, `Qu`, `Qun`, `Ou` and `Oun` by
    /// `crate::series::mullow`, accurate to the lane's precision relative to sum |x_i| |y_j|, with other bits than the
    /// terms' sum.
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
    /// `block_mul` of a square whose factor `fixed` the next squares of its side share (`crate::series::Relaxed`'s): on
    /// `DV`, `QV`, `crate::ov::OV` and their dual lanes `Du`, `Dun`, `Qu`, `Qun`, `Ou` and `Oun` that factor's
    /// transforms (a dual lane's value and tangents) are kept in `kept` and used again by the next square whose factor
    /// has the same parts and plan, and a dual lane's other value from one of its products to the next, with
    /// `block_mul`'s bits. By default `block_mul`.
    fn block_mul_kept(
        x: &[Self],
        y: &[Self],
        acc: &mut [Self::Acc],
        kept: &mut crate::series::Kept,
        fixed: crate::series::Fixed,
    ) {
        let _ = (kept, fixed);
        Self::block_mul(x, y, acc)
    }
}

/// A jet's coefficients (`Lane::coefs`): double-double on `crate::jet::Jet<N>`, quad-double on `crate::jet::QJet<N>`
/// and octo-double on `crate::jet::OJet<N>`
#[derive(Clone, Copy)]
pub enum Coefs<'a, S: Simd> {
    None,
    D(&'a [DV<S>]),
    Q(&'a [QV<S>]),
    O(&'a [OV<S>]),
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
