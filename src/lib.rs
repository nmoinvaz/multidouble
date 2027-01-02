//! Double-double, quad-double and octo-double floating-point arithmetic, scalar and on 8-lane SIMD vectors.
//!
//! A double-double is an unevaluated sum `hi + lo` of two `f64` (about 32 significant digits); a quad-double is a sum
//! of four (about 64 digits), an octo-double of eight (about 126 digits). The lane types run the same algorithms on 8
//! values at once, with **bitwise the same results per lane** as the scalar types, on every backend:
//!
//! * [`v8::V8`]: 8 `f64` in one AVX-512 register, two AVX2 registers, four SSE2 or four NEON registers, or a plain
//!   array (the cargo feature `portable` forces it), with fused multiply-add throughout.
//! * [`simd`]: the backends behind `V8`. [`simd::dispatch`] runs code written once over the backend on the best one
//!   the CPU has, detected at run time; [`native`] has the lane types on the backend the build's target features
//!   select at compile time.
//! * [`dd::DD`] scalar and [`dv::DV`] 8-lane double-double; [`dv::DDotAcc`] a sum-of-products accumulator.
//! * [`qd::QD`] scalar and [`qv::QV`] 8-lane quad-double (the algorithms of Hida, Li and Bailey's QD library, with
//!   three repairs), exact decimal parsing and printing;
//!   [`qd::QdAcc`] and [`qv::QDotAcc`] accumulators.
//! * [`od::OD`] scalar and [`ov::OV`] 8-lane octo-double (QD's algorithms carried to eight parts, written once for
//!   both), with [`od::OdAcc`] and [`ov::ODotAcc`] accumulators; `OV` is a [`dual::Lane`].
//! * [`trig`]: `sin`, `cos`, `tan` and `sin_cos` of [`dd::DD`], [`qd::QD`] and [`od::OD`], reducing by pi/2 to 1216
//!   fraction bits with the bits of exact integer arithmetic for |x_0| up to 2^52, and of their lanes [`dv::DV`],
//!   [`qv::QV`] and [`ov::OV`], each lane bitwise the scalar function of its value.
//! * [`exact`]: exact dyadic and decimal arithmetic, the reference the tests compare against.
//! * [`big::Big`]: a binary floating-point number of N 64-bit limbs (128 to 1216 bits) with an `i64` exponent, in integer
//!   arithmetic only, correctly rounded `+ - * /` and `sqrt`, an accumulator ([`big::BigAcc`]) that keeps each product at
//!   full length and rounds a sum of products once, and [`real::Real`] for [`ser::Ser`].
//! * [`ball`]: ball arithmetic on double-double numbers ([`ball::Ball`], a midpoint and a radius), whose results
//!   contain the exact ones, from the proved error bounds of the double-double algorithms: the arithmetic of
//!   computer-assisted proofs.
//! * [`any_order`]: how the constructors `QD::new`, `OD::new` and `OV::new` take their parts in any order, and the
//!   controls' mutations of the constructors.
//! * [`explog`]: `exp` and `ln` of [`dd::DD`], [`qd::QD`] and [`od::OD`], and of their lanes [`dv::DV`], [`qv::QV`]
//!   and [`ov::OV`] with each lane's bits; [`v8::V8`]'s by the double-double functions, rounded. Every lane type
//!   takes them with its tangents or Taylor coefficients ([`dual::Lane::exp`], [`dual::Lane::ln`]). `sinh` and `cosh`
//!   of [`dd::DD`] and [`dv::DV`].
//! * [`precision`]: one trait, [`precision::Precision`], over double-double ([`precision::Double`]), quad-double
//!   ([`precision::Quad`]) and octo-double ([`precision::Octo`]), naming each kind of type once and delegating to
//!   each precision's own methods, so code written once gives bitwise the results of the code written for one
//!   precision.
//! * [`real`]: one number trait, [`real::Real`], over `f64`, [`dd::DD`], [`qd::QD`] and [`od::OD`] (zero, one,
//!   `from_f64`, `recip`, `sqrt`, `exp`, `ln`, correctly rounded `recip_int` and `from_ratio`, the Cauchy sum through
//!   the type's accumulator, decimal parsing and printing, the unit roundoff under each of its three conventions),
//!   separate from [`precision::Precision`], whose scalar has only the four operations.
//! * [`dual`]: forward-mode dual numbers over these lanes ([`dual::Du`] double-double value and tangent,
//!   [`dual::Dun`] the same with N double-double tangents, [`dual::Dtn`] a double-double value with N f64 tangents,
//!   [`dual::Qu`] quad-double value and tangent, [`dual::Qun`] the same with N tangents,
//!   [`dual::Ou`] octo-double value and tangent, [`dual::Dc`] a double-double value with a complex tangent, and f64
//!   variants), behind the [`dual::Lane`] trait, so one generic code gives values and exact derivatives;
//!   [`dual::Counted`] counts the operations of such code.
//! * [`pack`]: packed storage of double-double, quad-double and octo-double values, lossless and in fewer bits.
//! * [`jet`]: truncated power series over these lanes, in double-double ([`jet::Jet`]), quad-double ([`jet::QJet`])
//!   and octo-double ([`jet::OJet`]), with their scalar parameter arithmetic ([`jet::Series`], [`jet::QSeries`],
//!   [`jet::OSeries`]): one generic code gives its own Taylor coefficients in a parameter.
//! * [`field`]: 8 B values of a lane type as B lane vectors ([`field::Fl`]), with Cauchy products, Horner evaluation,
//!   a constant double-double matrix applied to them ([`field::DMat`]), solves with a `DDLu`, refined in the lane
//!   type ([`field::FieldSolve`]), and an early end of a series for the tangents ([`field::TangentTail`]): the
//!   arithmetic of power-series methods.
//! * [`powr`]: rational powers x^(p/q) of double-, quad- and octo-double numbers and of their vectors' lanes, from a
//!   root by `exp`, `ln` and a Newton step.
//! * [`recip`]: ratios of integers p/q correctly rounded to up to eight parts by exact integer arithmetic
//!   ([`recip::ratio_parts`], [`recip::recip_parts`]), as `DD::recip_int`, `QD::recip_int`, `OD::recip_int` and
//!   `from_ratio`, the lanes' `recip_int` and `mul_recip`: constants such as 1/k in each precision's own rounding.
//! * [`ser`]: a scalar truncated power series over [`real::Real`] ([`ser::Ser`], K coefficients and a count of the
//!   leading nonzero ones): `add`, `sub`, `neg`, `scale`, `mul`, `recip`, `div`, `powi`, `sqrt`, `eval` and
//!   [`ser::taylor_shift`], the Cauchy sums through the type's accumulator.
//! * [`series`]: products of power series of double-, quad- and octo-double lanes, the truncated product of two known
//!   series by block scaling and exact integer convolution ([`series::mullow`]) and the relaxed product of two series
//!   whose coefficients become known one order at a time ([`series::Relaxed`]), with the squares of earlier
//!   coefficients formed by [`dual::Lane::block_mul`].
//! * [`linalg`]: dense LU with partial pivoting in double-double (and blocked in f64 for mixed precision) and in
//!   quad-double ([`linalg::QDLu`], for systems too ill-conditioned for double-double) and in octo-double
//!   ([`linalg::ODLu`], for those too ill-conditioned for quad-double), solves,
//!   transpose solves, solves refined to quad-double and Gram matrices, the sign and log-determinant of a real matrix
//!   ([`linalg::DDLu::logdet`], [`linalg::QDLu::logdet`]) and the determinant of a complex one
//!   ([`linalg::clu_logdet`]); the LU of a complex double-double block upper Hessenberg matrix with dense borders
//!   ([`linalg::HessenbergCLu`]); [`linalg::lu_rect_f64`], the f64 LU of the
//!   first columns of a rectangular block (the step of a block LU), and [`linalg::StaircaseLu`], the LU of a staircase
//!   system with global parameters (the Newton system of multiple shooting) built from those steps.
//! * [`dot`]: double-double dot products, matrix-vector products and matrix products ([`dot::dd_dot`],
//!   [`dot::dd_matvec`], [`dot::dd_matmul`]), by default each sum rounded once to double-double, the matrix products'
//!   from 128 up by Ozaki scheme II, the same bits on every backend.
//! * [`dense`]: the inverse ([`dense::inv`]), the solution of a square system ([`dense::solve`]), least squares by
//!   Householder QR with (A^T A)^-1 ([`dense::lstsq`]) and the eigensystem of a symmetric matrix by cyclic Jacobi
//!   ([`dense::eigh`]) in double-double, corrected with quad-double residuals and serial in a fixed order, so that they
//!   keep double-double accuracy while cond(A) 2^-104 is well below one and give the same bits on every machine.
//!
//! All operations are IEEE round-to-nearest with no reassociation, which the error-free transformations need.
//!
//! The cargo feature `f128` adds conversions between `f128` and [`dd::DD`] and [`qd::QD`]. It needs a nightly
//! compiler, as `f128` is unstable.
//!
//! ```
//! use multidouble::dd::DD;
//! use multidouble::qd::QD;
//!
//! let third = DD::from_f64(1.0) / DD::from_f64(3.0);
//! assert!(((third * DD::from_f64(3.0)) - DD::from_f64(1.0)).to_f64().abs() < 1e-31);
//!
//! let x: QD = "1.41421356237309504880168872420969807856967187537694807317667973799".parse().unwrap();
//! assert!((x * x - QD::from_f64(2.0)).to_f64().abs() < 1e-62);
//! ```
// Numerical kernels index several arrays with one loop variable, and the lane and accumulator types keep inherent
// add/sub/mul/div methods (the std::ops traits are implemented where they apply).
#![allow(clippy::needless_range_loop, clippy::should_implement_trait)]
#![cfg_attr(feature = "f128", feature(f128))]

pub mod any_order;
pub mod ball;
pub mod big;
pub mod dd;
pub mod dense;
pub mod dot;
pub mod dual;
pub mod dv;
mod dw;
pub mod exact;
pub mod explog;
mod fastpath;
pub mod field;
pub mod jet;
pub(crate) mod lane32;
pub mod linalg;
mod mutation;
pub mod od;
pub mod ov;
mod ozaki;
pub mod pack;
pub mod powr;
pub mod precision;
pub mod qd;
pub mod qdmat;
pub mod qv;
pub mod real;
pub mod recip;
pub mod ser;
pub mod series;
pub mod simd;
mod sme;
pub mod trig;
pub mod v8;

/// The lane types on the compile-time backend [`simd::Native`], for code that does not dispatch.
pub mod native {
    use crate::simd::Native;
    pub type V8 = crate::v8::V8<Native>;
    pub type M8 = crate::v8::M8<Native>;
    pub type DV = crate::dv::DV<Native>;
    pub type DDotAcc = crate::dv::DDotAcc<Native>;
    pub type QV = crate::qv::QV<Native>;
    pub type QDotAcc = crate::qv::QDotAcc<Native>;
    pub type OV = crate::ov::OV<Native>;
    pub type ODotAcc = crate::ov::ODotAcc<Native>;
    pub type Du = crate::dual::Du<Native>;
    pub type Dun<const N: usize> = crate::dual::Dun<Native, N>;
    pub type Qu = crate::dual::Qu<Native>;
    pub type Qun<const N: usize> = crate::dual::Qun<Native, N>;
    pub type Ou = crate::dual::Ou<Native>;
    pub type Oun<const N: usize> = crate::dual::Oun<Native, N>;
    pub type Dc = crate::dual::Dc<Native>;
    pub type F8 = crate::dual::F8<Native>;
    pub type Fu = crate::dual::Fu<Native>;
    pub type Dtn<const N: usize> = crate::dual::Dtn<Native, N>;
    pub type Fun<const N: usize> = crate::dual::Fun<Native, N>;
    pub type Jet<const N: usize> = crate::jet::Jet<Native, N>;
    pub type QJet<const N: usize> = crate::jet::QJet<Native, N>;
    pub type OJet<const N: usize> = crate::jet::OJet<Native, N>;
    pub type DMat<const B: usize> = crate::field::DMat<Native, B>;
}

/// The README's examples, compiled and run as doctests.
#[doc = include_str!("../README.md")]
#[cfg(doctest)]
pub struct ReadmeDoctests;
