//! Products of power series whose coefficients are double-, quad- or octo-double lanes.
//!
//! * [`mullow`]: the truncated product c_k = sum_(i=0..=k) a_i b_(k-i), k < n, of two series of an [`Expansion`]
//!   ([`DV`], [`QV`], [`OV`]) on each of the 8 lanes, by block scaling and integer convolution, added into the
//!   expansion's accumulators; [`mullow_naive`] is its reference, each sum formed term by term.
//! * [`Relaxed`]: the product of two series of fields whose coefficients become known one order at a time, as in a
//!   recurrence that solves for order k with the products' coefficients of order k. The products of blocks of earlier
//!   coefficients are formed ahead by [`Lane::block_mul`] (by `mullow` on `DV`, `QV`, `OV` and their dual lanes), and
//!   the terms with a recent coefficient are summed directly.
//!
//! # The block-scaled product
//!
//! Scaling. a_i and b_i are multiplied by 2^(s i) on each lane, s an integer slope from the series' leading exponents
//! (least squares), which multiplies c_k by 2^(s k) exactly.
//!
//! Blocks. Each scaled series is cut into runs of indices whose leading exponents lie within h bits on every lane. In a
//! block of largest exponent F (per lane) the coefficient becomes the integer X_i = a_i 2^(s i + W - F) with each part
//! rounded, W = 16 t - 2 bits for t digits, so it keeps W - h - 5 bits or more. Every pair of blocks whose product
//! reaches below n is multiplied as integers, and with the convolution exact the pair's terms then err by 2^-prec of
//! its smallest term or less, prec = 53 times the expansion's parts by default ([`Cfg::prec`]). The slope (from both
//! series, from a or from b) and h ([`Cfg::spread`] times 1, 2 or 4, and 8 or 16 for a product that can have a pair of
//! more than 2^13 terms, whose NTT digits are wider and transforms longer) are those of least estimated cost: flat
//! series are one block each.
//!
//! Convolution. Each integer is t balanced 16-bit digits. The digit sequences are transformed by f64 FFTs (two real
//! sequences per complex transform), the digit products summed by weight r + r' in the frequency domain, and the
//! weights transformed back. The exact weights are integers below 2^44, and each computed value is rounded to the
//! nearest integer, which is the exact weight if the transform errs by less than 1/2; that bound is not proven. Each
//! value is checked to lie within 1/4 of an integer before any of the pair's terms is used, and a pair that fails the
//! check (none has in the tests) is formed term by term ([`Stats::fallback`]). The check catches an error between 1/4
//! and 3/4, not one near a whole number. Exact weights depend on no libm. Weights too small to reach 2^-prec of the
//! smallest term are not formed. The integer at each index is carried into balanced
//! digits and added into the index's accumulator: on octo-double lanes cut into eight 53-bit parts from its top bit
//! (2^-424 of it or less dropped), on double- and quad-double lanes as chunks of three digits (exact in f64), the top
//! first, which the accumulator rounds to its precision.
//!
//! The NTT. A pair of more than 2^13 terms is convolved modulo two 32-bit primes instead (3 2^30 + 1 and
//! 13 2^28 + 1, Montgomery arithmetic, `ntt`): the digits are balanced b-bit integers, b = 24 down to 16 by length and
//! digit count so that the weights stay below 2^62, the weights are the exact convolution reduced modulo each prime
//! (transforms of up to 2^20 rows), and Garner's step gives them back as centered 64-bit integers. They are exact
//! with no check and no fallback, and the carry into the accumulators is the f64 route's with b-bit digits. A pair of
//! more than 2^20 terms is cut into tiles of 2^19 terms of a factor, each convolved so (`MUT_NTT_TILE` cuts them at
//! 2^17 and 2^16). The plan bounds one tile's
//! weights within the 64-bit range; the carry turns each tile's weights into expansion parts before they are added to
//! the accumulators, so no integer holds a sum over tiles. Every pair of more than 2^13 terms takes this route when its
//! digits fit (`MUT_NO_NTT` of [`Cfg::mutate`] forces the f64 FFT's tiles).
//!
//! The bits do not depend on the backend: the f64 transforms' operations are the lanes' own, so every backend computes
//! the same values, and the NTT's are integer; the results are rounded to the exact integers. They differ from the
//! naive sums' bits by about the expansion's rounding.
//!
//! J. van der Hoeven, "Making fast multiplication of polynomials numerically stable", preprint, Universite Paris-Sud
//! (2008); the blocks are those of F. Johansson's Arb (`arb_poly_mullow_block`), "Arb: efficient arbitrary-precision
//! midpoint-radius interval arithmetic", IEEE Trans. Comput. 66, 1281-1292 (2017), doi:10.1109/TC.2017.2690633.
//!
//! # Relaxed products
//!
//! In a recurrence, order k of a product x y is needed before x_k and y_k are known: x_k is solved for with it. The
//! terms of c_k with both indices i, k - i >= d (d = s0 + 1) are covered by van der Hoeven's squares, of side 2^p >= s0
//! (a power of two) with the corner at (m 2^p + 1, 2^p + 1), m >= 1, and their transposes, m >= 2. Such a square
//! needs coefficients up to order (m + 1) 2^p, so it is formed at the end of step e = (m + 1) 2^p + 1 ([`Relaxed::step`])
//! from orders below e, and its first term is of order e + 1. The terms with an index below d, 2d of them per order,
//! are summed directly when the coefficient is read ([`Relaxed::sum`]), with whatever values the caller has then.
//! To order n a product forms about 2n/s squares of side s for each of the O(log n) sides s >= s0, which cost
//! O(n M(s) / s) each with M(s) the cost of an s-term product by `mullow`, and 2d direct terms per order: O(M(n) log n)
//! and O(s0 n) in all, where `mullow`'s pairs are convolved (a pair of more than 2^20 terms, s > 2^19, by tiles of
//! 2^19 terms per factor, so a square of side s > 2^19 costs O(s^2 / 2^19), not O(M(s))). The squares' sums are held
//! for the orders from the last released ([`Relaxed::release_below`]) to the furthest a square has reached, not for all
//! n: about 0.6 n at most for a recurrence that reads each order as it goes.
//! J. van der Hoeven, "Relax, but don't be too lazy", J. Symbolic Comput. 34, 479-542 (2002),
//! doi:10.1006/jsco.2002.0562.
use crate::dual::{Du, Lane, Ou, Qu};
use crate::dv::{DDotAcc, DV};
use crate::field::Fl;
use crate::ov::{ODotAcc, OV};
use crate::qd::QD;
use crate::qv::{QDotAcc, QV};
use crate::simd::Simd;
use crate::v8::V8;
use std::sync::OnceLock;

mod ntt;

/// lanes of a vector
const LN: usize = 8;
/// bits of a digit
const DB: i32 = 16;
const R16: f64 = 65536.0;
const IR16: f64 = 1.0 / 65536.0;
/// largest FFT length (a block pair of up to 2^LMAX_LOG2 terms, or a tile pair)
const LMAX_LOG2: usize = 13;
/// most terms of a factor in one convolution of a pair past the FFT tables: a tile pair has 2 TILE - 1 terms
const TILE: usize = 1 << (LMAX_LOG2 - 1);
/// the NTT digits' widest and narrowest width in bits (i32 digits; the weights stay below 2^62)
const NTT_B_MAX: i32 = 24;
const NTT_B_MIN: i32 = 16;
/// limbs of the NTT's integers: 2 (958 + 2) + 16 bits, rounded up
const NTT_NL: usize = 40;
/// most digits per coefficient: W = 16 T_MAX - 2 = 958 bits keeps the scaled coefficient finite, and its scale
/// 2^k (k <= W + 1074) within pow2_split's 2^2044; parts_of's limbs hold the 2 T_MAX + 2 digits of a product
const T_MAX: usize = 60;

/// lane-wise f64 values
type L8 = [f64; LN];

/// A lane type whose values are sums of NP f64 parts (`DV`, `QV`, `OV`), the coefficients `mullow` takes, with the
/// accumulator its naive sums use.
pub trait Expansion<S: Simd>: Copy + Send + Sync + 'static {
    /// parts per value
    const NP: usize;
    /// the cost model's seconds per product into the accumulator, 8 lanes (an Apple M5, `examples/series_squares.rs`)
    const PROD_S: f64;
    /// the accumulator of sums of products
    type Acc: Copy + Send + Sync + 'static;
    /// part i, the largest first
    fn part(&self, i: usize) -> V8<S>;
    /// the value whose parts are p (NP of them), as they are
    fn from_parts(p: &[V8<S>]) -> Self;
    fn acc_zero() -> Self::Acc;
    /// acc + a b
    fn acc_prod(acc: &mut Self::Acc, a: &Self, b: &Self);
    /// acc + the value whose parts are p (NP of them, not overlapping)
    fn acc_parts(acc: &mut Self::Acc, p: &[V8<S>]);
    fn acc_fin(acc: &Self::Acc) -> Self;
}

impl<S: Simd> Expansion<S> for DV<S> {
    const NP: usize = 2;
    const PROD_S: f64 = 6e-9;
    type Acc = DDotAcc<S>;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn part(&self, i: usize) -> V8<S> {
        if i == 0 {
            self.hi
        } else {
            self.lo
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_parts(p: &[V8<S>]) -> Self {
        DV { hi: p[0], lo: p[1] }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_zero() -> Self::Acc {
        DDotAcc::zero()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_prod(acc: &mut Self::Acc, a: &Self, b: &Self) {
        *acc = acc.add_prod(*a, *b);
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_parts(acc: &mut Self::Acc, p: &[V8<S>]) {
        *acc = acc.add(DV { hi: p[0], lo: p[1] });
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_fin(acc: &Self::Acc) -> Self {
        acc.finish()
    }
}

impl<S: Simd> Expansion<S> for QV<S> {
    const NP: usize = 4;
    const PROD_S: f64 = 50e-9;
    type Acc = QDotAcc<S>;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn part(&self, i: usize) -> V8<S> {
        self.c[i]
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_parts(p: &[V8<S>]) -> Self {
        QV {
            c: [p[0], p[1], p[2], p[3]],
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_zero() -> Self::Acc {
        QDotAcc::zero()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_prod(acc: &mut Self::Acc, a: &Self, b: &Self) {
        acc.add_prod_mut(a, b);
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_parts(acc: &mut Self::Acc, p: &[V8<S>]) {
        *acc = acc.add(QV {
            c: [p[0], p[1], p[2], p[3]],
        });
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_fin(acc: &Self::Acc) -> Self {
        acc.finish()
    }
}

impl<S: Simd> Expansion<S> for OV<S> {
    const NP: usize = 8;
    const PROD_S: f64 = 0.6e-6;
    type Acc = ODotAcc<S>;
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn part(&self, i: usize) -> V8<S> {
        self.c[i]
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn from_parts(p: &[V8<S>]) -> Self {
        OV {
            c: std::array::from_fn(|i| p[i]),
        }
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_zero() -> Self::Acc {
        ODotAcc::zero()
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_prod(acc: &mut Self::Acc, a: &Self, b: &Self) {
        acc.add_prod_mut(a, b);
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_parts(acc: &mut Self::Acc, p: &[V8<S>]) {
        *acc = acc.add(OV {
            c: std::array::from_fn(|i| p[i]),
        });
    }
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_fin(acc: &Self::Acc) -> Self {
        acc.finish()
    }
}

/// The product's parameters.
#[derive(Clone, Copy, Debug)]
pub struct Cfg {
    /// bits kept below the smallest term of a block pair (the product's accuracy, relative to sum |a_i| |b_(k-i)|);
    /// 0, the default, 53 times the expansion's parts (106, 212 or 424)
    pub prec: i32,
    /// the largest spread in bits of the scaled leading exponents within a block
    pub spread: i32,
    /// the slope 2^(s i) on; off, s = 0
    pub scale: bool,
    /// blocks on; off, each series is one block and its digits are those of `spread` (a control: the blocks' and
    /// the slope's guarantee removed)
    pub blocks: bool,
    /// the controls, 0 off: MUT_ZERO_LANE scales zero lanes as the others, MUT_E2_PLAIN scales the direct pairs' first
    /// factor by 2^e2 as one f64, MUT_E2_SPLIT_ALWAYS splits 2^e2 between the factors also at e2 = 0, MUT_E2_PRESCALE
    /// splits it between the factors by their top exponents, MUT_DROP_PAIR drops the first block pair formed by
    /// convolution, MUT_SLOPE takes the output's scale from the slope plus one, MUT_CHUNK_TOP reads double- and
    /// quad-double outputs in chunks also at the top of f64's range, MUT_DROP_TILE leaves out the first tile pair,
    /// MUT_NO_TILE forms a pair of more than 2^13 terms term by term, MUT_STALE_X takes the pair before's transform
    /// of x whenever it has the same digits and length, MUT_NO_NTT by the f64 FFT, MUT_NTT_TWIDDLE and MUT_NTT_GARNER
    /// give the NTT a wrong twiddle and a wrong CRT step, MUT_NTT_EDGE moves quad-double's NTT edge, MUT_FFT_TWIDDLE
    /// puts one twiddle of the f64 FFT one ulp off, MUT_KEPT_STALE uses a kept transform without checking its factor's
    /// parts, MUT_NTT_TILE cuts the NTT's transforms to 2^17 rows; MUT_NO_NTT and MUT_NTT_TILE are flags, alone or with
    /// another code
    pub mutate: u8,
}

/// `Cfg::mutate`: zero lanes scaled like the others (their scale can lie outside f64's range)
pub const MUT_ZERO_LANE: u8 = 1;
/// `Cfg::mutate`: the direct pairs' 2^e2 formed as one f64 on the first factor (it can overflow)
pub const MUT_E2_PLAIN: u8 = 2;
/// `Cfg::mutate`: the direct pairs' split of 2^e2 between the factors also at e2 = 0 (where it can underflow a
/// small coefficient of a wide factor)
pub const MUT_E2_SPLIT_ALWAYS: u8 = 4;
/// `Cfg::mutate`: the direct pairs' 2^e2 split between the factors by their top exponents at e2 != 0 (a wide factor's
/// small coefficients can underflow)
pub const MUT_E2_PRESCALE: u8 = 5;
/// `Cfg::mutate`: the first block pair formed by convolution left out
pub const MUT_DROP_PAIR: u8 = 6;
/// `Cfg::mutate`: the outputs unscaled by 2^-((s + 1) k) instead of 2^-(s k), a wrong slope
pub const MUT_SLOPE: u8 = 7;
/// `Cfg::mutate`: double- and quad-double outputs read in chunks also at the top of f64's range, where a balanced
/// chunk can overflow
pub const MUT_CHUNK_TOP: u8 = 8;
/// `Cfg::mutate`: the first tile pair of a pair of more than 2^13 terms left out
pub const MUT_DROP_TILE: u8 = 9;
/// `Cfg::mutate`: a pair of more than 2^13 terms formed term by term, where the cost model prices tile pairs
pub const MUT_NO_TILE: u8 = 10;
/// `Cfg::mutate`: a pair takes the transform of the pair before's x when it has the same t and L, whatever block or
/// tile of a its x is
pub const MUT_STALE_X: u8 = 11;
/// `Cfg::mutate`, a flag that goes with any other code (or alone): pairs of more than 2^13 terms formed by the f64 FFT
/// (tiles of 4096 terms per factor), the route before the NTT
pub const MUT_NO_NTT: u8 = 0x80;
/// `Cfg::mutate`, a flag that goes with any other code (or alone): the NTT's transforms of at most 2^17 rows, so pairs
/// of more than 2^17 terms by tiles of 2^16 terms per factor (the tiles at an eighth of their default size)
pub const MUT_NTT_TILE: u8 = 0x40;
/// `Cfg::mutate`: the NTT's forward twiddle table of the first prime wrong at one entry
pub const MUT_NTT_TWIDDLE: u8 = 12;
/// `Cfg::mutate`: the NTT's Garner step without its second term (the CRT's result is the residue mod the first prime)
pub const MUT_NTT_GARNER: u8 = 13;
/// `Cfg::mutate`: quad-double's entry of the NTT's edge table moved from 2^13 to 2^16 terms, so a pair of up to 2^16
/// terms is formed by the f64 FFT's tiles (the other expansions keep 2^13)
pub const MUT_NTT_EDGE: u8 = 14;
/// `Cfg::mutate`: the f64 FFT's twiddle at the angle pi/4 one ulp up in its cosine, the error of a libm that rounds
/// the other way there
pub const MUT_FFT_TWIDDLE: u8 = 15;
/// `Cfg::mutate`: a kept transform (`Kept`) used for any factor of its plan, its parts unchecked
pub const MUT_KEPT_STALE: u8 = 16;

impl Default for Cfg {
    fn default() -> Self {
        Cfg {
            prec: 0,
            spread: 32,
            scale: true,
            blocks: true,
            mutate: 0,
        }
    }
}

impl Cfg {
    /// the control of `mutate`, without the flags MUT_NO_NTT and MUT_NTT_TILE
    fn code(&self) -> u8 {
        self.mutate & !(MUT_NO_NTT | MUT_NTT_TILE)
    }

    /// prec, or the expansion's 53 NP bits where it is 0
    fn prec_of<S: Simd, E: Expansion<S>>(&self) -> Cfg {
        Cfg {
            prec: if self.prec > 0 { self.prec } else { 53 * E::NP as i32 },
            ..*self
        }
    }
}

/// What one product did.
#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    /// products formed
    pub calls: usize,
    /// block pairs multiplied
    pub pairs: usize,
    /// of them, those formed term by term (too wide in digits: more than T_MAX of them)
    pub direct: usize,
    /// the tile pairs convolved for pairs past the transform tables (more than 2^13 terms by the f64 FFT, 4096 terms of
    /// a factor per tile; more than 2^20 by the NTT, 2^19 terms)
    pub tiles: usize,
    /// the pairs and tile pairs convolved by the NTT (pairs of more than 2^13 terms)
    pub ntt: usize,
    /// of the pairs and tile pairs convolved, those that missed the 1/4 check and were then formed term by term
    pub fallback: usize,
    /// of the pairs and tile pairs convolved, those that took x's transform from the pair before (the same block or
    /// tile of a, the same digits and length), or a factor's transform kept from an earlier call (`Kept`)
    pub reused: usize,
    /// blocks of a and of b
    pub blocks: (usize, usize),
    /// the largest distance of an inverse transform's value from the nearest integer, which the check keeps below 1/4
    /// (it does not show the integer exact); infinite when a factor is not finite (the product then formed term by
    /// term)
    pub max_frac: f64,
    /// digits per coefficient (largest over the pairs)
    pub digits: usize,
}

impl Stats {
    pub fn merge(&mut self, o: &Stats) {
        self.calls += o.calls;
        self.pairs += o.pairs;
        self.direct += o.direct;
        self.tiles += o.tiles;
        self.ntt += o.ntt;
        self.fallback += o.fallback;
        self.reused += o.reused;
        self.blocks = (self.blocks.0.max(o.blocks.0), self.blocks.1.max(o.blocks.1));
        self.max_frac = self.max_frac.max(o.max_frac);
        self.digits = self.digits.max(o.digits);
    }
}

/// c_k = sum_(i=0..=k) a_i b_(k-i), k < n, each sum in the expansion's accumulator (the reference); an empty factor
/// gives zeros
pub fn mullow_naive<S: Simd, E: Expansion<S>>(a: &[E], b: &[E], n: usize) -> Vec<E> {
    (0..n)
        .map(|k| {
            let mut acc = E::acc_zero();
            for i in 0..a.len().min(k + 1) {
                if k - i < b.len() {
                    E::acc_prod(&mut acc, &a[i], &b[k - i]);
                }
            }
            E::acc_fin(&acc)
        })
        .collect()
}

/// c_k for k < n added into acc\[k\] (acc of n entries or more) by the block-scaled product (module doc)
pub fn mullow<S: Simd, E: Expansion<S>>(a: &[E], b: &[E], n: usize, cfg: &Cfg, acc: &mut [E::Acc]) -> Stats {
    mullow_pow2(a, b, n, cfg, 0, acc)
}

/// `mullow` with c_k 2^e2 added (exactly: e2 enters the parts' exponents)
pub fn mullow_pow2<S: Simd, E: Expansion<S>>(
    a: &[E],
    b: &[E],
    n: usize,
    cfg: &Cfg,
    e2: i32,
    acc: &mut [E::Acc],
) -> Stats {
    mullow_kept(a, b, n, cfg, e2, acc, None, None)
}

/// `mullow_pow2` with the transforms of a and of b kept by their keepers from one call to the next, where the product
/// is of one block pair (`Kept`)
#[allow(clippy::too_many_arguments)]
fn mullow_kept<S: Simd, E: Expansion<S>>(
    a: &[E],
    b: &[E],
    n: usize,
    cfg: &Cfg,
    e2: i32,
    acc: &mut [E::Acc],
    kx: Option<Keep<S>>,
    ky: Option<Keep<S>>,
) -> Stats {
    let cfg = &cfg.prec_of::<S, E>();
    let (na, nb) = (a.len().min(n), b.len().min(n));
    let mut st = Stats {
        calls: 1,
        ..Stats::default()
    };
    if na == 0 || nb == 0 || n == 0 {
        return st;
    }
    // a factor that is not finite: the product term by term, so that its NaNs and infinities reach the sums as in the
    // naive product, and reported (max_frac infinite)
    let finite = |v: &[E]| {
        v.iter()
            .all(|x| (0..E::NP).all(|p| x.part(p).to_array().iter().all(|q| q.is_finite())))
    };
    if !finite(&a[..na]) || !finite(&b[..nb]) {
        st.max_frac = f64::INFINITY;
        st.pairs = 1;
        st.direct = 1;
        direct(&a[..na], &b[..nb], 0, n, cfg, e2, acc);
        return st;
    }
    let (ea, eb) = (exponents(&a[..na]), exponents(&b[..nb]));
    // the slope and the blocks' spread limit of least estimated cost: the slope from both series, from a alone and
    // from b alone, and the limit cfg.spread, twice and four times it, and more below (one limit and no slope
    // without the blocks)
    let (fa, fb): ([f64; LN], [f64; LN]) = (
        std::array::from_fn(|l| fit(&ea, l)),
        std::array::from_fn(|l| fit(&eb, l)),
    );
    let slopes: Vec<[i32; LN]> = if cfg.scale {
        vec![
            std::array::from_fn(|l| (-(fa[l] + fb[l]) * 0.5).round() as i32),
            std::array::from_fn(|l| (-fa[l]).round() as i32),
            std::array::from_fn(|l| (-fb[l]).round() as i32),
        ]
    } else {
        vec![[0; LN]]
    };
    // the NTT's digits are wider and its transforms longer, so a product that can have a pair past the f64 FFT's tables
    // also tries blocks of eight and sixteen times the spread (fewer, longer pairs)
    let wide = na + nb - 1 > 1 << LMAX_LOG2 && cfg.mutate & MUT_NO_NTT == 0 && cfg.code() != MUT_NO_TILE;
    let limits: &[i32] = match (cfg.blocks, wide) {
        (false, _) => &[1],
        (true, false) => &[1, 2, 4],
        (true, true) => &[1, 2, 4, 8, 16],
    };
    let mut best: Option<Choice> = None;
    for sl in &slopes {
        for &m in limits {
            let h = cfg.spread.saturating_mul(m);
            let (ba, bb) = (blocks(&ea, sl, h, cfg), blocks(&eb, sl, h, cfg));
            let c = cost::<S, E>(&ba, &bb, n, cfg);
            if best.as_ref().is_none_or(|b| c < b.0) {
                best = Some((c, *sl, ba, bb));
            }
        }
    }
    let (_, s, ba, bb) = best.expect("a slope and a limit");
    let (ba, bb) = if cfg.blocks {
        shorten::<S, E>(ba, bb, &ea, &eb, &s, n, cfg)
    } else {
        (ba, bb)
    };
    st.blocks = (ba.len(), bb.len());
    // the scratch of this thread, kept between calls (its slabs are megabytes), one per backend
    thread_local! {
        static WS: std::cell::RefCell<Option<Box<dyn std::any::Any>>> = const { std::cell::RefCell::new(None) };
    }
    WS.with(|w| {
        let mut w = w.borrow_mut();
        if !w.as_ref().is_some_and(|x| x.is::<Work<S>>()) {
            *w = Some(Box::new(Work::<S>::new()));
        }
        let ws = w
            .as_mut()
            .and_then(|x| x.downcast_mut::<Work<S>>())
            .expect("this backend's scratch");
        mullow_pairs(a, b, n, cfg, e2, acc, &ba, &bb, &s, &mut st, ws, kx, ky);
    });
    st
}

/// a plan's estimated cost, slope and blocks of a and b
type Choice = (f64, [i32; LN], Vec<Block>, Vec<Block>);

/// every block pair of `mullow` reaching below n
#[allow(clippy::too_many_arguments)]
fn mullow_pairs<S: Simd, E: Expansion<S>>(
    a: &[E],
    b: &[E],
    n: usize,
    cfg: &Cfg,
    e2: i32,
    acc: &mut [E::Acc],
    ba: &[Block],
    bb: &[Block],
    s: &[i32; LN],
    st: &mut Stats,
    ws: &mut Work<S>,
    kx: Option<Keep<S>>,
    ky: Option<Keep<S>>,
) {
    // xs is of an earlier call's slices, whose values may have changed
    ws.xkey = None;
    // kept transforms for a product of one block pair, the shape of a relaxed product's flat squares
    let one = ba.len() == 1 && bb.len() == 1;
    let mut keep = one.then_some((kx, ky));
    // the control MUT_DROP_PAIR: the first pair that would be convolved (as one pair or by tiles)
    let mut drop = None;
    if cfg.code() == MUT_DROP_PAIR {
        'find: for (ia, xa) in ba.iter().enumerate() {
            for (ib, xb) in bb.iter().enumerate() {
                let o = xa.start + xb.start;
                if o < n {
                    let (la, lb) = ((xa.end - xa.start).min(n - o), (xb.end - xb.start).min(n - o));
                    if !matches!(route(cfg, E::NP, xa.spread, xb.spread, la, lb), Route::Direct) {
                        drop = Some((ia, ib));
                        break 'find;
                    }
                }
            }
        }
    }
    for (ia, xa) in ba.iter().enumerate() {
        for (ib, xb) in bb.iter().enumerate() {
            let o = xa.start + xb.start;
            if o >= n {
                continue;
            }
            st.pairs += 1;
            let (x, y) = (&a[xa.start..xa.end], &b[xb.start..xb.end]);
            let (la, lb) = (x.len().min(n - o), y.len().min(n - o));
            let rt = route(cfg, E::NP, xa.spread, xb.spread, la, lb);
            // digits too wide for digits and parts_of: the pair term by term (`cost` prices the same)
            if matches!(rt, Route::Direct) {
                st.direct += 1;
                direct(x, y, o, n - o, cfg, e2, acc);
                continue;
            }
            if drop == Some((ia, ib)) {
                continue;
            }
            let (ntt_plan, tile) = match &rt {
                Route::Ntt(np) => (Some(np), ntt_tile(cfg)),
                _ => (None, TILE),
            };
            // one convolution when the pair fits the transform tables
            let one = match ntt_plan {
                Some(_) => !tiled_ntt(cfg, la, lb),
                None => !tiled(la, lb),
            };
            if one {
                match ntt_plan {
                    Some(np) => pair_ntt(x, y, xa, xb, s, n - o, o, cfg, e2, acc, st, np),
                    None => {
                        let (kx, ky) = keep.take().unwrap_or((None, None));
                        if !pair(x, y, xa, xb, s, n - o, o, cfg, e2, acc, st, ws, kx, ky) {
                            st.fallback += 1;
                            direct(x, y, o, n - o, cfg, e2, acc);
                        }
                    }
                }
                continue;
            }
            // past the tables: tile pairs, each convolved on its own with the pair's frames, spreads and digits, so each
            // coefficient's integer is the one of the whole pair, and added in
            for (i0, j0, ta, tb) in tiles(la, lb, o, n, tile) {
                st.tiles += 1;
                if cfg.code() == MUT_DROP_TILE && st.tiles == 1 {
                    continue;
                }
                let (u, v) = (&x[i0..i0 + ta], &y[j0..j0 + tb]);
                let (ua, vb) = (
                    Block {
                        start: xa.start + i0,
                        end: xa.start + i0 + ta,
                        ..xa.clone()
                    },
                    Block {
                        start: xb.start + j0,
                        end: xb.start + j0 + tb,
                        ..xb.clone()
                    },
                );
                let (ot, nt) = (o + i0 + j0, n - o - i0 - j0);
                match ntt_plan {
                    Some(np) => pair_ntt(u, v, &ua, &vb, s, nt, ot, cfg, e2, acc, st, np),
                    None => {
                        if !pair(u, v, &ua, &vb, s, nt, ot, cfg, e2, acc, st, ws, None, None) {
                            st.fallback += 1;
                            direct(u, v, ot, nt, cfg, e2, acc);
                        }
                    }
                }
            }
        }
    }
}

/// the NTT's longest transform, log2: 2^ntt::LMAX_LOG2 rows, 2^17 under MUT_NTT_TILE
fn ntt_lmax_log2(cfg: &Cfg) -> usize {
    if cfg.mutate & MUT_NTT_TILE != 0 {
        17
    } else {
        ntt::LMAX_LOG2
    }
}

/// most terms of a factor in one NTT: a tile pair has 2 ntt_tile - 1 terms, a transform of the longest
fn ntt_tile(cfg: &Cfg) -> usize {
    1 << (ntt_lmax_log2(cfg) - 1)
}

/// whether a pair of la and lb terms is past the NTT's tables (a transform of 2^20 rows, 2^17 under MUT_NTT_TILE)
fn tiled_ntt(cfg: &Cfg, la: usize, lb: usize) -> bool {
    la + lb - 1 > 1 << ntt_lmax_log2(cfg)
}

/// How a block pair is formed.
enum Route {
    /// term by term
    Direct,
    /// the f64 FFT (by tiles past 2^13 terms)
    Float,
    /// the NTT (by tiles past 2^20 terms), with the plan
    Ntt(NttPlan),
}

/// The most terms (la + lb - 1) of a pair the f64 FFT forms, by the expansion's parts (double-, quad- and octo-double):
/// the NTT forms a longer one. One table for every backend, so that the bits depend on it alone, and at least 2^13, the
/// f64 FFT's tables. The rows of the NTT against the f64 tiles (#1121 on NEON, #1120 on x86 and NEON) put it at 2^13 for
/// each: the NTT wins every row from 2^14 terms but quad-double's decaying series of 16384 and 32768 terms (+10.5%, a
/// pricing of the blocks and not of the transform).
fn ntt_edge(cfg: &Cfg, parts: usize) -> usize {
    const TABLE: [(usize, usize); 3] = [(2, 1 << 13), (4, 1 << 13), (8, 1 << 13)];
    if parts == 4 && cfg.code() == MUT_NTT_EDGE {
        return 1 << 16;
    }
    TABLE.iter().find(|e| e.0 == parts).map_or(1 << LMAX_LOG2, |e| e.1)
}

/// The route of a pair of la x lb terms (cut to the outputs below n), of coefficients of `parts` f64 parts: the f64 FFT up to the
/// NTT's edge (2^13 terms or more, `ntt_edge`), the NTT above (bits at 2^13 terms and below are those of the f64 FFT
/// alone), term by term where the digits do not fit.
fn route(cfg: &Cfg, parts: usize, ha: i32, hb: i32, la: usize, lb: usize) -> Route {
    if tiled(la, lb) {
        if cfg.code() == MUT_NO_TILE {
            return Route::Direct;
        }
        if cfg.mutate & MUT_NO_NTT == 0 && la + lb - 1 > ntt_edge(cfg, parts) {
            if let Some(np) = ntt_plan(cfg, ha, hb, la, lb) {
                return Route::Ntt(np);
            }
        }
    }
    if plan(cfg, ha, hb, la, lb).is_none() {
        Route::Direct
    } else {
        Route::Float
    }
}

/// whether a pair of la and lb terms (cut to the outputs below n) is past the FFT tables, so that it is convolved by
/// tile pairs
fn tiled(la: usize, lb: usize) -> bool {
    la + lb - 1 > 1 << LMAX_LOG2
}

/// The tile pairs of a pair of la x lb terms with its first output at o: (i0, j0, ta, tb), the tile of ta terms of x
/// from i0 times the tile of tb terms of y from j0, those of at most `tile` terms per factor whose first output
/// o + i0 + j0 lies below n (tb and ta cut to the outputs below n).
fn tiles(la: usize, lb: usize, o: usize, n: usize, tile: usize) -> impl Iterator<Item = (usize, usize, usize, usize)> {
    (0..la).step_by(tile).flat_map(move |i0| {
        (0..lb).step_by(tile).filter_map(move |j0| {
            let nt = n.checked_sub(o + i0 + j0).filter(|&v| v > 0)?;
            Some((i0, j0, tile.min(la - i0).min(nt), tile.min(lb - j0).min(nt)))
        })
    })
}

/// x times y truncated to nout terms added into acc\[o..\] term by term, the terms of each index in the order of x's.
/// At e2 = 0 the factors are used as they are. Otherwise each term's 2^e2 is split per lane between its two
/// coefficients by their own exponents, so that both and their product keep the range of the term: only a term
/// below 2^-1022 itself rounds.
fn direct<S: Simd, E: Expansion<S>>(x: &[E], y: &[E], o: usize, nout: usize, cfg: &Cfg, e2: i32, acc: &mut [E::Acc]) {
    // the pair's terms reach x.len() + y.len() - 1 outputs (both factors nonempty)
    let nout = nout.min(x.len() + y.len() - 1);
    let prescale = (e2 != 0 && cfg.code() == MUT_E2_PRESCALE) || (e2 == 0 && cfg.code() == MUT_E2_SPLIT_ALWAYS);
    let plain = e2 != 0 && cfg.code() == MUT_E2_PLAIN;
    if e2 != 0 && !prescale && !plain {
        let ex = |v: &E| -> [i32; LN] { v.part(0).to_array().map(|p| if p == 0.0 { 0 } else { expo(p) }) };
        let (xe, ye): (Vec<_>, Vec<_>) = (x.iter().map(ex).collect(), y.iter().map(ex).collect());
        for k in 0..nout {
            for i in k.saturating_sub(y.len() - 1)..x.len().min(k + 1) {
                let al: [i32; LN] = std::array::from_fn(|l| (ye[k - i][l] - xe[i][l] + e2).div_euclid(2));
                let be: [i32; LN] = std::array::from_fn(|l| e2 - al[l]);
                E::acc_prod(&mut acc[o + k], &scale_lanes(&x[i], &al), &scale_lanes(&y[k - i], &be));
            }
        }
        return;
    }
    let (xs, ys) = if plain {
        // the control: 2^e2 as one f64 on the first factor, by a plain multiply (infinite for a large e2)
        let f = V8::splat(scalbn(1.0, e2));
        let pl = |v: &E| -> E {
            let p: Vec<V8<S>> = (0..E::NP).map(|i| v.part(i).mul(f)).collect();
            E::from_parts(&p)
        };
        (x.iter().map(pl).collect::<Vec<_>>(), y.to_vec())
    } else if prescale {
        // the controls: 2^e2 split between the factors by their top exponents
        let top = |v: &[E]| -> [i32; LN] {
            std::array::from_fn(|l| {
                v.iter()
                    .map(|c| c.part(0).to_array()[l])
                    .filter(|&p| p != 0.0)
                    .map(expo)
                    .max()
                    .unwrap_or(0)
            })
        };
        let (tx, ty) = (top(x), top(y));
        let al: [i32; LN] = std::array::from_fn(|l| (ty[l] - tx[l] + e2).div_euclid(2));
        let be: [i32; LN] = std::array::from_fn(|l| e2 - al[l]);
        (
            x.iter().map(|v| scale_lanes(v, &al)).collect(),
            y.iter().map(|v| scale_lanes(v, &be)).collect(),
        )
    } else {
        // no scale, so none that could underflow a small coefficient of a wide factor
        (x.to_vec(), y.to_vec())
    };
    for k in 0..nout {
        for i in k.saturating_sub(ys.len() - 1)..xs.len().min(k + 1) {
            E::acc_prod(&mut acc[o + k], &xs[i], &ys[k - i]);
        }
    }
}

/// the leading exponent e (|x| in [2^(e-1), 2^e)) of every coefficient's leading part per lane, i32::MIN for zero
fn exponents<S: Simd, E: Expansion<S>>(a: &[E]) -> Vec<[i32; LN]> {
    a.iter()
        .map(|v| v.part(0).to_array().map(|x| if x == 0.0 { i32::MIN } else { expo(x) }))
        .collect()
}

#[inline]
fn expo(x: f64) -> i32 {
    let b = x.to_bits();
    let ex = ((b >> 52) & 0x7ff) as i32;
    if ex == 0 {
        -1010 - (b & ((1u64 << 52) - 1)).leading_zeros() as i32
    } else {
        ex - 1022
    }
}

/// the least-squares slope of the nonzero exponents of a series on lane l (0 with fewer than two)
fn fit(e: &[[i32; LN]], l: usize) -> f64 {
    let (mut n, mut sx, mut sy, mut sxx, mut sxy) = (0.0, 0.0, 0.0, 0.0, 0.0);
    for (i, v) in e.iter().enumerate() {
        if v[l] != i32::MIN {
            let (x, y) = (i as f64, v[l] as f64);
            n += 1.0;
            sx += x;
            sy += y;
            sxx += x * x;
            sxy += x * y;
        }
    }
    let d = n * sxx - sx * sx;
    if n < 2.0 || d <= 0.0 {
        0.0
    } else {
        (n * sxy - sx * sy) / d
    }
}

/// a block: indices start..end, its largest scaled exponent per lane, and its spread (largest over the lanes)
#[derive(Clone)]
struct Block {
    start: usize,
    end: usize,
    frame: [i32; LN],
    spread: i32,
}

/// the blocks of a series (module doc), each of spread h or less; one block when cfg.blocks is off, taken to have the
/// spread cfg.spread
fn blocks(e: &[[i32; LN]], s: &[i32; LN], h: i32, cfg: &Cfg) -> Vec<Block> {
    let mut out = Vec::new();
    let mut start = 0;
    let (mut lo, mut hi) = ([i32::MAX; LN], [i32::MIN; LN]);
    let close = |start: usize, end: usize, lo: &[i32; LN], hi: &[i32; LN], out: &mut Vec<Block>| {
        let spread = (0..LN)
            .filter(|&l| hi[l] != i32::MIN)
            .map(|l| hi[l] - lo[l])
            .max()
            .unwrap_or(0);
        let frame = std::array::from_fn(|l| if hi[l] == i32::MIN { 0 } else { hi[l] });
        out.push(Block {
            start,
            end,
            frame,
            spread: if cfg.blocks { spread } else { cfg.spread },
        });
    };
    for (i, v) in e.iter().enumerate() {
        let mut split = false;
        let mut nlo = lo;
        let mut nhi = hi;
        for l in 0..LN {
            if v[l] != i32::MIN {
                let x = v[l] + s[l] * i as i32;
                nlo[l] = nlo[l].min(x);
                nhi[l] = nhi[l].max(x);
                split |= nhi[l] - nlo[l] > h;
            }
        }
        if split && cfg.blocks && i > start {
            close(start, i, &lo, &hi, &mut out);
            start = i;
            for l in 0..LN {
                let x = v[l].saturating_add(s[l] * i as i32);
                (lo[l], hi[l]) = if v[l] == i32::MIN { (i32::MAX, i32::MIN) } else { (x, x) };
            }
        } else {
            (lo, hi) = (nlo, nhi);
        }
    }
    close(start, e.len(), &lo, &hi, &mut out);
    out
}

/// the block of indices start..end of a series (its frame and spread, as `blocks` closes one)
fn block_of(e: &[[i32; LN]], s: &[i32; LN], start: usize, end: usize, cfg: &Cfg) -> Block {
    let (mut lo, mut hi) = ([i32::MAX; LN], [i32::MIN; LN]);
    for (i, v) in e.iter().enumerate().take(end).skip(start) {
        for l in 0..LN {
            if v[l] != i32::MIN {
                let x = v[l] + s[l] * i as i32;
                lo[l] = lo[l].min(x);
                hi[l] = hi[l].max(x);
            }
        }
    }
    let spread = (0..LN)
        .filter(|&l| hi[l] != i32::MIN)
        .map(|l| hi[l] - lo[l])
        .max()
        .unwrap_or(0);
    let frame = std::array::from_fn(|l| if hi[l] == i32::MIN { 0 } else { hi[l] });
    Block {
        start,
        end,
        frame,
        spread: if cfg.blocks { spread } else { cfg.spread },
    }
}

/// The blocks with a pair's terms that just exceed a power of two cut down: each block of one series whose pair with
/// the other's first block has P > L/2 terms (L = P rounded up to a power of two) while its outputs fit in L/2 is cut
/// where that pair's terms become L/2, its last few coefficients a block of their own (a small pair). Kept for each
/// series when the estimated cost falls (an FFT length halved).
#[allow(clippy::too_many_arguments)]
fn shorten<S: Simd, E: Expansion<S>>(
    ba: Vec<Block>,
    bb: Vec<Block>,
    ea: &[[i32; LN]],
    eb: &[[i32; LN]],
    s: &[i32; LN],
    n: usize,
    cfg: &Cfg,
) -> (Vec<Block>, Vec<Block>) {
    let (mut ba, mut bb) = (ba, bb);
    for side in 0..2 {
        let (xs, ys, ex) = if side == 0 { (&ba, &bb, ea) } else { (&bb, &ba, eb) };
        let y0 = &ys[0];
        let mut cut: Vec<Block> = Vec::with_capacity(xs.len() + 1);
        for x in xs {
            let o = x.start + y0.start;
            let fits = o < n && {
                let (la, lb) = ((x.end - x.start).min(n - o), (y0.end - y0.start).min(n - o));
                let p = la + lb - 1;
                let l = p.next_power_of_two();
                let at = x.start + (l / 2 + 1).saturating_sub(lb);
                if p > l / 2 && n - o <= l / 2 && at > x.start && at < x.start + la {
                    cut.push(block_of(ex, s, x.start, at, cfg));
                    cut.push(block_of(ex, s, at, x.end, cfg));
                    true
                } else {
                    false
                }
            };
            if !fits {
                cut.push(x.clone());
            }
        }
        if cut.len() > xs.len() {
            let c0 = cost::<S, E>(&ba, &bb, n, cfg);
            let c1 = if side == 0 {
                cost::<S, E>(&cut, &bb, n, cfg)
            } else {
                cost::<S, E>(&ba, &cut, n, cfg)
            };
            if c1 < c0 {
                if side == 0 {
                    ba = cut;
                } else {
                    bb = cut;
                }
            }
        }
    }
    (ba, bb)
}

/// A block pair's digits: t per coefficient (even), W = 16 t - 2 >= prec + spread + 5 bits, which keeps every
/// coefficient to 2^-(prec + 1) of itself, and the weights q0..=2t-2 formed (nq of them, even): those below sum to
/// under 2^-prec of the smallest term, 2^(2W - h_a - h_b - 2). None past T_MAX digits, which the digits' scales and
/// parts_of's limbs do not hold.
struct Plan {
    t: usize,
    w: i32,
    q0: usize,
    nq: usize,
}

/// ceil(log2 v) for v >= 1 in integers, so that no rounding of a logarithm can move a plan's digits
fn ceil_log2(v: usize) -> i32 {
    (usize::BITS - v.saturating_sub(1).leading_zeros()) as i32
}

fn plan(cfg: &Cfg, ha: i32, hb: i32, la: usize, lb: usize) -> Option<Plan> {
    let t = ((cfg.prec + ha.max(hb) + 7 + DB - 1) / DB) as usize;
    let t = t + t % 2;
    if t > T_MAX {
        return None;
    }
    let w = DB * t as i32 - 2;
    let lg = ceil_log2(t * la.min(lb));
    let q0 = (((2 * w - ha - hb - 2 - cfg.prec - 14 - lg) / DB).max(0) as usize).min(2 * t - 2);
    let nq = (2 * t - 1 - q0).div_ceil(2) * 2;
    Some(Plan { t, w, q0, nq })
}

/// A pair's NTT digits: b bits each (the widest that keeps the weights below 2^62 in magnitude), t per coefficient,
/// W = b t - 2 >= prec + spread + 5 bits as for `Plan`, and the weights q0..=2t-2 formed.
#[derive(Clone, Copy, Debug)]
struct NttPlan {
    t: usize,
    w: i32,
    b: i32,
    q0: usize,
}

/// The NTT's plan of a pair of la x lb terms (spreads ha and hb): the widest digits whose weights, at most t n 2^(2 b - 2)
/// in magnitude for n terms of a factor in one transform (a tile's), fit the CRT's range 2^62, with W within the
/// scale `digits` holds. q0 is `plan`'s with the digits' width: the weights below sum to under 2^-prec of the smallest
/// term, over all the pair's terms. None where no width from NTT_B_MIN to NTT_B_MAX does.
fn ntt_plan(cfg: &Cfg, ha: i32, hb: i32, la: usize, lb: usize) -> Option<NttPlan> {
    let n = la.min(lb);
    let tile = n.min(ntt_tile(cfg));
    (NTT_B_MIN..=NTT_B_MAX).rev().find_map(|b| {
        // in i64, so that a precision near i32::MAX reaches the capacity check instead of overflowing
        let need = cfg.prec as i64 + ha.max(hb) as i64 + 7;
        let t = ((need + b as i64 - 1) / b as i64) as usize;
        if t > (DB * T_MAX as i32 / b) as usize || t * tile > 1 << (64 - 2 * b) {
            return None;
        }
        let w = b * t as i32 - 2;
        let lg = ceil_log2(t * n);
        let q0 = (((2 * w - ha - hb - 2 - cfg.prec - (b - 2) - lg) / b).max(0) as usize).min(2 * t - 2);
        Some(NttPlan { t, w, b, q0 })
    })
}

/// The estimated seconds of the block pairs reaching below n, per pair: 0.76 us per coefficient's digits (octo-double;
/// in proportion to the parts), 6.5 ns per butterfly of a transform's slab (t forward slabs, nq / 2 inverse), 6.2 ns
/// per digit product at each of the L/2 + 1 frequencies, and 1.1 us per output index (in proportion to the parts),
/// measured on an M5 at n = 251; a pair formed term by term costs E::PROD_S per product.
fn cost<S: Simd, E: Expansion<S>>(ba: &[Block], bb: &[Block], n: usize, cfg: &Cfg) -> f64 {
    let mut c = 0.0;
    for xa in ba {
        for xb in bb {
            let o = xa.start + xb.start;
            if o >= n {
                continue;
            }
            let (la, lb) = ((xa.end - xa.start).min(n - o), (xb.end - xb.start).min(n - o));
            match route(cfg, E::NP, xa.spread, xb.spread, la, lb) {
                Route::Direct => c += E::PROD_S * (la * lb) as f64,
                Route::Float if !tiled(la, lb) => c += pair_cost::<S, E>(cfg, xa.spread, xb.spread, la, lb, n - o),
                Route::Float => {
                    for (i0, j0, ta, tb) in tiles(la, lb, o, n, TILE) {
                        c += pair_cost::<S, E>(cfg, xa.spread, xb.spread, ta, tb, n - o - i0 - j0);
                    }
                }
                Route::Ntt(np) => {
                    if !tiled_ntt(cfg, la, lb) {
                        c += ntt_cost::<S, E>(&np, la, lb, n - o);
                    } else {
                        for (i0, j0, ta, tb) in tiles(la, lb, o, n, ntt_tile(cfg)) {
                            c += ntt_cost::<S, E>(&np, ta, tb, n - o - i0 - j0);
                        }
                    }
                }
            }
        }
    }
    c
}

/// the estimated seconds of one convolution of la x lb terms (spreads ha and hb) taking nout outputs
fn pair_cost<S: Simd, E: Expansion<S>>(cfg: &Cfg, ha: i32, hb: i32, la: usize, lb: usize, nout: usize) -> f64 {
    let np = E::NP as f64 / 8.0;
    let pl = plan(cfg, ha, hb, la, lb).expect("a pair within T_MAX digits");
    let lc = (la + lb - 1).min(nout);
    let l = (la + lb - 1).next_power_of_two();
    let prods: usize = (pl.q0..=2 * pl.t - 2)
        .map(|q| q.min(pl.t - 1) - q.saturating_sub(pl.t - 1) + 1)
        .sum();
    let bfly = (l / 2) as f64 * (l.ilog2() as f64).max(1.0);
    0.76e-6 * np * (la + lb) as f64
        + 6.5e-9 * (pl.t + pl.nq / 2) as f64 * bfly
        + 6.2e-9 * (l / 2 + 1) as f64 * prods as f64
        + 1.1e-6 * np * lc as f64
}

/// the estimated seconds of one NTT convolution of la x lb terms taking nout outputs: the digits per coefficient, a
/// butterfly per row pair of each slab (2 t forward and nq inverse slabs, two primes), a digit product per frequency
/// and weight (two primes), and the carry and parts per output index
fn ntt_cost<S: Simd, E: Expansion<S>>(np: &NttPlan, la: usize, lb: usize, nout: usize) -> f64 {
    let npf = E::NP as f64 / 8.0;
    let (t, nq) = (np.t, 2 * np.t - 1 - np.q0);
    let lc = (la + lb - 1).min(nout);
    let l = (la + lb - 1).next_power_of_two();
    let prods: usize = (np.q0..=2 * t - 2)
        .map(|q| q.min(t - 1) - q.saturating_sub(t - 1) + 1)
        .sum();
    let bfly = (l / 2) as f64 * (l.ilog2() as f64).max(1.0);
    0.76e-6 * npf * (la + lb) as f64
        + NTT_BFLY_S * (2 * t + nq) as f64 * bfly
        + NTT_PROD_S * l as f64 * prods as f64
        + 1.1e-6 * npf * lc as f64
}

/// the cost model's seconds per butterfly of a slab (both primes) and per digit product at a frequency (both primes):
/// the fit of `calibrate_ntt` on the M5 (NEON, one thread, best of three runs), within 15% of all 15 rows
const NTT_BFLY_S: f64 = 1.1e-8;
const NTT_PROD_S: f64 = 6.3e-9;

/// 2^e for e in [-1022, 1023]
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn pow2(e: i32) -> f64 {
    f64::from_bits(((e + 1023) as u64) << 52)
}

/// x 2^n with one rounding (musl's scalbn): the factor applied in steps that keep the intermediate normal, so a
/// result past f64's range is infinite and one below it rounds to a subnormal or zero once
fn scalbn(mut x: f64, mut n: i32) -> f64 {
    const SUB: i32 = 1022 - 53;
    if n > 1023 {
        x *= pow2(1023);
        n -= 1023;
        if n > 1023 {
            x *= pow2(1023);
            n = (n - 1023).min(1023);
        }
    } else if n < -1022 {
        x *= pow2(-SUB);
        n += SUB;
        if n < -1022 {
            x *= pow2(-SUB);
            n = (n + SUB).max(-1022);
        }
    }
    x * pow2(n)
}

/// lane l of every part of v times 2^e\[l\] (`scalbn`)
fn scale_lanes<S: Simd, E: Expansion<S>>(v: &E, e: &[i32; LN]) -> E {
    let p: Vec<V8<S>> = (0..E::NP)
        .map(|i| V8::from_array(std::array::from_fn(|l| scalbn(v.part(i).to_array()[l], e[l]))))
        .collect();
    E::from_parts(&p)
}

/// per-lane factors f1, f2, each a normal power of two, with f1 f2 = 2^e (|e| <= 2044)
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn pow2_split(e: &[i32; LN]) -> (L8, L8) {
    (
        std::array::from_fn(|l| pow2(e[l] / 2)),
        std::array::from_fn(|l| pow2(e[l] - e[l] / 2)),
    )
}

/// 1.5 2^52: (x + MAGIC) - MAGIC is x rounded to an integer (to nearest, ties to even) for |x| < 2^51
const MAGIC: f64 = 6755399441055744.0;

/// x rounded to an integer on every lane (|x| < 2^51)
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn rnd<S: Simd>(x: V8<S>) -> V8<S> {
    let m = V8::splat(MAGIC);
    x.add(m).sub(m)
}

/// The digits of a coefficient's 8 lanes: lane l of x times 2^k\[l\], each part rounded to an integer (so the lane is
/// within NP / 2 of x 2^k), as t balanced 16-bit digits d\[r\] (|d| <= 2^15). Each part p is split exactly into digits
/// from its largest lane's top digit down to its smallest lane's lowest one, each digit the nearest integer to the
/// remainder over 2^(16 r) and the remainder then reduced by it (exact, since it is the remainder's low bits); the
/// digit sums are then carried into balanced form. |x 2^k| must be below 2^(16 t - 1). Public for the tests.
#[doc(hidden)]
pub fn digits<S: Simd, E: Expansion<S>>(x: &E, k: &[i32; LN], t: usize, d: &mut [V8<S>]) {
    digits_b(x, k, t, d, DB)
}

/// `digits` of b bits (|d| <= 2^(b-1), b <= 24 so that the digit sums stay exact), as the NTT forms them.
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn digits_b<S: Simd, E: Expansion<S>>(x: &E, k: &[i32; LN], t: usize, d: &mut [V8<S>], b: i32) {
    let (f1, f2) = pow2_split(k);
    let (f1, f2) = (V8::from_array(f1), V8::from_array(f2));
    for dr in d.iter_mut().take(t) {
        *dr = V8::zero();
    }
    let (one, inf) = (V8::splat(1.0), V8::splat(f64::INFINITY));
    for pi in 0..E::NP {
        let mut rem = x.part(pi).mul(f1).mul(f2);
        let a = rem.abs();
        let amax = a.hmax();
        if amax < 0.5 {
            continue;
        }
        let amin = -a.ge(one).sel(a, inf).neg().hmax();
        let rhi = (((expo(amax) - 1).max(0) / b) as usize).min(t - 1);
        let rlo = if amin.is_finite() {
            ((expo(amin) - 54).max(0) / b) as usize
        } else {
            0
        };
        for r in (rlo.min(rhi)..=rhi).rev() {
            let q = rnd(rem.mul(V8::splat(pow2(-b * r as i32))));
            d[r] = d[r].add(q);
            rem = rem.sub(q.mul(V8::splat(pow2(b * r as i32))));
        }
    }
    let (ir, r16) = (V8::splat(pow2(-b)), V8::splat(pow2(b)));
    let mut carry = V8::zero();
    for dr in d.iter_mut().take(t) {
        let v = dr.add(carry);
        let hi = rnd(v.mul(ir));
        *dr = v.sub(hi.mul(r16));
        carry = hi;
    }
    // a coefficient scaled out of f64's range (the control MUT_ZERO_LANE) leaves NaNs, which pair's 1/4 check rejects
    debug_assert!(
        carry.to_array().iter().all(|&c| c == 0.0 || !c.is_finite()),
        "digits: |x 2^k| too large"
    );
}

/// The integer v = sum_q d\[q\]\[ln\] 2^(16 q) (balanced digits of lane ln) times 2^e as out.len() parts: |v| cut
/// into chunks of 53 bits from its top bit down, each part a chunk with v's sign, so the parts do not overlap and their
/// sum is v 2^e truncated below the last chunk (2^-(53 out.len()) of v or less). Each chunk is scaled with one
/// rounding (`scalbn`), so below 2^-1022 each part rounds to the subnormal grid on its own.
fn parts_of(d: &[L8], ln: usize, e: i32, out: &mut [f64]) {
    const NL: usize = T_MAX / 2 + 3;
    assert!(d.len().div_ceil(4) < NL, "parts_of: {} digits", d.len());
    debug_assert!(
        d.iter().all(|q| q[ln].abs() <= 32768.0),
        "parts_of: digits not balanced"
    );
    // v's sign is its top nonzero digit's: balanced digits below digit k sum to under 2^(16 k - 1) (1 + 2^-16)
    let Some(top) = (0..d.len()).rev().find(|&q| d[q][ln] != 0.0) else {
        out.fill(0.0);
        return;
    };
    let neg = d[top][ln] < 0.0;
    // |v| >= 2^(16 top - 2), so its parts (at most 424 bits from its top bit down) lie above bit 16 q1: they are those
    // of floor(|v| / 2^(16 q1)), the digits from q1 times v's sign, less one where the digits below have the other sign
    let q1 = top.saturating_sub(27);
    let borrow = (0..q1)
        .rev()
        .find(|&q| d[q][ln] != 0.0)
        .is_some_and(|q| (d[q][ln] < 0.0) != neg);
    let hd = &d[q1..=top];
    let nl = hd.len().div_ceil(4) + 1;
    let mut w = [0u64; NL];
    let mut carry = -(borrow as i128);
    for (li, wl) in w.iter_mut().enumerate().take(nl) {
        let mut v = carry;
        for j in 0..4 {
            if let Some(dq) = hd.get(4 * li + j) {
                let x = dq[ln] as i64 as i128;
                v += (if neg { -x } else { x }) << (16 * j);
            }
        }
        *wl = v as u64;
        carry = v >> 64;
    }
    debug_assert_eq!(carry, 0, "parts_of: a negative magnitude");
    parts_from_mag(&w[..nl], neg, e + 16 * q1 as i32, out);
}

/// The integer of the nl little-endian limbs w (two's complement with the sign neg past them) times 2^e as out.len()
/// parts, as `parts_of` cuts it.
fn parts_from_limbs(w: &mut [u64], nl: usize, neg: bool, e: i32, out: &mut [f64]) {
    if neg {
        let mut c = true;
        for wl in w.iter_mut().take(nl) {
            let (r, cc) = (!*wl).overflowing_add(c as u64);
            *wl = r;
            c = cc;
        }
    }
    parts_from_mag(&w[..nl], neg, e, out);
}

/// The magnitude in the little-endian limbs w times 2^e as out.len() parts, negative where neg, as `parts_of` cuts it
fn parts_from_mag(w: &[u64], neg: bool, e: i32, out: &mut [f64]) {
    const M: u64 = (1u64 << 53) - 1;
    let Some(top) = (0..w.len()).rev().find(|&i| w[i] != 0) else {
        out.fill(0.0);
        return;
    };
    let hb = 64 * top as i64 + 63 - w[top].leading_zeros() as i64;
    let sg = if neg { -1.0 } else { 1.0 };
    let part = |c: u64, ex: i64| {
        if c == 0 {
            0.0
        } else {
            scalbn(sg * c as f64, ex.clamp(-4000, 4000) as i32)
        }
    };
    let at = |i: usize| w.get(i).copied().unwrap_or(0);
    // eight parts of a magnitude of 424 bits or more: those bits shifted down to bits 0..424 of seven limbs, where part
    // j is bits 371 - 53 j up at a fixed place
    let low = hb - 423;
    if out.len() == 8 && low >= 0 {
        let (off, sh) = ((low / 64) as usize, (low % 64) as u32);
        let r: [u64; 7] = std::array::from_fn(|i| {
            let lo = at(off + i) >> sh;
            if sh == 0 {
                lo
            } else {
                lo | (at(off + i + 1) << (64 - sh))
            }
        });
        for (j, o) in out.iter_mut().enumerate() {
            let p = 371 - 53 * j;
            let (li, bo) = (p / 64, (p % 64) as u32);
            let hi = if bo > 0 && li + 1 < 7 {
                r[li + 1] << (64 - bo)
            } else {
                0
            };
            *o = part(((r[li] >> bo) | hi) & M, low + p as i64 + e as i64);
        }
        return;
    }
    let bit = |b: i64| -> u64 {
        // bits b..b + 53 of |v| (zero below bit 0)
        if b + 53 <= 0 {
            return 0;
        }
        let (bb, sh) = if b < 0 { (0, -b) } else { (b, 0) };
        let (li, bo) = ((bb / 64) as usize, (bb % 64) as u32);
        let hi = if bo > 0 { at(li + 1) << (64 - bo) } else { 0 };
        ((((at(li) >> bo) | hi) & M) << sh) & M
    };
    for (j, o) in out.iter_mut().enumerate() {
        let b = hb - 52 - 53 * j as i64;
        *o = part(bit(b), b + e as i64);
    }
}

/// `parts_of` of b-bit digits d\[q\]\[ln\] (|d| <= 2^23, as i64): the integer sum_q d\[q\]\[ln\] 2^(b q) times 2^e as
/// out.len() parts.
fn parts_of_b(d: &[[i64; LN]], ln: usize, b: i32, e: i32, out: &mut [f64]) {
    let nl = (d.len() * b as usize).div_ceil(64) + 1;
    assert!(nl <= NTT_NL, "parts_of_b: {} digits", d.len());
    let mut sum = [0i128; NTT_NL];
    for (q, dq) in d.iter().enumerate() {
        let p = q * b as usize;
        sum[p / 64] += (dq[ln] as i128) << (p % 64);
    }
    let mut w = [0u64; NTT_NL];
    let mut carry: i128 = 0;
    for (wl, sl) in w.iter_mut().zip(&sum).take(nl) {
        let v = sl + carry;
        *wl = v as u64;
        carry = v >> 64;
    }
    parts_from_limbs(&mut w, nl, carry < 0, e, out);
}

/// FFT tables of length 2^m: twiddles exp(-2 pi i k / L), k < L/2, and the bit reversal
struct Tables {
    tw: Vec<(f64, f64)>,
    rev: Vec<usize>,
}

/// (cos a, sin a) of a = 2 pi r / n, each rounded once to f64 from the quad-double value, for 0 <= r <= n / 8
fn octant(r: usize, n: usize) -> (f64, f64) {
    let (s, c) = QD::TWO_PI.mul_f(r as f64).mul_pwr2(1.0 / n as f64).sin_cos();
    (c.to_f64(), s.to_f64())
}

/// The twiddles exp(-2 pi i k / n), k < n / 2, n a power of two from 8: each part the real value rounded once, from the
/// first octant's quad-double sines and cosines and the symmetries of the circle, so that no part comes from the
/// platform's libm and every angle that is a multiple of pi/2 is exact.
fn twiddles(n: usize) -> Vec<(f64, f64)> {
    debug_assert!(n.is_power_of_two() && n >= 8);
    let oct: Vec<(f64, f64)> = (0..=n / 8).map(|r| octant(r, n)).collect();
    (0..n / 2)
        .map(|k| {
            let (quad, r) = (k / (n / 4), k % (n / 4));
            // a = 2 pi r / n lies in [0, pi/2); past pi/4 its cosine is the sine of pi/2 - a and the reverse
            let (c, s) = if r <= n / 8 {
                oct[r]
            } else {
                let (c, s) = oct[n / 4 - r];
                (s, c)
            };
            // pi/2 + a has cosine -sin a and sine cos a; 0 - s keeps the zero of a = 0 positive
            if quad == 0 {
                (c, -s)
            } else {
                (0.0 - s, -c)
            }
        })
        .collect()
}

/// The tables of lengths 2^0 to 2^LMAX_LOG2, the shorter ones the longest's entries at a stride. `planted`: the control
/// of `MUT_FFT_TWIDDLE`, the cosine of the angle pi/4 one ulp up.
fn tables(m: usize, planted: bool) -> &'static Tables {
    static T: [OnceLock<Vec<Tables>>; 2] = [OnceLock::new(), OnceLock::new()];
    &T[planted as usize].get_or_init(|| {
        let mut top = twiddles(1 << LMAX_LOG2);
        if planted {
            let k = 1 << (LMAX_LOG2 - 3);
            top[k].0 = f64::from_bits(top[k].0.to_bits() + 1);
        }
        (0..=LMAX_LOG2)
            .map(|m| {
                let l = 1usize << m;
                let tw = (0..l / 2).map(|k| top[k << (LMAX_LOG2 - m)]).collect();
                let rev = (0..l)
                    .map(|i| {
                        if m == 0 {
                            0
                        } else {
                            i.reverse_bits() >> (usize::BITS as usize - m)
                        }
                    })
                    .collect();
                Tables { tw, rev }
            })
            .collect()
    })[m]
}

/// The f64 FFT's twiddles exp(-2 pi i k / L), k < L / 2, of length L = 2^m <= 2^13 as (cos, sin) pairs, with the
/// control of `cfg` (`MUT_FFT_TWIDDLE`). Public for the bit-identity fingerprint.
#[doc(hidden)]
pub fn fft_twiddles(m: usize, cfg: &Cfg) -> &'static [(f64, f64)] {
    &tables(m, cfg.code() == MUT_FFT_TWIDDLE).tw
}

/// a row of a slab: 8 lanes' real parts, then their imaginary parts
type C8<S> = [V8<S>; 2];

#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn c0<S: Simd>() -> C8<S> {
    [V8::zero(), V8::zero()]
}

/// rows of a slab block: a pair's spectra are finished, multiplied and started back block by block, each slab's block
/// (32 KiB) in L1
const BLK: usize = 256;

/// stages h = h0, h0 / 2, ..., h1 of the in-place forward DIF FFT of one slab of L rows (rows nz.. zero on input), on
/// its rows r (whole groups of 2h); after all stages the output is in bit-reversed row order
fn dif_stages<S: Simd>(x: &mut [C8<S>], tb: &Tables, nz: usize, h0: usize, h1: usize, r: std::ops::Range<usize>) {
    let l = x.len();
    let mut h = h0;
    while h >= h1.max(1) {
        let step = l / (2 * h);
        // the first stage's upper inputs are zero from row nz
        let first = h == l / 2;
        for g in r.clone().step_by(2 * h) {
            let (lo, hi) = x[g..g + 2 * h].split_at_mut(h);
            for (k, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
                let (wr, wi) = tb.tw[k * step];
                let (wr, wi) = (V8::splat(wr), V8::splat(wi));
                if first && g + k + h >= nz {
                    if g + k >= nz {
                        continue;
                    }
                    let (ur, ui) = (a[0], a[1]);
                    *b = [ur.fma(wr, ui.mul(wi).neg()), ur.fma(wi, ui.mul(wr))];
                } else {
                    let (ur, ui, vr, vi) = (a[0], a[1], b[0], b[1]);
                    *a = [ur.add(vr), ui.add(vi)];
                    let (dr, di) = (ur.sub(vr), ui.sub(vi));
                    *b = [dr.fma(wr, di.mul(wi).neg()), dr.fma(wi, di.mul(wr))];
                }
            }
        }
        h /= 2;
    }
}

/// stages h = h0, 2 h0, ..., h1 of the in-place inverse DIT FFT (unnormalized, conjugate twiddles) of one slab, on
/// its rows r (whole groups of 2h); after all stages bit-reversed rows are in natural row order
fn dit_stages<S: Simd>(x: &mut [C8<S>], tb: &Tables, h0: usize, h1: usize, r: std::ops::Range<usize>) {
    let l = x.len();
    let mut h = h0;
    while h <= h1 && h < l {
        let step = l / (2 * h);
        for g in r.clone().step_by(2 * h) {
            let (lo, hi) = x[g..g + 2 * h].split_at_mut(h);
            for (k, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
                let (wr, wi) = tb.tw[k * step];
                let (wr, wi) = (V8::splat(wr), V8::splat(wi));
                let (vr, vi) = (b[0], b[1]);
                let tr = vr.fma(wr, vi.mul(wi));
                let ti = vi.fma(wr, vr.mul(wi).neg());
                let (ur, ui) = (a[0], a[1]);
                *a = [ur.add(tr), ui.add(ti)];
                *b = [ur.sub(tr), ui.sub(ti)];
            }
        }
        h *= 2;
    }
}

/// The slab blocks of bl rows, nb of them, in groups that hold each row's conjugate partner: block 0, then in each
/// octave [K bl, 2K bl) of rows block b with block 3K - 1 - b, as the partner of bit-reversed row j in [2^k, 2^(k+1))
/// (the row of frequency -f where j is f's) is row 3 2^k - 1 - j
fn mirror_blocks(nb: usize) -> impl Iterator<Item = (usize, usize)> {
    std::iter::once((0, 0)).chain(
        std::iter::successors(Some(1usize), |k| Some(2 * k))
            .take_while(move |&k| k < nb)
            .flat_map(|k| (k..k + k.div_ceil(2)).map(move |b| (b, 3 * k - 1 - b))),
    )
}

/// what fixes a factor's transform: its slice's address and length, the coefficients used, the block's start and
/// frame, t and L
type XKey = (usize, usize, usize, usize, [i32; LN], usize, usize);

/// The factor of a square that the next squares of its side share: a relaxed product's squares at (m s + 1, s + 1)
/// share y's block from s + 1, their transposes x's
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fixed {
    X,
    Y,
}

/// A fixed factor's transforms kept from one square to the next of its side (`crate::dual::Lane::block_mul_kept`): one
/// for an expansion lane, and one for the value and one per tangent for a dual lane. Each is used again only where the
/// factor's parts and its plan are those it was formed for, so a product's bits are those it has without it.
#[derive(Default)]
pub struct Kept(Option<Box<dyn std::any::Any + Send + Sync>>);

impl Kept {
    /// the first n kept transforms, of backend S
    fn slots<S: Simd>(&mut self, n: usize) -> &mut [KeptT<S>] {
        if !self.0.as_ref().is_some_and(|x| x.is::<Vec<KeptT<S>>>()) {
            self.0 = Some(Box::new(Vec::<KeptT<S>>::new()));
        }
        let v = self.0.as_mut().and_then(|x| x.downcast_mut::<Vec<KeptT<S>>>());
        let v = v.expect("this backend's kept transforms");
        if v.len() < n {
            v.resize_with(n, KeptT::default);
        }
        &mut v[..n]
    }
}

/// `Relaxed::keep_max` by default: the transforms of sides up to 1024 kept, about 16 MiB per octo-double lane vector,
/// twice that for one tangent
pub const KEEP_MAX: usize = 1024;

/// a factor's keeper in one call of `mullow_kept`: a kept transform, or the thread's own (`Work::kl`), which keeps a
/// factor's transform for the next call of the thread that has the same factor
enum Keep<'a, S: Simd> {
    Slot(&'a mut KeptT<S>),
    Local,
}

impl<'a, S: Simd> Keep<'a, S> {
    /// the kept transform of a `Slot`
    fn slot(self) -> &'a mut KeptT<S> {
        match self {
            Keep::Slot(k) => k,
            Keep::Local => unreachable!("the thread's keeper as a slot"),
        }
    }
}

/// the plan of a kept transform: terms, the block's start and frame, the slope, digits, transform length, control
type KeptKey = (usize, usize, [i32; LN], [i32; LN], usize, usize, u8);

/// a kept transform: its plan, the factor's parts bit for bit, and the transformed slabs
struct KeptT<S: Simd> {
    key: Option<KeptKey>,
    bits: Vec<u64>,
    slabs: Vec<C8<S>>,
}

impl<S: Simd> Default for KeptT<S> {
    fn default() -> Self {
        KeptT {
            key: None,
            bits: Vec::new(),
            slabs: Vec::new(),
        }
    }
}

impl<S: Simd> KeptT<S> {
    /// Whether this is the transform of v with the plan key (or, under MUT_KEPT_STALE, any transform of that plan):
    /// then its slabs are swapped into sl, the scratch's. Otherwise it takes v and the plan, to be given the slabs that
    /// the pair forms (`back`).
    fn take<E: Expansion<S>>(&mut self, key: KeptKey, v: &[E], sl: &mut Vec<C8<S>>) -> bool {
        let stale = key.6 == MUT_KEPT_STALE && self.key == Some(key);
        if stale || self.holds(&key, v) {
            std::mem::swap(&mut self.slabs, sl);
            true
        } else {
            self.set(key, v);
            false
        }
    }
    /// The slabs back from the scratch after a hit, or those formed after a miss: the thread's own keeper (`own`) takes
    /// them, and a kept transform a copy, so that it takes only its own room and not that of the scratch's largest
    /// product
    fn back(&mut self, hit: bool, own: bool, sl: &mut Vec<C8<S>>) {
        if hit || own {
            std::mem::swap(&mut self.slabs, sl);
        } else {
            self.slabs.clear();
            self.slabs.extend_from_slice(sl);
        }
    }
    /// whether the transform is of v with the plan key
    fn holds<E: Expansion<S>>(&self, key: &KeptKey, v: &[E]) -> bool {
        self.key.as_ref() == Some(key)
            && self.bits.len() == v.len() * E::NP * LN
            && v.iter()
                .zip(self.bits.chunks_exact(E::NP * LN))
                .all(|(e, b)| (0..E::NP).all(|p| e.part(p).to_array().map(f64::to_bits)[..] == b[p * LN..(p + 1) * LN]))
    }
    fn set<E: Expansion<S>>(&mut self, key: KeptKey, v: &[E]) {
        self.key = Some(key);
        self.bits.clear();
        for e in v {
            for p in 0..E::NP {
                self.bits.extend_from_slice(&e.part(p).to_array().map(f64::to_bits));
            }
        }
    }
}

/// scratch of a block pair
struct Work<S: Simd> {
    xs: Vec<C8<S>>,
    /// what xs is the whole forward transform of, in this call
    xkey: Option<XKey>,
    ys: Vec<C8<S>>,
    vs: Vec<C8<S>>,
    dig: Vec<V8<S>>,
    dl: Vec<L8>,
    xh: Vec<[V8<S>; 3]>,
    yh: Vec<[V8<S>; 2]>,
    cq: Vec<V8<S>>,
    /// a factor's transform that the thread's next call may share (`Keep::Local`)
    kl: KeptT<S>,
}

impl<S: Simd> Work<S> {
    fn new() -> Self {
        Work {
            xs: Vec::new(),
            xkey: None,
            ys: Vec::new(),
            vs: Vec::new(),
            dig: Vec::new(),
            dl: Vec::new(),
            xh: Vec::new(),
            yh: Vec::new(),
            cq: Vec::new(),
            kl: KeptT::default(),
        }
    }
}

/// a block's first `len` coefficients as t digits in t/2 slabs of L rows (digit 2u in the real parts and 2u + 1 in
/// the imaginary parts of slab u), then the stages of each slab's forward FFT that span more than a slab block
#[allow(clippy::too_many_arguments)]
fn load<S: Simd, E: Expansion<S>>(
    a: &[E],
    len: usize,
    start: usize,
    frame: &[i32; LN],
    s: &[i32; LN],
    t: usize,
    l: usize,
    xs: &mut Vec<C8<S>>,
    dig: &mut Vec<V8<S>>,
    tb: &Tables,
    mutate: u8,
) {
    let w = DB * t as i32 - 2;
    xs.clear();
    xs.resize(t / 2 * l, c0());
    dig.resize(t, V8::zero());
    for (i, v) in a.iter().enumerate().take(len) {
        // a zero lane is not scaled: its scale can lie outside f64's range, and 0 times infinity is not zero
        let hi = v.part(0).to_array();
        let k: [i32; LN] = std::array::from_fn(|ln| {
            if hi[ln] == 0.0 && mutate != MUT_ZERO_LANE {
                0
            } else {
                s[ln] * (start + i) as i32 + w - frame[ln]
            }
        });
        digits(v, &k, t, dig);
        for u in 0..t / 2 {
            xs[u * l + i] = [dig[2 * u], dig[2 * u + 1]];
        }
    }
    for slab in xs.chunks_exact_mut(l) {
        dif_stages(slab, tb, len, l / 2, BLK, 0..l);
    }
}

/// the spectra (twice them) of digits 2u and 2u + 1 at frequency f from slab rows f (z) and -f (w): z + conj w, and
/// -i (z - conj w), each as (re, im, -im)
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn unpack3<S: Simd>(z: &C8<S>, w: &C8<S>) -> ([V8<S>; 3], [V8<S>; 3]) {
    let (zr, zi, wr, wi) = (z[0], z[1], w[0], w[1]);
    let (ei, oi) = (zi.sub(wi), wr.sub(zr));
    ([zr.add(wr), ei, ei.neg()], [zi.add(wi), oi, oi.neg()])
}

/// `unpack3` without the negated imaginary parts
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn unpack2<S: Simd>(z: &C8<S>, w: &C8<S>) -> ([V8<S>; 2], [V8<S>; 2]) {
    let (zr, zi, wr, wi) = (z[0], z[1], w[0], w[1]);
    ([zr.add(wr), zi.sub(wi)], [zi.add(wi), wr.sub(zr)])
}

/// (ar, ai) += x y, x = (re, im, -im), y = (re, im)
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn cmac<S: Simd>(ar: &mut V8<S>, ai: &mut V8<S>, x: &[V8<S>; 3], y: &[V8<S>; 2]) {
    *ar = x[0].fma(y[0], x[2].fma(y[1], *ar));
    *ai = x[0].fma(y[1], x[1].fma(y[0], *ai));
}

/// C_q = sum_(r + r' = q) X_r Y_r' for q = q0..=2t-2 at one frequency, x\[r\] holding (re, im, -im) of digit r and
/// y\[r\] (re, im); C_q into c\[2(q - q0)\] (re), c\[2(q - q0) + 1\] (im). Weights in pairs q, q + 1, which share
/// each x_r.
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn conv<S: Simd>(x: &[[V8<S>; 3]], y: &[[V8<S>; 2]], t: usize, q0: usize, c: &mut [V8<S>]) {
    let qe = 2 * t - 2;
    let mut q = q0;
    while q < qe {
        let (lo, hi) = (q.saturating_sub(t - 1), q.min(t - 1));
        let (lo1, hi1) = ((q + 1).saturating_sub(t - 1), (q + 1).min(t - 1));
        let (mut ar, mut ai, mut br, mut bi) = (V8::zero(), V8::zero(), V8::zero(), V8::zero());
        if lo < lo1 {
            cmac(&mut ar, &mut ai, &x[lo], &y[q - lo]);
        }
        // y_(q+1-r) loaded again, not kept from the step before: the four sums and x_r then fit in NEON's 32
        // registers lane by lane, none spilled
        for (xv, (y0, y1)) in x[lo1..=hi].iter().zip(
            y[q - hi..=q - lo1]
                .iter()
                .rev()
                .zip(y[q + 1 - hi..=q + 1 - lo1].iter().rev()),
        ) {
            ar = xv[0].fma(y0[0], xv[2].fma(y0[1], ar));
            ai = xv[0].fma(y0[1], xv[1].fma(y0[0], ai));
            br = xv[0].fma(y1[0], xv[2].fma(y1[1], br));
            bi = xv[0].fma(y1[1], xv[1].fma(y1[0], bi));
        }
        if hi1 > hi {
            cmac(&mut br, &mut bi, &x[hi1], &y[q + 1 - hi1]);
        }
        let j = 2 * (q - q0);
        c[j] = ar;
        c[j + 1] = ai;
        c[j + 2] = br;
        c[j + 3] = bi;
        q += 2;
    }
    if q == qe {
        let (lo, hi) = (q.saturating_sub(t - 1), q.min(t - 1));
        let (mut ar, mut ai) = (V8::zero(), V8::zero());
        for (xv, yv) in x[lo..=hi].iter().zip(y[q - hi..=q - lo].iter().rev()) {
            cmac(&mut ar, &mut ai, xv, yv);
        }
        let j = 2 * (q - q0);
        c[j] = ar;
        c[j + 1] = ai;
    }
}

/// One block pair by convolution: x (block xa of a, from xa.start) times y (block xb of b), output indices
/// o..o + nout added into acc. False, with acc unchanged, when an inverse transform's value lies 1/4 or more from its
/// integer (or is not a number), so the caller forms the pair term by term.
#[allow(clippy::too_many_arguments)]
fn pair<S: Simd, E: Expansion<S>>(
    x: &[E],
    y: &[E],
    xa: &Block,
    xb: &Block,
    s: &[i32; LN],
    nout: usize,
    o: usize,
    cfg: &Cfg,
    e2: i32,
    acc: &mut [E::Acc],
    st: &mut Stats,
    ws: &mut Work<S>,
    kx: Option<Keep<S>>,
    ky: Option<Keep<S>>,
) -> bool {
    let (la, lb) = (x.len().min(nout), y.len().min(nout));
    let lc = (la + lb - 1).min(nout);
    let m = (la + lb - 1).next_power_of_two().trailing_zeros() as usize;
    debug_assert!(m <= LMAX_LOG2, "series: block pair of {} terms", la + lb - 1);
    let l = 1usize << m;
    let tb = tables(m, cfg.code() == MUT_FFT_TWIDDLE);
    let Plan { t, w, q0, nq } = plan(cfg, xa.spread, xb.spread, la, lb).expect("a pair within T_MAX digits");
    st.digits = st.digits.max(t);
    // x's transform from the pair before when its x was the same (consecutive pairs of a block, or tiles of a tile of
    // a), the same digits and length
    let xkey = (x.as_ptr() as usize, x.len(), la, xa.start, xa.frame, t, l);
    let stale = cfg.code() == MUT_STALE_X && ws.xkey.is_some_and(|k| (k.5, k.6) == (t, l));
    // the factors' transforms from earlier calls, where their parts and plan are the same
    let mut kl = std::mem::take(&mut ws.kl);
    let (ox, oy) = (matches!(kx, Some(Keep::Local)), matches!(ky, Some(Keep::Local)));
    let (mut rx, mut ry) = match (kx, ky) {
        (Some(Keep::Local), Some(Keep::Local)) => unreachable!("both factors of a pair kept by the thread"),
        (Some(Keep::Local), y) => (Some(&mut kl), y.map(Keep::slot)),
        (x, Some(Keep::Local)) => (x.map(Keep::slot), Some(&mut kl)),
        (x, y) => (x.map(Keep::slot), y.map(Keep::slot)),
    };
    let kx = rx
        .as_mut()
        .is_some_and(|k| k.take((la, xa.start, xa.frame, *s, t, l, cfg.code()), &x[..la], &mut ws.xs));
    let ky = ry
        .as_mut()
        .is_some_and(|k| k.take((lb, xb.start, xb.frame, *s, t, l, cfg.code()), &y[..lb], &mut ws.ys));
    if kx {
        ws.xkey = None;
    }
    let xdone = kx || ws.xkey == Some(xkey) || stale;
    st.reused += (xdone || ky) as usize;
    if !xdone {
        ws.xkey = None;
        load(
            x,
            la,
            xa.start,
            &xa.frame,
            s,
            t,
            l,
            &mut ws.xs,
            &mut ws.dig,
            tb,
            cfg.code(),
        );
    }
    if !ky {
        load(
            y,
            lb,
            xb.start,
            &xb.frame,
            s,
            t,
            l,
            &mut ws.ys,
            &mut ws.dig,
            tb,
            cfg.code(),
        );
    }
    ws.vs.clear();
    ws.vs.resize(nq / 2 * l, c0());
    ws.xh.resize(t, [V8::zero(); 3]);
    ws.yh.resize(t, [V8::zero(); 2]);
    ws.cq.resize(2 * nq, V8::zero());
    // the padding weight (nq past 2t - 1 - q0), which conv does not write
    for c in ws.cq[2 * (2 * t - 1 - q0)..].iter_mut() {
        *c = V8::zero();
    }
    // block by block with its mirror, whose rows hold the conjugate partners: the forward transforms' last stages
    // (within the block), the spectra multiplied, the inverse transforms' first stages, while the blocks are in cache
    let bl = BLK.min(l);
    for (b0, b1) in mirror_blocks(l / bl) {
        let firsts = [b0 * bl, b1 * bl];
        let firsts = &firsts[..1 + (b1 != b0) as usize];
        // the slabs of x and y only when they are not already transformed
        let xsl = if xdone { &mut ws.xs[..0] } else { &mut ws.xs[..] };
        let ysl = if ky { &mut ws.ys[..0] } else { &mut ws.ys[..] };
        for (sl, nz) in xsl
            .chunks_exact_mut(l)
            .map(|sl| (sl, la))
            .chain(ysl.chunks_exact_mut(l).map(|sl| (sl, lb)))
        {
            for &r0 in firsts {
                dif_stages(sl, tb, nz, bl / 2, 1, r0..r0 + bl);
            }
        }
        for j in firsts.iter().flat_map(|&r0| r0..r0 + bl) {
            // frequency f and its conjugate -f once, from f <= L/2 (0 and L/2 are their own)
            let f = tb.rev[j];
            if f > l / 2 {
                continue;
            }
            let (pf, pg) = (j, tb.rev[(l - f) & (l - 1)]);
            for u in 0..t / 2 {
                (ws.xh[2 * u], ws.xh[2 * u + 1]) = unpack3(&ws.xs[u * l + pf], &ws.xs[u * l + pg]);
                (ws.yh[2 * u], ws.yh[2 * u + 1]) = unpack2(&ws.ys[u * l + pf], &ws.ys[u * l + pg]);
            }
            conv(&ws.xh, &ws.yh, t, q0, &mut ws.cq);
            // the inverse's input at rows f and -f: C_(2u) + i C_(2u+1), and at -f the conjugates' combination
            for u in 0..nq / 2 {
                let (er, ei, or, oi) = (ws.cq[4 * u], ws.cq[4 * u + 1], ws.cq[4 * u + 2], ws.cq[4 * u + 3]);
                let (rf, rg) = (u * l + pf, u * l + pg);
                if pf == pg {
                    ws.vs[rf] = [er, or];
                } else {
                    ws.vs[rf] = [er.sub(oi), ei.add(or)];
                    ws.vs[rg] = [er.add(oi), or.sub(ei)];
                }
            }
        }
        for sl in ws.vs.chunks_exact_mut(l) {
            for &r0 in firsts {
                dit_stages(sl, tb, 1, bl / 2, r0..r0 + bl);
            }
        }
    }
    if !xdone {
        ws.xkey = Some(xkey);
    }
    // the kept transforms back to their keepers
    if let Some(k) = rx {
        k.back(kx, ox, &mut ws.xs);
        if ox {
            ws.xkey = None;
        }
    }
    if let Some(k) = ry {
        k.back(ky, oy, &mut ws.ys);
    }
    ws.kl = kl;
    for slab in ws.vs.chunks_exact_mut(l) {
        dit_stages(slab, tb, bl, l / 2, 0..l);
    }
    // each unpacked spectrum was twice its value, so each product four times: the inverse is scaled by 1/(4L)
    let sc = 0.25 / l as f64;
    let scv = V8::splat(sc);
    // every value used within 1/4 of its integer, checked before any is added
    let mut frac = V8::zero();
    // lanes whose distance from the integer is not a number (a NaN or infinity in a factor), which V8::max can drop
    let mut bad = V8::zero().ne(V8::zero());
    for mi in 0..lc {
        for qi in 0..nq {
            let z = ws.vs[qi / 2 * l + mi][qi % 2].mul(scv);
            let e = z.sub(rnd(z)).abs();
            bad = bad.or(e.ne(e));
            frac = frac.max(e);
        }
    }
    let fr = if bad.bits() != 0 { f64::INFINITY } else { frac.hmax() };
    st.max_frac = st.max_frac.max(fr);
    if fr.is_nan() || fr >= 0.25 {
        return false;
    }
    let nd = 2 * t + 2 - q0;
    ws.dig.resize(nd, V8::zero());
    ws.dl.resize(nd, [0.0; LN]);
    let (ir, r16) = (V8::splat(IR16), V8::splat(R16));
    // the control MUT_SLOPE: the outputs unscaled with the slope plus one
    let ds = (cfg.code() == MUT_SLOPE) as i32;
    let mut pv = [[0.0f64; 8]; LN];
    for mi in 0..lc {
        let mut carry = V8::zero();
        for qi in 0..nd {
            let mut v = carry;
            if qi < nq {
                v = v.add(rnd(ws.vs[qi / 2 * l + mi][qi % 2].mul(scv)));
            }
            let hi = rnd(v.mul(ir));
            ws.dig[qi] = v.sub(hi.mul(r16));
            carry = hi;
        }
        debug_assert!(
            carry.to_array().iter().all(|&c| c == 0.0),
            "series: digits past the top"
        );
        let k = o + mi;
        let e0: [i32; LN] = std::array::from_fn(|ln| {
            xa.frame[ln] + xb.frame[ln] - 2 * w - (s[ln] + ds) * k as i32 + DB * q0 as i32 + e2
        });
        // the chunks' weights 2^(48 c + e0): near the top of f64's range a balanced chunk can exceed f64::MAX where
        // the value does not (the digits' signs differ), so there the exact cut below
        let nc = nd.div_ceil(3);
        let top = e0.iter().copied().max().unwrap_or(0) + 48 * nc as i32;
        if E::NP <= 4 && (top <= 960 || cfg.code() == MUT_CHUNK_TOP) {
            // double- and quad-double: the integer in chunks of three digits, each exact in f64 (an integer below
            // 2^48), the top chunk first, each scaled by its weight 2^(48 c + e0) and added into the accumulator, which
            // rounds the sum to the expansion's precision (2^-(53 NP) of the value, about)
            let (r16, r32) = (V8::splat(R16), V8::splat(R16 * R16));
            for c in (0..nc).rev() {
                let q = 3 * c;
                let mut v = ws.dig[q];
                if q + 1 < nd {
                    v = v.add(ws.dig[q + 1].mul(r16));
                }
                if q + 2 < nd {
                    v = v.add(ws.dig[q + 2].mul(r32));
                }
                if v.ne(V8::zero()).bits() == 0 {
                    continue;
                }
                let ex: [i32; LN] = std::array::from_fn(|ln| (e0[ln] + 48 * c as i32).clamp(-2044, 2044));
                let (f1, f2) = pow2_split(&ex);
                let mut parts = [V8::zero(); 4];
                parts[0] = v.mul(V8::from_array(f1)).mul(V8::from_array(f2));
                E::acc_parts(&mut acc[k], &parts[..E::NP]);
            }
            continue;
        }
        // octo-double: the integer at index k on each lane, digit 0 of weight 2^e0, as eight 53-bit parts
        for (dl, d) in ws.dl.iter_mut().zip(&ws.dig) {
            *dl = d.to_array();
        }
        for (ln, pl) in pv.iter_mut().enumerate() {
            parts_of(&ws.dl[..nd], ln, e0[ln], &mut pl[..E::NP]);
        }
        let parts: [V8<S>; 8] = std::array::from_fn(|q| V8::from_array(std::array::from_fn(|ln| pv[ln][q])));
        E::acc_parts(&mut acc[k], &parts[..E::NP]);
    }
    true
}

/// The digits of a pair's two factors by the NTT's plan: t digits of b bits per coefficient.
struct NttSource<'a, S: Simd, E: Expansion<S>> {
    x: &'a [E],
    y: &'a [E],
    xa: &'a Block,
    xb: &'a Block,
    s: &'a [i32; LN],
    np: &'a NttPlan,
    _s: std::marker::PhantomData<fn() -> S>,
}

impl<S: Simd, E: Expansion<S>> ntt::Source for NttSource<'_, S, E> {
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn digits(&self, which: usize, i0: usize, i1: usize, put: &mut dyn FnMut(usize, &[[i32; LN]])) {
        let (a, blk) = if which == 0 {
            (self.x, self.xa)
        } else {
            (self.y, self.xb)
        };
        let np = self.np;
        let mut dig = vec![V8::<S>::zero(); np.t];
        let mut row = vec![[0i32; LN]; np.t];
        for (i, v) in a.iter().enumerate().take(i1).skip(i0) {
            // a zero lane is not scaled, as in `load`
            let hi = v.part(0).to_array();
            let k: [i32; LN] = std::array::from_fn(|ln| {
                if hi[ln] == 0.0 {
                    0
                } else {
                    self.s[ln] * (blk.start + i) as i32 + np.w - blk.frame[ln]
                }
            });
            digits_b(v, &k, np.t, &mut dig, np.b);
            for (r, dr) in dig.iter().enumerate() {
                let a = dr.to_array();
                row[r] = std::array::from_fn(|ln| a[ln] as i32);
            }
            put(i, &row);
        }
    }
}

/// A pointer to the accumulators, of which each thread of a convolution takes only its own rows.
struct AccPtr<A>(*mut A);

// SAFETY: `ntt::conv` gives each output row to one thread.
unsafe impl<A: Send> Send for AccPtr<A> {}
unsafe impl<A: Send> Sync for AccPtr<A> {}

/// A pair's output rows into the accumulators: the weights as digits, then the parts.
struct NttSink<'a, S: Simd, E: Expansion<S>> {
    acc: AccPtr<E::Acc>,
    len: usize,
    o: usize,
    xa: &'a Block,
    xb: &'a Block,
    s: &'a [i32; LN],
    np: &'a NttPlan,
    nq: usize,
    cfg: &'a Cfg,
    e2: i32,
    _s: std::marker::PhantomData<fn() -> S>,
}

/// one thread's scratch for its rows: the digits of a row's weights and the parts of its lanes
struct NttLocal {
    dg: Vec<[i64; LN]>,
    pv: [[f64; 8]; LN],
}

impl<S: Simd, E: Expansion<S>> ntt::Sink for NttSink<'_, S, E> {
    type Local = NttLocal;

    fn local(&self) -> NttLocal {
        // the weights' carry leaves at most 62 - b bits past the last weight: 3 more digits for b >= 21, 4 for b >= 16
        NttLocal {
            dg: vec![[0; LN]; self.nq + 4],
            pv: [[0.0; 8]; LN],
        }
    }

    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn row(&self, local: &mut NttLocal, mi: usize, wq: &[[i64; LN]]) {
        let NttPlan { w, b, q0, .. } = *self.np;
        let (nq, cfg) = (self.nq, self.cfg);
        let NttLocal { dg, pv } = local;
        // the control MUT_SLOPE: the outputs unscaled with the slope plus one
        let ds = (cfg.code() == MUT_SLOPE) as i32;
        let half = 1i64 << (b - 1);
        // the chunks of dd and qd: as many digits as stay exact in f64
        let m = (52 / b) as usize;
        // the weights as balanced digits of b bits, digit 0 of weight 2^(b q0)
        let mut carry = [0i64; LN];
        let mut nd = 0;
        while nd < nq || carry.iter().any(|&c| c != 0) {
            assert!(nd < dg.len(), "series: digits past the top");
            let row = &mut dg[nd];
            for ln in 0..LN {
                let v = carry[ln] + if nd < nq { wq[nd][ln] } else { 0 };
                let hi = (v + half) >> b;
                row[ln] = v - (hi << b);
                carry[ln] = hi;
            }
            nd += 1;
        }
        let k = self.o + mi;
        assert!(k < self.len, "series: NTT output row past the accumulators");
        // SAFETY: row k is this call's alone, and k is within the accumulators
        let acc = unsafe { &mut *self.acc.0.add(k) };
        let (xa, xb, s, e2) = (self.xa, self.xb, self.s, self.e2);
        let e0: [i32; LN] = std::array::from_fn(|ln| {
            xa.frame[ln] + xb.frame[ln] - 2 * w - (s[ln] + ds) * k as i32 + b * q0 as i32 + e2
        });
        // see `pair`: a chunk's weight 2^(m b c + e0) near the top of f64's range, else the exact cut below
        let nc = nd.div_ceil(m);
        let top = e0.iter().copied().max().unwrap_or(0) + m as i32 * b * nc as i32;
        if E::NP <= 4 && (top <= 960 || cfg.code() == MUT_CHUNK_TOP) {
            for c in (0..nc).rev() {
                let q = m * c;
                let v: [f64; LN] = std::array::from_fn(|ln| {
                    (0..m)
                        .filter(|j| q + j < nd)
                        .map(|j| dg[q + j][ln] << (b as usize * j))
                        .sum::<i64>() as f64
                });
                if v.iter().all(|&u| u == 0.0) {
                    continue;
                }
                let ex: [i32; LN] = std::array::from_fn(|ln| (e0[ln] + m as i32 * b * c as i32).clamp(-2044, 2044));
                let (f1, f2) = pow2_split(&ex);
                let mut parts = [V8::zero(); 4];
                parts[0] = V8::from_array(v).mul(V8::from_array(f1)).mul(V8::from_array(f2));
                E::acc_parts(acc, &parts[..E::NP]);
            }
            return;
        }
        for (ln, pl) in pv.iter_mut().enumerate() {
            parts_of_b(&dg[..nd], ln, b, e0[ln], &mut pl[..E::NP]);
        }
        let parts: [V8<S>; 8] = std::array::from_fn(|q| V8::from_array(std::array::from_fn(|ln| pv[ln][q])));
        E::acc_parts(acc, &parts[..E::NP]);
    }
}

/// One block pair by the NTT, as `pair` forms it with the weights exact: no check and no fallback.
#[allow(clippy::too_many_arguments)]
fn pair_ntt<S: Simd, E: Expansion<S>>(
    x: &[E],
    y: &[E],
    xa: &Block,
    xb: &Block,
    s: &[i32; LN],
    nout: usize,
    o: usize,
    cfg: &Cfg,
    e2: i32,
    acc: &mut [E::Acc],
    st: &mut Stats,
    np: &NttPlan,
) {
    S::vectorize(
        #[inline(always)]
        || pair_ntt_in::<S, E>(x, y, xa, xb, s, nout, o, cfg, e2, acc, st, np),
    )
}

#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
#[allow(clippy::too_many_arguments)]
fn pair_ntt_in<S: Simd, E: Expansion<S>>(
    x: &[E],
    y: &[E],
    xa: &Block,
    xb: &Block,
    s: &[i32; LN],
    nout: usize,
    o: usize,
    cfg: &Cfg,
    e2: i32,
    acc: &mut [E::Acc],
    st: &mut Stats,
    np: &NttPlan,
) {
    let (la, lb) = (x.len().min(nout), y.len().min(nout));
    let lc = (la + lb - 1).min(nout);
    let l = (la + lb - 1).next_power_of_two();
    debug_assert!(l <= 1 << ntt::LMAX_LOG2, "series: NTT pair of {} terms", la + lb - 1);
    let NttPlan { t, q0, .. } = *np;
    st.ntt += 1;
    st.digits = st.digits.max(t);
    let sh = ntt::Shape { la, lb, t, q0, l };
    let ctl = ntt::Ctl {
        bad_twiddle: cfg.code() == MUT_NTT_TWIDDLE,
        no_garner: cfg.code() == MUT_NTT_GARNER,
        ..ntt::Ctl::default()
    };
    let src = NttSource::<S, E> {
        x,
        y,
        xa,
        xb,
        s,
        np,
        _s: std::marker::PhantomData,
    };
    let sink = NttSink::<S, E> {
        acc: AccPtr(acc.as_mut_ptr()),
        len: acc.len(),
        o,
        xa,
        xb,
        s,
        np,
        nq: sh.nq(),
        cfg,
        e2,
        _s: std::marker::PhantomData,
    };
    ntt::conv::<S>(&sh, ctl, lc, rayon::current_num_threads(), &src, &sink);
}

/// `Lane::block_mul` of an expansion lane: every product x_i y_j with i + j < acc.len() into acc\[i + j\] by `mullow`
pub(crate) fn block_mul_expansion<S: Simd, E: Expansion<S>>(x: &[E], y: &[E], acc: &mut [E::Acc]) {
    if !x.is_empty() && !y.is_empty() {
        mullow(x, y, acc.len(), &Cfg::default(), acc);
    }
}

/// `Lane::block_mul_kept` of an expansion lane: `block_mul_expansion` with the factor `fixed`'s transform kept
pub(crate) fn block_mul_expansion_kept<S: Simd, E: Expansion<S>>(
    x: &[E],
    y: &[E],
    acc: &mut [E::Acc],
    kept: &mut Kept,
    fixed: Fixed,
) {
    if !x.is_empty() && !y.is_empty() {
        let k = Some(Keep::Slot(&mut kept.slots::<S>(1)[0]));
        let (kx, ky) = if fixed == Fixed::X { (k, None) } else { (None, k) };
        mullow_kept(x, y, acc.len(), &Cfg::default(), 0, acc, kx, ky);
    }
}

/// `Lane::block_mul` of a dual lane with value v and tangent d over an expansion E: the value's product into the
/// accumulators' first parts, the tangent's v_x d_y + d_x v_y into their second
pub(crate) fn block_mul_dual<S: Simd, E: Expansion<S>, L: Copy>(
    x: &[L],
    y: &[L],
    acc: &mut [(E::Acc, E::Acc)],
    vd: impl Fn(&L) -> (E, E),
) {
    if x.is_empty() || y.is_empty() {
        return;
    }
    let n = acc.len();
    let cfg = Cfg::default();
    let (xv, xd): (Vec<E>, Vec<E>) = x.iter().map(&vd).unzip();
    let (yv, yd): (Vec<E>, Vec<E>) = y.iter().map(&vd).unzip();
    let (mut av, mut ad): (Vec<E::Acc>, Vec<E::Acc>) = acc.iter().copied().unzip();
    mullow(&xv, &yv, n, &cfg, &mut av);
    mullow(&xv, &yd, n, &cfg, &mut ad);
    mullow(&xd, &yv, n, &cfg, &mut ad);
    for (a, (v, d)) in acc.iter_mut().zip(av.into_iter().zip(ad)) {
        *a = (v, d);
    }
}

/// `block_mul_dual` for N tangents: the value's product into the accumulators' first parts and, for each tangent k,
/// v_x d_y\[k\] + d_x\[k\] v_y into the k-th of the second. Each is the `mullow` calls of the one-tangent lane's, in
/// its order, so tangent k's sums are bit for bit that lane's.
pub(crate) fn block_mul_dual_n<S: Simd, E: Expansion<S>, L: Copy, const N: usize>(
    x: &[L],
    y: &[L],
    acc: &mut [(E::Acc, [E::Acc; N])],
    vd: impl Fn(&L) -> (E, [E; N]),
) {
    if x.is_empty() || y.is_empty() {
        return;
    }
    let n = acc.len();
    let cfg = Cfg::default();
    let (xv, xd): (Vec<E>, Vec<[E; N]>) = x.iter().map(&vd).unzip();
    let (yv, yd): (Vec<E>, Vec<[E; N]>) = y.iter().map(&vd).unzip();
    let mut av: Vec<E::Acc> = acc.iter().map(|a| a.0).collect();
    mullow(&xv, &yv, n, &cfg, &mut av);
    for (a, v) in acc.iter_mut().zip(av) {
        a.0 = v;
    }
    for k in 0..N {
        let (xk, yk): (Vec<E>, Vec<E>) = (xd.iter().map(|d| d[k]).collect(), yd.iter().map(|d| d[k]).collect());
        let mut ad: Vec<E::Acc> = acc.iter().map(|a| a.1[k]).collect();
        mullow(&xv, &yk, n, &cfg, &mut ad);
        mullow(&xk, &yv, n, &cfg, &mut ad);
        for (a, d) in acc.iter_mut().zip(ad) {
            a.1[k] = d;
        }
    }
}

/// `block_mul_dual` of a square whose factor `fixed` the next squares of its side share (`block_mul_dual_n_kept`)
pub(crate) fn block_mul_dual_kept<S: Simd, E: Expansion<S>, L: Copy>(
    x: &[L],
    y: &[L],
    acc: &mut [(E::Acc, E::Acc)],
    vd: impl Fn(&L) -> (E, E),
    kept: &mut Kept,
    fixed: Fixed,
) {
    let (mut av, ad): (Vec<E::Acc>, Vec<E::Acc>) = acc.iter().copied().unzip();
    let mut ad = [ad];
    let vd1 = |u: &L| {
        let (v, d) = vd(u);
        (v, [d])
    };
    dual_kept::<S, E, L, 1>(x, y, &mut av, &mut ad, vd1, kept, fixed, &Cfg::default());
    let [ad] = ad;
    for (a, (v, d)) in acc.iter_mut().zip(av.into_iter().zip(ad)) {
        *a = (v, d);
    }
}

/// `block_mul_dual_n` of a square whose factor `fixed` the next squares of its side share (`Relaxed`'s): that factor's
/// value and tangents keep their transforms in `kept`, and the other factor's value, in 1 + N of the products, keeps its
/// own in the thread's scratch from one product to the next. The products and their order are `block_mul_dual_n`'s, so
/// the bits are its.
pub(crate) fn block_mul_dual_n_kept<S: Simd, E: Expansion<S>, L: Copy, const N: usize>(
    x: &[L],
    y: &[L],
    acc: &mut [(E::Acc, [E::Acc; N])],
    vd: impl Fn(&L) -> (E, [E; N]),
    kept: &mut Kept,
    fixed: Fixed,
) {
    let mut av: Vec<E::Acc> = acc.iter().map(|a| a.0).collect();
    let mut ad: [Vec<E::Acc>; N] = std::array::from_fn(|k| acc.iter().map(|a| a.1[k]).collect());
    dual_kept::<S, E, L, N>(x, y, &mut av, &mut ad, vd, kept, fixed, &Cfg::default());
    for (i, a) in acc.iter_mut().enumerate() {
        a.0 = av[i];
        for (k, d) in ad.iter().enumerate() {
            a.1[k] = d[i];
        }
    }
}

/// `block_mul_dual_n_kept` with cfg on the value's sums av and tangent k's ad\[k\]: the pairs that took a transform
/// kept (`Stats::reused`)
#[allow(clippy::too_many_arguments)]
fn dual_kept<S: Simd, E: Expansion<S>, L: Copy, const N: usize>(
    x: &[L],
    y: &[L],
    av: &mut [E::Acc],
    ad: &mut [Vec<E::Acc>; N],
    vd: impl Fn(&L) -> (E, [E; N]),
    kept: &mut Kept,
    fixed: Fixed,
    cfg: &Cfg,
) -> usize {
    if x.is_empty() || y.is_empty() {
        return 0;
    }
    let n = av.len();
    let (xv, xd): (Vec<E>, Vec<[E; N]>) = x.iter().map(&vd).unzip();
    let (yv, yd): (Vec<E>, Vec<[E; N]>) = y.iter().map(&vd).unzip();
    // the fixed factor's value in slot 0 and its tangent k in slot 1 + k; the other's value kept by the thread
    let (k0, kd) = kept.slots::<S>(1 + N).split_first_mut().expect("1 + N kept transforms");
    let fx = fixed == Fixed::X;
    let mut reused = 0;
    let (kx, ky) = if fx {
        (Some(Keep::Slot(&mut *k0)), Some(Keep::Local))
    } else {
        (Some(Keep::Local), Some(Keep::Slot(&mut *k0)))
    };
    reused += mullow_kept(&xv, &yv, n, cfg, 0, av, kx, ky).reused;
    for (k, (kk, ad)) in kd.iter_mut().zip(ad.iter_mut()).enumerate() {
        let (xk, yk): (Vec<E>, Vec<E>) = (xd.iter().map(|d| d[k]).collect(), yd.iter().map(|d| d[k]).collect());
        // x's value and y's tangent k, then x's tangent k and y's value
        let (kx, ky) = if fx {
            (Some(Keep::Slot(&mut *k0)), None)
        } else {
            (Some(Keep::Local), Some(Keep::Slot(&mut *kk)))
        };
        reused += mullow_kept(&xv, &yk, n, cfg, 0, ad, kx, ky).reused;
        let (kx, ky) = if fx {
            (Some(Keep::Slot(&mut *kk)), Some(Keep::Local))
        } else {
            (None, Some(Keep::Slot(&mut *k0)))
        };
        reused += mullow_kept(&xk, &yv, n, cfg, 0, ad, kx, ky).reused;
    }
    reused
}

impl<S: Simd> Du<S> {
    pub(crate) fn split(&self) -> (DV<S>, DV<S>) {
        (self.v, self.d)
    }
}
impl<S: Simd> Qu<S> {
    pub(crate) fn split(&self) -> (QV<S>, QV<S>) {
        (self.v, self.d)
    }
}
impl<S: Simd> Ou<S> {
    pub(crate) fn split(&self) -> (OV<S>, OV<S>) {
        (self.v, self.d)
    }
}

/// `Relaxed::mutate`: the first square formed left out (the control of the relaxed products' checks)
pub const RELAXED_MUT_DROP: u8 = 1;

/// The product c = x y of two series of fields (B lane vectors of a lane type T) whose coefficients become known one
/// order at a time (module doc): call `step(x, y, e)` at the end of each step e = 0, 1, 2, ... of the recurrence, once
/// x and y are final to order e - 1, and read c's coefficient of order k, or the sum of its terms i = lo..=hi, with
/// `sum` once steps 0..k - 1 are done. The terms with i >= d and k - i >= d come from the squares formed at those steps
/// and are the same for every range that contains them; the others are summed from x and y as they are when `sum` is
/// called, each lane vector's in the order i = lo..=hi after the squares' sum.
///
/// The squares' products are `Lane::block_mul`'s. On lanes without a fast one (`Lane::BLOCK_MIN` 0) there are no
/// squares, and `sum` is bitwise `field::cs_range`.
pub struct Relaxed<T: Lane, const B: usize> {
    /// acc\[b\]\[k - base\]: lane vector b's sum of the squares' terms of order k, for the orders from base up to those
    /// the squares have reached (the later ones are `T::acc0()`); grown as the squares reach further
    acc: Vec<Vec<T::Acc>>,
    /// kept\[b\]\[p\]: lane vector b's transforms of the factors that the squares of side s0 2^p share, of y's block
    /// (the squares) and of x's (their transposes)
    kept: Vec<Vec<[Kept; 2]>>,
    /// the largest side whose shared factor's transforms are kept between its squares (`Lane::block_mul_kept`), 0
    /// none. Each kept transform takes about 4 KiB per term of its side on octo-double lanes, and a dual lane keeps one
    /// for the value and one per tangent.
    pub keep_max: usize,
    /// the order of acc\[b\]\[0\]: the orders below it are dropped (`release_below`)
    base: usize,
    /// the orders below it are released: `sum` refuses those it would read from the squares' sums
    floor: usize,
    /// the smallest square's side, a power of two; 0, none
    s0: usize,
    /// the next step to form
    next: usize,
    /// coefficients of the product
    len: usize,
    /// the control `RELAXED_MUT_DROP`, 0 off
    pub mutate: u8,
    /// squares formed, and their terms
    pub squares: usize,
    pub terms: u64,
}

impl<T: Lane, const B: usize> Relaxed<T, B> {
    /// a product of len coefficients (orders 0..len - 1) with squares of side T::BLOCK_MIN and up
    pub fn new(len: usize) -> Self {
        Self::with_min(len, T::BLOCK_MIN)
    }
    /// a product of len coefficients with squares of side s0 (rounded up to a power of two) and up; s0 = 0, none
    pub fn with_min(len: usize, s0: usize) -> Self {
        let s0 = if s0 == 0 { 0 } else { s0.next_power_of_two() };
        let acc = if s0 == 0 {
            Vec::new()
        } else {
            (0..B).map(|_| Vec::new()).collect()
        };
        let kept = (0..acc.len()).map(|_| Vec::new()).collect();
        Relaxed {
            acc,
            kept,
            keep_max: KEEP_MAX,
            base: 0,
            floor: 0,
            s0,
            next: 0,
            len,
            mutate: 0,
            squares: 0,
            terms: 0,
        }
    }
    /// the bound d: the terms with both indices d or more come from squares (usize::MAX without squares)
    pub fn direct_below(&self) -> usize {
        if self.s0 == 0 {
            usize::MAX
        } else {
            self.s0 + 1
        }
    }
    /// whether step e forms squares (`step`'s condition): e - 1 a multiple of s0 and at least 2 s0
    pub fn squares_at(&self, e: usize) -> bool {
        self.s0 > 0 && e > 2 * self.s0 && (e - 1).is_multiple_of(self.s0)
    }
    /// The squares formed at the end of step e (e = the next step; x and y final to order e - 1): those of side
    /// 2^p >= s0 with (m + 1) 2^p = e - 1, the square at (m 2^p + 1, 2^p + 1) and, for m >= 2, its transpose. The B
    /// lane vectors are formed on rayon's threads when the squares are large enough; their bits do not depend on it.
    pub fn step(&mut self, x: &[Fl<T, B>], y: &[Fl<T, B>], e: usize) {
        assert_eq!(e, self.next, "Relaxed::step: step {e} after {}", self.next);
        self.next += 1;
        if self.s0 == 0 || e < 2 || B == 0 {
            return;
        }
        let len = self.len;
        let e1 = e - 1;
        // (i0, j0, side) of every square of this step whose first term is below len
        let mut sq: Vec<(usize, usize, usize)> = Vec::new();
        let mut s = self.s0;
        while 2 * s <= e1 {
            if e1.is_multiple_of(s) {
                let m = e1 / s - 1;
                if e + 1 < len {
                    sq.push((m * s + 1, s + 1, s));
                    if m >= 2 {
                        sq.push((s + 1, m * s + 1, s));
                    }
                }
            }
            s *= 2;
        }
        if sq.is_empty() {
            return;
        }
        assert!(
            x.len() >= e && y.len() >= e,
            "Relaxed::step: factors of {} and {} coefficients at step {e}",
            x.len(),
            y.len()
        );
        if self.mutate == RELAXED_MUT_DROP && self.squares == 0 {
            sq.remove(0);
        }
        self.squares += sq.len();
        self.terms += sq.iter().map(|&(_, _, s)| (s * s) as u64).sum::<u64>();
        let work: usize = sq.iter().map(|&(_, _, s)| s).sum();
        // the squares' orders from the first to the last they reach, held from base
        let base = self.base;
        let (first, last) = sq.iter().fold((usize::MAX, 0), |(f, l), &(i0, j0, s)| {
            (f.min(i0 + j0), l.max(i0 + j0 + (2 * s - 1).min(len - i0 - j0)))
        });
        assert!(
            first >= self.floor,
            "Relaxed::step: a square at order {first} below the released {}",
            self.floor
        );
        // grown by 1/64 of the product at a time, so that a window kept by `release_below` is not more than that
        // above the orders it holds
        let grow = (len / 64).max(32);
        let want = (last.saturating_sub(base).div_ceil(grow) * grow).min(len - base);
        for a in self.acc.iter_mut() {
            if a.len() < want {
                a.reserve_exact(want - a.len());
                a.resize(want, T::acc0());
            }
        }
        let (s0, keep_max) = (self.s0, self.keep_max);
        let form = |b: usize, acc: &mut Vec<T::Acc>, kept: &mut Vec<[Kept; 2]>| {
            for &(i0, j0, s) in &sq {
                let o = i0 + j0;
                let n = (2 * s - 1).min(len - o);
                let xs: Vec<T> = x[i0..i0 + s].iter().map(|f| f.0[b]).collect();
                let ys: Vec<T> = y[j0..j0 + s].iter().map(|f| f.0[b]).collect();
                let acc = &mut acc[o - base..o - base + n];
                if s > keep_max {
                    T::block_mul(&xs, &ys, acc);
                    continue;
                }
                // the squares at (m s + 1, s + 1) share y's block from s + 1, their transposes x's
                let lv = (s / s0).trailing_zeros() as usize;
                if kept.len() <= lv {
                    kept.resize_with(lv + 1, Default::default);
                }
                let (f, k) = if j0 == s + 1 { (Fixed::Y, 0) } else { (Fixed::X, 1) };
                T::block_mul_kept(&xs, &ys, acc, &mut kept[lv][k], f);
            }
        };
        if B > 1 && work >= 64 {
            use rayon::prelude::*;
            self.acc
                .par_iter_mut()
                .zip(self.kept.par_iter_mut())
                .enumerate()
                .for_each(|(b, (a, k))| form(b, a, k));
        } else {
            for (b, (a, k)) in self.acc.iter_mut().zip(self.kept.iter_mut()).enumerate() {
                form(b, a, k);
            }
        }
    }
    /// The orders below k are read no more, and the squares' sums of those orders are dropped (in moves of 1/16 of the
    /// product), so that a recurrence that reads each order once or a few times holds about 0.6 of the product's
    /// orders, not all of them. `sum` refuses an order below k that it would read from the squares' sums; an order it
    /// forms from x and y alone (k < 2 d, or no squares) does not use them and stays valid. A square formed at step e
    /// starts at order e + 1, so k <= e + 1 is safe before it; `step` refuses one that starts below k. The sums read
    /// are bitwise those of an unreleased product.
    pub fn release_below(&mut self, k: usize) {
        let k = k.min(self.len);
        if k <= self.floor {
            return;
        }
        self.floor = k;
        if k - self.base < (self.len / 16).max(128) {
            return;
        }
        let grow = (self.len / 64).max(32);
        for a in self.acc.iter_mut() {
            let cut = (k - self.base).min(a.len());
            a.drain(..cut);
            a.shrink_to(a.len() + grow);
        }
        self.base = k;
    }
    /// the number of orders of the squares' sums held (per lane vector), for the memory of a product
    pub fn held(&self) -> usize {
        self.acc.first().map_or(0, |a| a.capacity())
    }
    /// sum_(i=lo..=hi) x_i y_(k-i): the squares' terms of order k (all of those with i, k - i >= d lie in lo..=hi)
    /// and the others from x and y as they are now
    pub fn sum(&self, x: &[Fl<T, B>], y: &[Fl<T, B>], k: usize, lo: usize, hi: usize) -> Fl<T, B> {
        let mut out = Fl::<T, B>::zero();
        self.sum_into(&mut out, x, y, k, lo, hi);
        out
    }
    /// Lane vector b of `sum`, bitwise, so that a caller can form the B lane vectors on separate threads. Not on the
    /// f64 lanes without squares (`F8`, `Fu`, ...): `cs_range_into` sums those as one chunked product, which a lane
    /// vector alone does not reproduce
    pub fn sum_lane(&self, b: usize, x: &[Fl<T, B>], y: &[Fl<T, B>], k: usize, lo: usize, hi: usize) -> T {
        let d = self.direct_below();
        let mut out = T::zero();
        if self.s0 == 0 || k < 2 * d {
            crate::field::cs_lane_into(&mut out, b, x, y, k, lo, hi);
            return out;
        }
        assert!(
            self.next >= k,
            "Relaxed::sum_lane: order {k} before step {} is formed",
            k - 1
        );
        assert!(
            lo <= d && hi + d >= k,
            "Relaxed::sum_lane: range {lo}..={hi} at order {k} cuts the squares' terms"
        );
        assert!(
            k >= self.floor,
            "Relaxed::sum_lane: order {k} below the released {}",
            self.floor
        );
        let (a1, b0) = (hi.min(d - 1), lo.max(k + 1 - d));
        let mut a = self.acc[b].get(k - self.base).copied().unwrap_or_else(T::acc0);
        for i in lo..=a1 {
            T::acc_mut(&mut a, &x[i].0[b], &y[k - i].0[b]);
        }
        for i in b0..=hi {
            T::acc_mut(&mut a, &x[i].0[b], &y[k - i].0[b]);
        }
        T::fin(a)
    }
    /// `sum` into out
    pub fn sum_into(&self, out: &mut Fl<T, B>, x: &[Fl<T, B>], y: &[Fl<T, B>], k: usize, lo: usize, hi: usize) {
        let d = self.direct_below();
        if self.s0 == 0 || k < 2 * d {
            crate::field::cs_range_into(out, x, y, k, lo, hi);
            return;
        }
        assert!(
            self.next >= k,
            "Relaxed::sum: order {k} before step {} is formed",
            k - 1
        );
        assert!(
            lo <= d && hi + d >= k,
            "Relaxed::sum: range {lo}..={hi} at order {k} cuts the squares' terms"
        );
        assert!(
            k >= self.floor,
            "Relaxed::sum: order {k} below the released {}",
            self.floor
        );
        // the terms i < d, then i > k - d
        let (a1, b0) = (hi.min(d - 1), lo.max(k + 1 - d));
        for (b, o) in out.0.iter_mut().enumerate() {
            let mut a = self.acc[b].get(k - self.base).copied().unwrap_or_else(T::acc0);
            for i in lo..=a1 {
                T::acc_mut(&mut a, &x[i].0[b], &y[k - i].0[b]);
            }
            for i in b0..=hi {
                T::acc_mut(&mut a, &x[i].0[b], &y[k - i].0[b]);
            }
            *o = T::fin(a);
        }
    }
}

#[cfg(test)]
mod tile_tests {
    use super::*;

    /// `ceil_log2` is the least j with 2^j >= v, for v = 1..=2^16 and next to each power of two to the width of usize;
    /// Control: the bit length, one too many at the powers of two, misses
    #[test]
    fn ceil_log2_is_the_least_power() {
        let least = |v: usize| (0..64).find(|&j| (1u128 << j) >= v as u128).unwrap();
        let vs: Vec<usize> = (1..=1 << 16)
            .chain((17..usize::BITS - 1).flat_map(|j| [(1 << j) - 1, 1 << j, (1 << j) + 1]))
            .collect();
        assert!(vs.iter().all(|&v| ceil_log2(v) == least(v)));
        assert!(vs.iter().any(|&v| (usize::BITS - v.leading_zeros()) as i32 != least(v)));
    }
    use crate::native::OV;
    use crate::simd::Native;

    /// squares of side `side` (one block pair) sharing one factor, by `mullow` and by `mullow_kept` with the shared
    /// factor's transform kept: whether every product's bits agree, and how many took the kept transform
    fn kept_case<E: Expansion<Native>>(side: usize, fixed: Fixed, mutate: u8) -> (bool, usize) {
        let mut s = 0x2545_f491_u64 + side as u64;
        let mut next = move || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            (s >> 11) as f64 / (1u64 << 53) as f64 - 0.5
        };
        let mut block = || -> Vec<E> {
            (0..side)
                .map(|_| {
                    let p: Vec<V8<Native>> = (0..E::NP)
                        .map(|q| V8::from_array(std::array::from_fn(|_| next() * pow2(-53 * q as i32) * 4.0)))
                        .collect();
                    E::from_parts(&p)
                })
                .collect()
        };
        let shared = block();
        let others: Vec<Vec<E>> = (0..4).map(|_| block()).collect();
        let n = 2 * side - 1;
        let cfg = Cfg {
            mutate,
            ..Cfg::default()
        };
        let bits = |acc: &[E::Acc]| -> Vec<u64> {
            acc.iter()
                .flat_map(|a| {
                    let v = E::acc_fin(a);
                    (0..E::NP).flat_map(move |q| v.part(q).to_array().map(f64::to_bits))
                })
                .collect()
        };
        let (mut kept, mut ok, mut hits) = (Kept::default(), true, 0);
        for (i, o) in others.iter().enumerate() {
            // under MUT_KEPT_STALE the shared factor is another block from the second product on, of the same plan
            let sh = if mutate == MUT_KEPT_STALE && i > 0 {
                &others[(i + 1) % 4]
            } else {
                &shared
            };
            let (x, y) = if fixed == Fixed::X { (sh, o) } else { (o, sh) };
            let mut fresh = vec![E::acc_zero(); n];
            mullow(x, y, n, &Cfg::default(), &mut fresh);
            let mut with = vec![E::acc_zero(); n];
            let k = Some(Keep::Slot(&mut kept.slots::<Native>(1)[0]));
            let (kx, ky) = if fixed == Fixed::X { (k, None) } else { (None, k) };
            let st = mullow_kept(x, y, n, &cfg, 0, &mut with, kx, ky);
            ok &= bits(&fresh) == bits(&with);
            hits += st.reused;
        }
        (ok, hits)
    }

    /// A kept transform: three more products after the first that share a factor take its kept transform and give the
    /// bits of products formed afresh, x or y shared, on double-, quad- and octo-double lanes at sides 64 and 1024.
    /// Control: with the factor's parts unchecked (MUT_KEPT_STALE), another factor of the same plan must change them
    #[test]
    fn kept_transforms_keep_the_bits() {
        for side in [64, 1024] {
            for fixed in [Fixed::X, Fixed::Y] {
                let r = [
                    kept_case::<crate::native::DV>(side, fixed, 0),
                    kept_case::<crate::native::QV>(side, fixed, 0),
                    kept_case::<OV>(side, fixed, 0),
                ];
                assert!(
                    r.iter().all(|&(ok, hits)| ok && hits == 3),
                    "side {side} {fixed:?}: {r:?}"
                );
                let c = [
                    kept_case::<crate::native::DV>(side, fixed, MUT_KEPT_STALE),
                    kept_case::<OV>(side, fixed, MUT_KEPT_STALE),
                ];
                assert!(
                    c.iter().all(|&(ok, _)| !ok),
                    "side {side} {fixed:?}: the stale control kept the bits"
                );
            }
        }
    }

    /// Four squares of side `side` of a dual lane with N tangents over E sharing the factor `fixed`, by
    /// `block_mul_dual_n` and by `dual_kept` with cfg's control `mutate`: whether every product's bits agree, and how
    /// many pairs took a kept transform. The shared factor is the same in all four and the other differs, or with
    /// `vary_shared` the other way round.
    fn dual_kept_case<E: Expansion<Native>, const N: usize>(
        side: usize,
        fixed: Fixed,
        mutate: u8,
        vary_shared: bool,
    ) -> (bool, usize) {
        let mut s = 0x9e37_79b9_u64 + side as u64 + N as u64;
        let mut next = move || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            (s >> 11) as f64 / (1u64 << 53) as f64 - 0.5
        };
        let mut one = || -> E {
            let p: Vec<V8<Native>> = (0..E::NP)
                .map(|q| V8::from_array(std::array::from_fn(|_| next() * pow2(-53 * q as i32) * 4.0)))
                .collect();
            E::from_parts(&p)
        };
        let mut block = || -> Vec<(E, [E; N])> { (0..side).map(|_| (one(), std::array::from_fn(|_| one()))).collect() };
        let blocks: Vec<Vec<(E, [E; N])>> = (0..5).map(|_| block()).collect();
        let n = 2 * side - 1;
        let cfg = Cfg {
            mutate,
            ..Cfg::default()
        };
        let fin = |acc: &[(E::Acc, [E::Acc; N])]| -> Vec<u64> {
            acc.iter()
                .flat_map(|(v, d)| std::iter::once(v).chain(d.iter()))
                .flat_map(|a| {
                    let v = E::acc_fin(a);
                    (0..E::NP).flat_map(move |q| v.part(q).to_array().map(f64::to_bits))
                })
                .collect()
        };
        let zero = || vec![(E::acc_zero(), [E::acc_zero(); N]); n];
        let (mut kept, mut ok, mut hits) = (Kept::default(), true, 0);
        for i in 0..4 {
            let (sh, o) = if vary_shared {
                (&blocks[1 + i], &blocks[0])
            } else {
                (&blocks[0], &blocks[1 + i])
            };
            let (x, y) = if fixed == Fixed::X { (sh, o) } else { (o, sh) };
            let mut fresh = zero();
            block_mul_dual_n::<Native, E, (E, [E; N]), N>(x, y, &mut fresh, |u| *u);
            let mut with = zero();
            let mut av: Vec<E::Acc> = with.iter().map(|a| a.0).collect();
            let mut ad: [Vec<E::Acc>; N] = std::array::from_fn(|k| with.iter().map(|a| a.1[k]).collect());
            hits += dual_kept::<Native, E, (E, [E; N]), N>(x, y, &mut av, &mut ad, |u| *u, &mut kept, fixed, &cfg);
            for (i, a) in with.iter_mut().enumerate() {
                *a = (av[i], std::array::from_fn(|k| ad[k][i]));
            }
            ok &= fin(&fresh) == fin(&with);
        }
        (ok, hits)
    }

    /// Kept dual transforms: four squares of a dual lane that share a factor give the bits of squares formed afresh,
    /// with 2N kept transforms taken in the first and 1 + 2N in each of the others (the other factor's value from one
    /// product to the next, the shared factor's from the square before), x or y shared, on double- and octo-double lanes
    /// of one tangent and quad- and octo-double lanes of two, at sides 64 and 1024. Controls: with the parts unchecked
    /// (MUT_KEPT_STALE), another shared factor of the same plan must change the bits (the kept slots' check), and so
    /// must another other factor (the thread's own keeper's)
    #[test]
    fn dual_kept_transforms_keep_the_bits() {
        let want = |n: usize| 3 + 8 * n;
        for side in [64, 1024] {
            for fixed in [Fixed::X, Fixed::Y] {
                let r = [
                    (dual_kept_case::<crate::native::DV, 1>(side, fixed, 0, false), want(1)),
                    (dual_kept_case::<OV, 1>(side, fixed, 0, false), want(1)),
                    (dual_kept_case::<crate::native::QV, 2>(side, fixed, 0, false), want(2)),
                    (dual_kept_case::<OV, 2>(side, fixed, 0, false), want(2)),
                ];
                assert!(
                    r.iter().all(|&((ok, h), w)| ok && h == w),
                    "side {side} {fixed:?}: {r:?}"
                );
                for vary in [true, false] {
                    let c = [
                        dual_kept_case::<crate::native::DV, 1>(side, fixed, MUT_KEPT_STALE, vary),
                        dual_kept_case::<OV, 2>(side, fixed, MUT_KEPT_STALE, vary),
                    ];
                    assert!(
                        c.iter().all(|&(ok, _)| !ok),
                        "side {side} {fixed:?} vary_shared {vary}: control kept the bits"
                    );
                }
            }
        }
    }

    /// `parts_of` as it was: the whole integer in 128-bit limbs, two's complement negated, each chunk read at its place
    fn parts_ref(d: &[L8], ln: usize, e: i32, out: &mut [f64]) {
        let nl = d.len().div_ceil(4) + 1;
        let mut w = vec![0u64; nl];
        let mut carry: i128 = 0;
        for (li, wl) in w.iter_mut().enumerate() {
            let mut v = carry;
            for j in 0..4 {
                if let Some(dq) = d.get(4 * li + j) {
                    v += (dq[ln] as i64 as i128) << (16 * j);
                }
            }
            *wl = v as u64;
            carry = v >> 64;
        }
        limbs_ref(&mut w, carry < 0, e, out);
    }

    /// `parts_from_limbs` as it was
    fn limbs_ref(w: &mut [u64], neg: bool, e: i32, out: &mut [f64]) {
        let nl = w.len();
        if neg {
            let mut c = true;
            for wl in w.iter_mut() {
                let (r, cc) = (!*wl).overflowing_add(c as u64);
                *wl = r;
                c = cc;
            }
        }
        let Some(top) = (0..nl).rev().find(|&i| w[i] != 0) else {
            out.fill(0.0);
            return;
        };
        let hb = 64 * top as i64 + 63 - w[top].leading_zeros() as i64;
        let m = (1u64 << 53) - 1;
        for (j, o) in out.iter_mut().enumerate() {
            let b = hb - 52 - 53 * j as i64;
            let c = if b + 53 <= 0 {
                0
            } else {
                let (bb, sh) = if b < 0 { (0, -b) } else { (b, 0) };
                let (li, bo) = ((bb / 64) as usize, (bb % 64) as u32);
                let hi = if bo > 0 && li + 1 < nl {
                    w[li + 1] << (64 - bo)
                } else {
                    0
                };
                ((((w[li] >> bo) | hi) & m) << sh) & m
            };
            let sg = if neg { -1.0 } else { 1.0 };
            *o = if c == 0 {
                0.0
            } else {
                scalbn(sg * c as f64, (b + e as i64).clamp(-4000, 4000) as i32)
            };
        }
    }

    /// `parts_of` gives the reference's parts bit for bit: 2, 4 and 8 parts of 1 to 2 T_MAX + 2 balanced digits, dense
    /// (with zeros and the extremes +-2^15 and -1 among them) and sparse, at exponents from below the subnormals to
    /// near f64::MAX. Control: the digits below the top 28 zeroed, which drops the borrow they lend, must differ
    #[test]
    fn parts_of_cuts_as_the_whole_integer() {
        let mut s = 0x9e37_79b9_u64;
        let mut next = move || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        };
        let mut digit = |sparse: bool| -> f64 {
            let r = next();
            if sparse && r % 8 != 0 {
                return 0.0;
            }
            match (r >> 8) % 16 {
                0 => 0.0,
                1 => 32768.0,
                2 => -32768.0,
                3 => -1.0,
                4 => 1.0,
                _ => ((r >> 16) % 65537) as f64 - 32768.0,
            }
        };
        let (mut cases, mut dropped) = (0usize, 0usize);
        for nd in 1..=2 * T_MAX + 2 {
            for rep in 0..60 {
                let sparse = rep % 3 == 0;
                let mut d: Vec<L8> = (0..nd).map(|_| std::array::from_fn(|_| digit(sparse))).collect();
                if rep % 5 == 1 {
                    // the top zero, as the carry often leaves it
                    d[nd - 1] = [0.0; LN];
                }
                for e in [-1200, -1100, -1074, -600, 0, 333, 960, 1023 - 16 * nd as i32] {
                    for np in [2, 4, 8] {
                        for ln in 0..LN {
                            let (mut a, mut b) = ([0.0; 8], [0.0; 8]);
                            parts_ref(&d, ln, e, &mut a[..np]);
                            parts_of(&d, ln, e, &mut b[..np]);
                            assert!(
                                a.iter().zip(&b).all(|(x, y)| x.to_bits() == y.to_bits()),
                                "nd {nd} e {e} np {np}: {a:?} against {b:?}"
                            );
                            cases += 1;
                            if np == 8 && nd > 28 {
                                let top = (0..nd).rev().find(|&q| d[q][ln] != 0.0).unwrap_or(0);
                                let mut c = d.clone();
                                for q in c.iter_mut().take(top.saturating_sub(27)) {
                                    q[ln] = 0.0;
                                }
                                parts_of(&c, ln, e, &mut b);
                                dropped += a.iter().zip(&b).any(|(x, y)| x.to_bits() != y.to_bits()) as usize;
                            }
                        }
                    }
                }
            }
        }
        println!("parts_of: {cases} cases agree; the control differs in {dropped}");
        assert!(
            cases > 1_000_000 && dropped > 1000,
            "cases {cases}, control mismatches {dropped}"
        );
        // `parts_from_limbs` (the NTT's route) on two's complement limbs: random, sparse, all ones and single bits
        let mut limbs = 0usize;
        for nl in 1..=NTT_NL {
            for rep in 0..200 {
                let w: Vec<u64> = (0..nl)
                    .map(|i| match rep % 4 {
                        0 => next(),
                        1 => next() & next() & next(),
                        2 => u64::MAX,
                        _ => (i == rep % nl) as u64 * (1 << (next() % 64)),
                    })
                    .collect();
                for neg in [false, true] {
                    for e in [-1150, -300, 0, 900] {
                        for np in [2, 4, 8] {
                            let (mut a, mut b) = ([0.0; 8], [0.0; 8]);
                            limbs_ref(&mut w.clone(), neg, e, &mut a[..np]);
                            parts_from_limbs(&mut w.clone(), nl, neg, e, &mut b[..np]);
                            assert!(
                                a.iter().zip(&b).all(|(x, y)| x.to_bits() == y.to_bits()),
                                "limbs {w:?} neg {neg} e {e}: {a:?} against {b:?}"
                            );
                            limbs += 1;
                        }
                    }
                }
            }
        }
        println!("parts_from_limbs: {limbs} cases agree");
    }

    /// Whether the tile pairs cover each term (i, j), i < la, j < lb, o + i + j < n of the pair once: by row i, the
    /// tiles' column ranges are disjoint and reach every column the row has an output for
    fn covers(la: usize, lb: usize, o: usize, n: usize, tl: &[(usize, usize, usize, usize)]) -> bool {
        (0..la).all(|i| {
            let mut cols: Vec<(usize, usize)> = tl
                .iter()
                .filter(|t| t.0 <= i && i < t.0 + t.2)
                .map(|t| (t.1, t.1 + t.3))
                .collect();
            cols.sort_unstable();
            let need = lb.min((n - o).saturating_sub(i));
            let mut next = 0;
            for (c0, c1) in cols {
                // an overlap, or a gap below the columns the row needs
                if c0 < next || (c0 > next && next < need) {
                    return false;
                }
                next = c1;
            }
            next >= need
        })
    }

    /// Whether the groups hold every row of a slab of l rows once, each with its conjugate partner (the row of -f
    /// where the row is f's)
    fn pairs_held(l: usize, groups: &[(usize, usize)]) -> bool {
        let (bl, tb) = (BLK.min(l), tables(l.trailing_zeros() as usize, false));
        let mut seen = vec![0u8; l];
        groups.iter().all(|&(b0, b1)| {
            let rows: Vec<usize> = [b0, b1][..1 + (b1 != b0) as usize]
                .iter()
                .flat_map(|&b| b * bl..(b + 1) * bl)
                .collect();
            rows.iter().all(|&j| {
                seen[j] += 1;
                rows.contains(&tb.rev[(l - tb.rev[j]) & (l - 1)])
            })
        }) && seen.iter().all(|&c| c == 1)
    }

    #[test]
    fn mirror_blocks_hold_conjugate_rows() {
        for m in 0..=LMAX_LOG2 {
            let l = 1 << m;
            let g: Vec<_> = mirror_blocks(l / BLK.min(l)).collect();
            assert!(pairs_held(l, &g), "L = {l}");
            // the control: each block of an octave paired with the next one's mirror
            if l >= 4 * BLK {
                let shifted: Vec<_> = g
                    .iter()
                    .map(|&(b0, b1)| (b0, if b0 >= 2 { b1 ^ 1 } else { b1 }))
                    .collect();
                assert!(!pairs_held(l, &shifted), "L = {l}: control");
            }
        }
    }

    #[test]
    fn tiles_cover_each_term_once() {
        let lens = [4097, 6000, 8192, 8193, 9000, 12289];
        let (mut checked, mut dropped) = (0, 0);
        for &la in &lens {
            for &lb in &lens {
                if !tiled(la, lb) {
                    continue;
                }
                for o in [0, 1, 4097] {
                    for n in [o + 1, o + 4097, o + 8192, o + 11535, o + la + lb - 1, o + 40000] {
                        let tl: Vec<_> = tiles(la, lb, o, n, TILE).collect();
                        assert!(covers(la, lb, o, n, &tl), "{la} x {lb} at {o} to {n}");
                        // a tile pair is within the FFT tables, its first output and its extent below n
                        for &(i0, j0, ta, tb) in &tl {
                            assert!(!tiled(ta, tb) && ta <= TILE && tb <= TILE && o + i0 + j0 < n);
                        }
                        // the control: without its first tile the cover fails
                        assert!(!covers(la, lb, o, n, &tl[1..]), "{la} x {lb} at {o} to {n}: control");
                        dropped += 1;
                        checked += 1;
                    }
                }
            }
        }
        assert!(checked > 100 && dropped == checked);
    }

    /// The model prices a pair past the f64 tables as its tile pairs' convolutions, not term by term: for the pair of
    /// the D 50000 square (8192 x 8192) the sum of `pair_cost` over `tiles`, a small part of the term-by-term cost;
    /// and a pair too wide in digits at `PROD_S` per product (the control)
    #[test]
    fn cost_prices_tiles_as_convolutions() {
        let cfg = Cfg {
            mutate: MUT_NO_NTT,
            ..Cfg::default()
        }
        .prec_of::<Native, OV>();
        let blk = |len: usize, spread: i32| Block {
            start: 0,
            end: len,
            frame: [0; LN],
            spread,
        };
        let (ba, bb) = ([blk(8192, 32)], [blk(8192, 32)]);
        let n = 16383;
        let c = cost::<Native, OV>(&ba, &bb, n, &cfg);
        let sum: f64 = tiles(8192, 8192, 0, n, TILE)
            .map(|(i0, j0, ta, tb)| pair_cost::<Native, OV>(&cfg, 32, 32, ta, tb, n - i0 - j0))
            .sum();
        assert_eq!(c, sum);
        let direct = <OV as Expansion<Native>>::PROD_S * (8192.0 * 8192.0);
        assert!(c < direct / 20.0, "{c} s against {direct} s term by term");
        // too wide for T_MAX digits: no plan, so the term-by-term price
        let wide = [blk(8192, 2000)];
        let cw = cost::<Native, OV>(&wide, &wide, n, &cfg);
        assert!(plan(&cfg, 2000, 2000, 8192, 8192).is_none());
        assert_eq!(cw, direct);
    }

    /// A precision past every width's capacity gives no plan, and the digit count does not overflow on the way (a
    /// checked build panics there); the control: the default precision gives one
    #[test]
    fn ntt_plan_rejects_a_huge_precision() {
        let cfg = Cfg::default().prec_of::<Native, OV>();
        assert!(ntt_plan(&cfg, 0, 0, 4097, 4097).is_some());
        let huge = Cfg {
            prec: i32::MAX - 23,
            ..cfg
        };
        assert!(ntt_plan(&huge, 0, 0, 4097, 4097).is_none());
    }

    /// The same pair by the NTT is one transform of 2^14 rows priced by `ntt_cost`, below the f64 tiles' price; one
    /// of 2^18 terms is one transform, and under MUT_NTT_TILE tiles of 2^16 terms (the pair's last tile pairs reach
    /// below n only in part); and a pair too wide for both the term-by-term price (the control)
    #[test]
    fn cost_prices_ntt_pairs() {
        let cfg = Cfg::default().prec_of::<Native, OV>();
        let blk = |len: usize, spread: i32| Block {
            start: 0,
            end: len,
            frame: [0; LN],
            spread,
        };
        let n = 16383;
        let c = cost::<Native, OV>(&[blk(8192, 32)], &[blk(8192, 32)], n, &cfg);
        let np = ntt_plan(&cfg, 32, 32, 8192, 8192).expect("an NTT plan");
        assert_eq!(c, ntt_cost::<Native, OV>(&np, 8192, 8192, n));
        let flt = Cfg {
            mutate: MUT_NO_NTT,
            ..cfg
        };
        assert!(c < cost::<Native, OV>(&[blk(8192, 32)], &[blk(8192, 32)], n, &flt));
        let (la, n2) = (1usize << 17, 1usize << 18);
        let big = cost::<Native, OV>(&[blk(la, 32)], &[blk(la, 32)], n2, &cfg);
        let np = ntt_plan(&cfg, 32, 32, la, la).expect("an NTT plan");
        assert_eq!(big, ntt_cost::<Native, OV>(&np, la, la, n2));
        let small = Cfg {
            mutate: MUT_NTT_TILE,
            ..cfg
        };
        let big = cost::<Native, OV>(&[blk(la, 32)], &[blk(la, 32)], n2, &small);
        let np = ntt_plan(&small, 32, 32, la, la).expect("an NTT plan");
        let sum: f64 = tiles(la, la, 0, n2, ntt_tile(&small))
            .map(|(i0, j0, ta, tb)| ntt_cost::<Native, OV>(&np, ta, tb, n2 - i0 - j0))
            .sum();
        assert_eq!(big, sum);
        assert!(tiled_ntt(&small, la, la) && !tiled_ntt(&cfg, la, la));
        for c in [cfg, small] {
            let t = ntt_tile(&c);
            assert!(!tiled_ntt(&c, t + 1, t) && tiled_ntt(&c, t + 1, t + 1));
        }
    }

    /// Prints the terms of the NTT cost model against the measured seconds of one flat pair per case (best of several
    /// runs, one thread): `cargo test --release --lib calibrate_ntt -- --ignored --nocapture`, then NTT_BFLY_S and
    /// NTT_PROD_S are the least-squares fit of (seconds - fixed) on (bfly, prod)
    #[test]
    #[ignore]
    fn calibrate_ntt() {
        fn rows<E: Expansion<Native>>(name: &str) {
            let mut s = 0x5eed_u64;
            let mut next = move || {
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                (s >> 11) as f64 / (1u64 << 53) as f64
            };
            // 4097 terms is the smallest flat pair past 2^13; the others are the powers of two up to one NTT tile
            for la in [4097usize, 8192, 16384, 32768, 65536] {
                let lg = (2 * la - 1).next_power_of_two().trailing_zeros();
                let n = 2 * la - 1;
                let mut mk = || -> Vec<E> {
                    (0..la)
                        .map(|_| {
                            let p: Vec<V8<Native>> = (0..E::NP)
                                .map(|q| {
                                    V8::from_array(std::array::from_fn(|_| {
                                        let sg = if next() < 0.5 { 1.0 } else { -1.0 };
                                        sg * (1.0 + next()) * (next() - 4.0 - 53.0 * q as f64).exp2()
                                    }))
                                })
                                .collect();
                            E::from_parts(&p)
                        })
                        .collect()
                };
                let (a, b) = (mk(), mk());
                let cfg = Cfg::default();
                let mut best = f64::INFINITY;
                let mut st = Stats::default();
                for _ in 0..(if lg < 16 { 9 } else { 5 }) {
                    let mut acc = vec![E::acc_zero(); n];
                    let t0 = std::time::Instant::now();
                    st = mullow(&a, &b, n, &cfg, &mut acc);
                    best = best.min(t0.elapsed().as_secs_f64());
                }
                assert!(st.ntt > 0 && st.pairs == 1);
                let cp = cfg.prec_of::<Native, E>();
                // the spread the plan took: the smallest whose digits match
                let h = (0..64)
                    .find(|&h| ntt_plan(&cp, h, h, la, la).is_some_and(|p| p.t == st.digits))
                    .unwrap();
                let np = ntt_plan(&cp, h, h, la, la).unwrap();
                let (t, nq) = (np.t, 2 * np.t - 1 - np.q0);
                let l = (2 * la - 1).next_power_of_two();
                let prods: usize = (np.q0..=2 * t - 2)
                    .map(|q| q.min(t - 1) - q.saturating_sub(t - 1) + 1)
                    .sum();
                let bfly = (l / 2) as f64 * (l as f64).log2();
                let npf = E::NP as f64 / 8.0;
                let fixed = 0.76e-6 * npf * (2 * la) as f64 + 1.1e-6 * npf * n as f64;
                println!(
                    "cal {name} la {la} lg {lg} h {h} t {t} nq {nq} b {} secs {best:.6e} fixed {fixed:.6e} bfly {:.6e} prod {:.6e}",
                    np.b,
                    (2 * t + nq) as f64 * bfly,
                    l as f64 * prods as f64
                );
            }
        }
        // the timed calls run on one thread whatever the global pool's size
        rayon::ThreadPoolBuilder::new()
            .num_threads(1)
            .build()
            .unwrap()
            .install(|| {
                rows::<DV<Native>>("dd");
                rows::<QV<Native>>("qd");
                rows::<OV>("od");
            });
    }
}
