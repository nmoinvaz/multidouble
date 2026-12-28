//! Binary floating-point numbers of a fixed count of 64-bit limbs, [`Big<N>`]: sign, an `i64` exponent and an `N`-limb
//! significand (N = 2 to 19, 128 to 1216 bits), for the work that outruns octo-double's 424 bits and 1e308 range.
//!
//! The value of a nonzero number is `(-1)^neg · m / 2^(64 N) · 2^exp` with the significand `m` in `[2^(64N-1),
//! 2^(64N))`: its top bit is always set. Zero has an all-zero significand and has no sign. There are no infinities and
//! no NaN. The arithmetic holds while every exponent, of operands and results, stays below 2^62 in size; past that it
//! panics in debug builds and wraps in release builds. Everything is integer arithmetic on `u64` limbs, with no
//! dependency and no C library: the bits of a result are the same on every platform. On an x86-64 CPU with AVX-512
//! IFMA, the sums of products of eight or more terms at N >= 4 form their products eight at a time in 52-bit limbs:
//! the same integers.
//!
//! # Rounding
//!
//! | operation | result |
//! |---|---|
//! | `+`, `-`, `*`, `/`, [`Big::sqrt`], conversions | correctly rounded to nearest, ties to even |
//! | [`Big::div_u64`] | correctly rounded |
//! | [`Big::exp`] | within 2^8 ulp for \|x\| < 2^50 (`exp_err` in the tests: measured at most 2^6) |
//! | [`Big::ln`] | absolute error within 2^9 · 2^-64N · max(1, \|ln x\|) |
//! | [`BigLu`] | each entry of L and U, and each step of a solve before its division by the pivot, one sum of products as in the next row |
//! | [`Big::dot`], [`Big::cauchy`], [`Big::matvec`], [`Big::matvec_par`], [`BigAcc`] | the exact sum of the products' truncations to the unit 2^(E-128N-64), rounded once: |
//!
//! 1 ulp is 2^(1-64N) of the leading bit (the weight of the last limb bit of a significand in [1/2, 1) times 2).
//!
//! Sums of products. A product `a b` of two N-limb significands has 2N limbs, and [`BigAcc`] keeps it at that length.
//! With the largest exponent E = max(ea + eb) over the terms known first (as in [`Big::dot`]), each product is added to
//! a two's-complement window of 2N + 2 limbs whose unit is u = 2^(E-128N-64): a term of exponent below E is shifted
//! right and loses the bits below u, by truncation toward zero of its magnitude, so a term contributes an error of less
//! than u. The window is rounded once, to nearest even, at the end. For k terms,
//! `|result - exact sum| <= ulp(result)/2 + k u`, and with at most 64N + 64 bits of cancellation against E the sum of
//! the truncations is exact, so the result is the correctly rounded exact sum unless that sum lies within k u of a
//! midpoint between two numbers. The streaming form ([`BigAcc::add_prod`], what [`Real::acc_add_prod`] calls) takes E
//! from the terms as they come and, when a term raises E, shifts the window right, which truncates the window's bits
//! below the new unit (an error below u of the new E per raise, by floor).
//!
//! # Derivations
//!
//! * `+`, `-`: the larger operand's significand sits in a window of N + 3 limbs, two guard limbs below and a carry limb
//!   above; the other is shifted right by the exponent gap with every lost bit or-ed into the lowest bit (a sticky
//!   bit, 127 bits below the rounding position). When the gap is 0 or 1 nothing is lost and the cancellation is exact.
//!   When it is 2 or more at most one bit of normalization is needed, so the rounding position stays 126 bits above the
//!   sticky bit. A sticky bit set makes the subtrahend's window value odd, so the difference is odd, never on a
//!   rounding boundary, and lies on the same side of every boundary as the exact one.
//! * `*`: the exact 2N-limb product, normalized by at most one bit, rounded from the low half.
//! * `/`: Knuth's algorithm D on the significands with one extra quotient limb, the remainder's sign being the sticky
//!   bit.
//! * `sqrt`: the integer square root of the significand placed in 2N + 2 limbs (Newton's iteration from above, whose
//!   limit is the floor), with a root of N + 1 limbs and the remainder as the sticky bit.
//! * `exp`: x = k ln 2 + r with |r| < 0.7 (k is rounded in f64), e^(r/2^24) - 1 by its Taylor series, then 24 steps y
//!   -> y (y + 2), each of which adds at most 2 ulp of y to the relative error, and e^x = 2^k (1 + y). ln 2 is c1 + c2,
//!   c1 its top N - 1 limbs and c2 the rest of its 1024 bits (1280 above N = 15): k c1 has at most 64 N bits and x - k c1 loses nothing, so
//!   r's error does not grow with k.
//! * `ln`: Halley's iteration y -> y + 2 (f - e^y) / (f + e^y) on the significand's fraction f in [0.707, 1.414), whose
//!   cubic convergence leaves the error of `exp`, then `+ e ln 2`. It starts from the series of 2 atanh((f - 1)/(f + 1))
//!   in f64, not from the platform's `ln`, whose last bits differ between systems.
//! * [`BigLu`]: Crout's LU with partial pivoting, the pivot the candidate of largest magnitude by exact comparison, so
//!   entries beyond f64's range in either direction pivot correctly. Each step's entries are independent sums of
//!   products, run in parallel when asked, with the serial bits at any number of threads.
use crate::dd::DD;
use crate::exact::{round_to_f64, BigU, Dy};
use crate::od::OD;
use crate::qd::QD;
use crate::real::Real;
use rayon::prelude::*;
use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Sub};

#[cfg(all(target_arch = "x86_64", not(feature = "portable")))]
mod ifma;
mod lu;
pub use lu::BigLu;

/// the largest N
pub const MAX_N: usize = 19;
const TMP: usize = 2 * MAX_N + 2;
const ACC_L: usize = 2 * MAX_N + 2;
const LN2_N: usize = MAX_N + 1;

/// ln 2 to 1280 bits: a significand in [2^1279, 2^1280) with exponent 0, little-endian
const LN2: [u64; LN2_N] = [
    0x7d2e23de1400b396,
    0xee569d6dfc1efa15,
    0x610d30f88fe551a2,
    0x07f4ca11fb5bfb90,
    0xda2d97c50f3fd5c6,
    0x655fa1872f20e3a2,
    0xf5dfa6bd38303248,
    0x72ce87b19d6548ca,
    0x256fa0ec7657f74b,
    0xb9ea9bc3b136603b,
    0x1acbda11317c387e,
    0x3e96ca16224ae8c5,
    0x27573b291169b825,
    0xed2eae35c1382144,
    0x559552fb4afa1b10,
    0xe7b876206debac98,
    0x8a0d175b8baafa2b,
    0x40f343267298b62d,
    0xc9e3b39803f2f6af,
    0xb17217f7d1cf79ab,
];

/// Deliberate breakage of the arithmetic for the controls of the tests (feature `mutate`).
pub mod mutate {
    /// `*`: the carry out of the first row of partial products dropped
    pub const MUL_DROP_CARRY: u32 = 1;
    /// `*`: the partial products `a[i] b[j]` with i + j < N - 1 left out
    pub const MUL_DROP_LOW: u32 = 2;
    /// rounding: a tie rounds up, not to even
    pub const TIE_UP: u32 = 3;
    /// `+`: the bits shifted out of the smaller operand not or-ed into the sticky bit
    pub const ADD_NO_STICKY: u32 = 4;
    /// the accumulator: the low N limbs of every product dropped
    pub const ACC_DROP_LOW: u32 = 5;
    /// the accumulator: the carry out of one limb of the product's upper half dropped
    pub const ACC_DROP_CARRY: u32 = 6;
    /// `exp`: k ln 2 rounded to N limbs before the subtraction
    pub const EXP_ROUNDED_LN2: u32 = 7;
    /// [`super::BigLu`]: the pivot chosen by the largest |entry| as an f64, which saturates beyond its range
    pub const LU_PIVOT_F64: u32 = 8;
    /// [`super::BigLu`]: a zero pivot not reported
    pub const LU_NO_SINGULAR: u32 = 9;
    /// [`super::BigLu::solve`]: the right side taken without the factorization's row swaps
    pub const LU_SOLVE_NO_PERM: u32 = 10;
    /// the parallel sums of products: each split into one rounded part per thread of the pool
    pub const PAR_SPLIT_DOT: u32 = 11;
    /// [`super::BigLu::factor_shifted`]: the shift added to the diagonal and rounded before the factorization
    pub const LU_SHIFT_ROUNDED: u32 = 12;
    /// the IFMA products of the sums of products: the carry out of one 52-bit column dropped
    pub const IFMA_DROP_CARRY: u32 = 13;
    /// number of ids
    pub const N: u32 = 13;
    /// the mutations' descriptions, by id
    pub const NAMES: [&str; 14] = [
        "none",
        "big: mul drops the carry out of the first row",
        "big: mul drops the low partial products",
        "big: ties round up",
        "big: add without the sticky bit",
        "big: accumulator drops the low limbs of each product",
        "big: accumulator drops a carry in the middle",
        "big: exp subtracts a rounded k ln 2",
        "big: LU pivots by the f64 magnitude",
        "big: LU does not report a zero pivot",
        "big: LU solve skips the row swaps",
        "big: parallel sums split per thread",
        "big: LU rounds the shifted diagonal first",
        "big: IFMA products drop a column's carry",
    ];

    #[cfg(feature = "mutate")]
    thread_local!(static ID: std::cell::Cell<u32> = const { std::cell::Cell::new(0) });

    /// select the mutation for the current thread (0 = none)
    #[cfg(feature = "mutate")]
    pub fn set(id: u32) {
        ID.with(|m| m.set(id));
    }

    /// the mutation selected for the current thread, to select it in another
    #[cfg(feature = "mutate")]
    pub fn get() -> u32 {
        ID.with(|m| m.get())
    }

    /// whether mutation id is selected in the current thread
    #[cfg(feature = "mutate")]
    #[inline(always)]
    pub fn on(id: u32) -> bool {
        ID.with(|m| m.get() == id)
    }

    /// whether this build and CPU run the code that mutation id breaks: [`IFMA_DROP_CARRY`] only where the products
    /// go through IFMA
    #[cfg(feature = "mutate")]
    pub fn reached(id: u32) -> bool {
        id != IFMA_DROP_CARRY || super::ifma_runs()
    }

    /// whether mutation id is selected: never, without the feature `mutate`
    #[cfg(not(feature = "mutate"))]
    #[inline(always)]
    pub fn on(_id: u32) -> bool {
        false
    }
}

/// A binary floating-point number of `N` 64-bit limbs. See the module documentation.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Big<const N: usize> {
    neg: bool,
    exp: i64,
    m: [u64; N],
}

impl<const N: usize> Default for Big<N> {
    fn default() -> Self {
        Self::ZERO
    }
}

/// `t` (little-endian, normalized, top bit set, more than N limbs) and a sticky bit for what lies below, rounded to
/// nearest even to the top N limbs, with value `t / 2^(64 len) 2^exp`
fn round_norm<const N: usize>(neg: bool, exp: i64, t: &[u64], sticky: bool) -> Big<N> {
    let l = t.len();
    debug_assert!(l > N && t[l - 1] >> 63 == 1);
    let mut m = [0u64; N];
    m.copy_from_slice(&t[l - N..]);
    let r = t[l - N - 1];
    let half = r >> 63 == 1;
    let rest = sticky || (r << 1) != 0 || t[..l - N - 1].iter().any(|&x| x != 0);
    let up = half && (rest || m[0] & 1 == 1 || mutate::on(mutate::TIE_UP));
    let mut exp = exp;
    if up {
        let mut i = 0;
        loop {
            let (v, c) = m[i].overflowing_add(1);
            m[i] = v;
            if !c {
                break;
            }
            i += 1;
            if i == N {
                m[N - 1] = 1 << 63;
                exp += 1;
                break;
            }
        }
    }
    Big { neg, exp, m }
}

/// One row of partial products, `w[i..=i + n] += a[i] b`, unrolled.
macro_rules! mul_row {
    ($a:ident, $b:ident, $w:ident, $low:ident, $carry:ident, $n:literal, $i:literal, [$($j:literal)*]) => {{
        let ai = $a[$i] as u128;
        let mut c = 0u64;
        $(
            let p = if $low && $i + $j + 1 < $n { 0 } else { ai * $b[$j] as u128 };
            let v = p + $w[$i + $j] as u128 + c as u128;
            $w[$i + $j] = v as u64;
            c = (v >> 64) as u64;
        )*
        $w[$i + $n] = if $carry && $i == 0 { 0 } else { c };
    }};
}

/// The product of two n-limb significands by rows, unrolled in full into a local array, which the compiler keeps in
/// registers: a loop over the rows would pass every row's limbs to the next through memory. `t` stays a fixed-size
/// array: as a slice, the product at N = 13 and 15 took 16% to 19% longer.
macro_rules! mul_limbs_n {
    ($($attr:meta $name:ident $n:literal $is:tt;)*) => {
        $(
            #[$attr]
            fn $name(a: &[u64; $n], b: &[u64; $n], t: &mut [u64; TMP]) {
                let low = mutate::on(mutate::MUL_DROP_LOW);
                let carry = mutate::on(mutate::MUL_DROP_CARRY);
                let mut w = [0u64; 2 * $n];
                mul_limbs_n!(@rows a, b, w, low, carry, $n, $is, $is);
                t[..2 * $n].copy_from_slice(&w);
            }
        )*
    };
    (@rows $a:ident, $b:ident, $w:ident, $low:ident, $carry:ident, $n:literal, [$($i:literal)*], $js:tt) => {
        $( mul_row!($a, $b, $w, $low, $carry, $n, $i, $js); )*
    };
}

mul_limbs_n! {
    inline(always) mul_limbs_2 2 [0 1];
    inline(always) mul_limbs_3 3 [0 1 2];
    inline(always) mul_limbs_4 4 [0 1 2 3];
    inline(never) mul_limbs_5 5 [0 1 2 3 4];
    inline(never) mul_limbs_6 6 [0 1 2 3 4 5];
    inline(never) mul_limbs_7 7 [0 1 2 3 4 5 6];
    inline(never) mul_limbs_8 8 [0 1 2 3 4 5 6 7];
    inline(never) mul_limbs_9 9 [0 1 2 3 4 5 6 7 8];
    inline(never) mul_limbs_10 10 [0 1 2 3 4 5 6 7 8 9];
    inline(never) mul_limbs_11 11 [0 1 2 3 4 5 6 7 8 9 10];
    inline(never) mul_limbs_12 12 [0 1 2 3 4 5 6 7 8 9 10 11];
    inline(never) mul_limbs_13 13 [0 1 2 3 4 5 6 7 8 9 10 11 12];
    inline(never) mul_limbs_14 14 [0 1 2 3 4 5 6 7 8 9 10 11 12 13];
    inline(never) mul_limbs_15 15 [0 1 2 3 4 5 6 7 8 9 10 11 12 13 14];
    inline(never) mul_limbs_16 16 [0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15];
    inline(never) mul_limbs_17 17 [0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16];
    inline(never) mul_limbs_18 18 [0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17];
    inline(never) mul_limbs_19 19 [0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18];
}

/// t = a b for N-limb a, b: the 2N limbs of t
#[inline(always)]
fn mul_limbs<const N: usize>(a: &[u64; N], b: &[u64; N], t: &mut [u64; TMP]) {
    macro_rules! go {
        ($f:ident) => {
            $f(
                a.as_slice().try_into().unwrap(),
                b.as_slice().try_into().unwrap(),
                t,
            )
        };
    }
    match N {
        2 => go!(mul_limbs_2),
        3 => go!(mul_limbs_3),
        4 => go!(mul_limbs_4),
        5 => go!(mul_limbs_5),
        6 => go!(mul_limbs_6),
        7 => go!(mul_limbs_7),
        8 => go!(mul_limbs_8),
        9 => go!(mul_limbs_9),
        10 => go!(mul_limbs_10),
        11 => go!(mul_limbs_11),
        12 => go!(mul_limbs_12),
        13 => go!(mul_limbs_13),
        14 => go!(mul_limbs_14),
        15 => go!(mul_limbs_15),
        16 => go!(mul_limbs_16),
        17 => go!(mul_limbs_17),
        18 => go!(mul_limbs_18),
        19 => go!(mul_limbs_19),
        _ => unreachable!(),
    }
}

/// t = a b on slices; t has a.len() + b.len() limbs and must be zero on entry
fn mul_slices(a: &[u64], b: &[u64], t: &mut [u64]) {
    for (i, &ai) in a.iter().enumerate() {
        let mut carry = 0u64;
        for (j, &bj) in b.iter().enumerate() {
            let v = ai as u128 * bj as u128 + t[i + j] as u128 + carry as u128;
            t[i + j] = v as u64;
            carry = (v >> 64) as u64;
        }
        t[i + b.len()] = carry;
    }
}

/// w >> d with every bit shifted out or-ed into bit 0
fn shr_jam(w: &mut [u64], d: u64) {
    let len = w.len();
    let sticky = !mutate::on(mutate::ADD_NO_STICKY);
    if d >= 64 * len as u64 {
        let any = w.iter().any(|&x| x != 0);
        w.fill(0);
        w[0] = (any && sticky) as u64;
        return;
    }
    let (ws, bs) = ((d / 64) as usize, (d % 64) as u32);
    let mut lost = w[..ws].iter().any(|&x| x != 0);
    if bs > 0 {
        lost |= w[ws] << (64 - bs) != 0;
    }
    for k in 0..len {
        let lo = if k + ws < len { w[k + ws] } else { 0 };
        let hi = if k + ws + 1 < len { w[k + ws + 1] } else { 0 };
        w[k] = if bs == 0 { lo } else { (lo >> bs) | (hi << (64 - bs)) };
    }
    if lost && sticky {
        w[0] |= 1;
    }
}

/// w << d, for d below 64 len and no bit shifted out of the top
fn shl_bits(w: &mut [u64], d: u32) {
    let len = w.len();
    let (ws, bs) = ((d / 64) as usize, d % 64);
    for k in (0..len).rev() {
        let lo = if k >= ws { w[k - ws] } else { 0 };
        let lo2 = if k > ws { w[k - ws - 1] } else { 0 };
        w[k] = if bs == 0 { lo } else { (lo << bs) | (lo2 >> (64 - bs)) };
    }
}

fn shr1(w: &mut [u64]) {
    let len = w.len();
    for k in 0..len {
        let hi = if k + 1 < len { w[k + 1] << 63 } else { 0 };
        w[k] = (w[k] >> 1) | hi;
    }
}

/// Knuth's algorithm D: u (m + n + 1 limbs) divided by v (n >= 2 limbs, top bit set); q gets the m + 1 limbs of the
/// quotient and u[..n] the remainder
fn divrem(u: &mut [u64], v: &[u64], q: &mut [u64]) {
    let n = v.len();
    let m = q.len() - 1;
    debug_assert!(u.len() == m + n + 1 && n >= 2 && v[n - 1] >> 63 == 1);
    const B: u128 = 1 << 64;
    let vt = v[n - 1] as u128;
    let vs = v[n - 2] as u128;
    for j in (0..=m).rev() {
        let num = ((u[j + n] as u128) << 64) | u[j + n - 1] as u128;
        let mut qhat = num / vt;
        let mut rhat = num % vt;
        while qhat >= B || qhat * vs > ((rhat << 64) | u[j + n - 2] as u128) {
            qhat -= 1;
            rhat += vt;
            if rhat >= B {
                break;
            }
        }
        let mut mulc = 0u128;
        let mut borrow = false;
        for i in 0..n {
            let p = qhat * v[i] as u128 + mulc;
            mulc = p >> 64;
            let (d, b1) = u[i + j].overflowing_sub(p as u64);
            let (d, b2) = d.overflowing_sub(borrow as u64);
            u[i + j] = d;
            borrow = b1 | b2;
        }
        let (d, b1) = u[j + n].overflowing_sub(mulc as u64);
        let (d, b2) = d.overflowing_sub(borrow as u64);
        u[j + n] = d;
        if b1 | b2 {
            qhat -= 1;
            let mut c = false;
            for i in 0..n {
                let (s1, c1) = u[i + j].overflowing_add(v[i]);
                let (s2, c2) = s1.overflowing_add(c as u64);
                u[i + j] = s2;
                c = c1 | c2;
            }
            u[j + n] = u[j + n].wrapping_add(c as u64);
        }
        q[j] = qhat as u64;
    }
}

const fn pow2neg(k: usize) -> f64 {
    f64::from_bits(((1023 - k) as u64) << 52)
}

impl<const N: usize> Big<N> {
    const OK: () = assert!(N >= 2 && N <= MAX_N, "Big<N> needs 2 <= N <= 19");
    /// 0
    pub const ZERO: Self = {
        let () = Self::OK;
        Big {
            neg: false,
            exp: 0,
            m: [0; N],
        }
    };
    /// 1
    pub const ONE: Self = {
        let () = Self::OK;
        let mut m = [0u64; N];
        m[N - 1] = 1 << 63;
        Big { neg: false, exp: 1, m }
    };
    /// the number of bits of the significand
    pub const BITS: usize = 64 * N;

    /// the exact value `(-1)^neg · limbs · 2^e` (little-endian limbs of any length, any zero limbs), correctly rounded
    pub fn from_limbs(neg: bool, limbs: &[u64], e: i64) -> Self {
        let mut v = limbs.to_vec();
        while v.last() == Some(&0) {
            v.pop();
        }
        Self::from_mag(neg, &BigU(v), e, false)
    }

    /// `(-1)^neg · mag · 2^e` plus a positive amount below one unit of `mag` if `sticky`, rounded to nearest even
    fn from_mag(neg: bool, mag: &BigU, e: i64, sticky: bool) -> Self {
        let l = mag.bits();
        if l == 0 {
            return Self::ZERO;
        }
        let want = 64 * (N as u64 + 1);
        let (t, e_low, sticky) = if l > want {
            let sh = l - want;
            (mag.shr(sh), e + sh as i64, sticky || mag.any_below(sh))
        } else {
            (mag.shl(want - l), e - (want - l) as i64, sticky)
        };
        let mut buf = [0u64; MAX_N + 1];
        buf[..N + 1].copy_from_slice(&t.0);
        round_norm::<N>(neg, e_low + want as i64, &buf[..N + 1], sticky)
    }

    /// 2^k
    pub fn pow2(k: i64) -> Self {
        let mut r = Self::ONE;
        r.exp += k;
        r
    }

    pub fn is_zero(&self) -> bool {
        self.m[N - 1] == 0
    }
    /// negative (a zero is not)
    pub fn is_negative(&self) -> bool {
        self.neg
    }
    /// `e` with |self| in [2^(e-1), 2^e), for a nonzero number
    pub fn exponent(&self) -> i64 {
        self.exp
    }
    /// the significand's limbs, little-endian, the top bit of the last set (all zero for zero)
    pub fn limbs(&self) -> &[u64; N] {
        &self.m
    }
    pub fn abs(self) -> Self {
        Big { neg: false, ..self }
    }
    /// times 2^k, exactly
    pub fn ldexp(self, k: i64) -> Self {
        if self.is_zero() {
            self
        } else {
            Big {
                exp: self.exp + k,
                ..self
            }
        }
    }

    /// an integer, exactly
    pub fn from_u64(x: u64) -> Self {
        Self::from_u64_exp(false, x, 0)
    }
    pub fn from_i64(x: i64) -> Self {
        Self::from_u64_exp(x < 0, x.unsigned_abs(), 0)
    }
    /// `(-1)^neg · x · 2^e0`, exactly
    fn from_u64_exp(neg: bool, x: u64, e0: i64) -> Self {
        let () = Self::OK;
        if x == 0 {
            return Self::ZERO;
        }
        let lz = x.leading_zeros();
        let mut m = [0u64; N];
        m[N - 1] = x << lz;
        Big {
            neg,
            exp: e0 + 64 - lz as i64,
            m,
        }
    }
    /// a finite f64, exactly
    pub fn from_f64(x: f64) -> Self {
        assert!(x.is_finite(), "Big::from_f64({x})");
        let b = x.to_bits();
        let ex = ((b >> 52) & 0x7ff) as i64;
        let fr = b & ((1u64 << 52) - 1);
        let (m, e) = if ex == 0 {
            (fr, -1074)
        } else {
            (fr | (1 << 52), ex - 1075)
        };
        Self::from_u64_exp(b >> 63 == 1, m, e)
    }
    /// rounded to nearest even, with an infinity from 2^1024 and subnormals
    pub fn to_f64(self) -> f64 {
        if self.is_zero() {
            return 0.0;
        }
        let sticky = self.m[..N - 1].iter().any(|&x| x != 0);
        let v = round_to_f64(&BigU::from_u64(self.m[N - 1]), self.exp - 64, sticky);
        if self.neg {
            -v
        } else {
            v
        }
    }

    /// the exact value
    pub fn to_dy(self) -> Dy {
        if self.is_zero() {
            return Dy::zero();
        }
        let tz = self.m.iter().position(|&x| x != 0).unwrap() as u64 * 64
            + self.m.iter().find(|&&x| x != 0).unwrap().trailing_zeros() as u64;
        let m = BigU(self.m.to_vec()).shr(tz);
        Dy {
            neg: self.neg,
            m,
            e: self.exp - 64 * N as i64 + tz as i64,
        }
    }
    /// the exact value of a [`Dy`], rounded
    pub fn from_dy(d: &Dy) -> Self {
        Self::from_mag(d.neg, &d.m, d.e, false)
    }
    /// to another width, rounded
    pub fn resize<const M: usize>(self) -> Big<M> {
        let l = N.max(M);
        let mut buf = [0u64; MAX_N + 1];
        if self.is_zero() {
            return Big::<M>::ZERO;
        }
        buf[l - N..l].copy_from_slice(&self.m);
        if l == M {
            let mut m = [0u64; M];
            m.copy_from_slice(&buf[..M]);
            Big {
                neg: self.neg,
                exp: self.exp,
                m,
            }
        } else {
            round_norm::<M>(self.neg, self.exp, &buf[..l], false)
        }
    }

    pub fn from_dd(x: DD) -> Self {
        Self::from_f64(x.lo) + Self::from_f64(x.hi)
    }
    /// hi = RN(x), lo = RN(x - hi)
    pub fn to_dd(self) -> DD {
        let hi = self.to_f64();
        if !hi.is_finite() || hi == 0.0 {
            return DD { hi, lo: 0.0 };
        }
        DD {
            hi,
            lo: (self - Self::from_f64(hi)).to_f64(),
        }
    }
    /// the parts' exact sum, rounded once
    pub fn from_qd(x: QD) -> Self {
        Self::from_dy(&Dy::sum(&x.x))
    }
    /// the parts' exact sum, rounded once
    pub fn from_od(x: OD) -> Self {
        Self::from_dy(&Dy::sum(&x.x))
    }
    /// the parts by greedy round to nearest: x0 = RN(x), x1 = RN(x - x0), ...
    pub fn to_parts<const K: usize>(self) -> [f64; K] {
        let mut r = self;
        let mut x = [0.0; K];
        for xi in x.iter_mut() {
            let c = r.to_f64();
            *xi = c;
            if c == 0.0 || !c.is_finite() {
                break;
            }
            r = r - Self::from_f64(c);
        }
        x
    }
    pub fn to_qd(self) -> QD {
        QD {
            x: self.to_parts::<4>(),
        }
    }
    pub fn to_od(self) -> OD {
        OD {
            x: self.to_parts::<8>(),
        }
    }

    fn cmp_mag(&self, o: &Self) -> Ordering {
        match (self.is_zero(), o.is_zero()) {
            (true, true) => return Ordering::Equal,
            (true, false) => return Ordering::Less,
            (false, true) => return Ordering::Greater,
            _ => {}
        }
        if self.exp != o.exp {
            return self.exp.cmp(&o.exp);
        }
        for k in (0..N).rev() {
            if self.m[k] != o.m[k] {
                return self.m[k].cmp(&o.m[k]);
            }
        }
        Ordering::Equal
    }

    /// self / k, correctly rounded
    pub fn div_u64(self, k: u64) -> Self {
        self / Self::from_u64(k)
    }

    /// The square root, correctly rounded.
    ///
    /// # Panics
    ///
    /// For a negative number.
    pub fn sqrt(self) -> Self {
        let () = Self::OK;
        assert!(!self.neg, "Big::sqrt of a negative number");
        if self.is_zero() {
            return self;
        }
        let r = N + 1;
        let two_r = 2 * r;
        let mut x = [0u64; TMP];
        x[N + 2..two_r].copy_from_slice(&self.m);
        let odd = self.exp & 1 != 0;
        if odd {
            shr1(&mut x[..two_r]);
        }
        let e2 = if odd { (self.exp + 1) / 2 } else { self.exp / 2 };
        let x0 = x[two_r - 1] as f64;
        let y = (x0 * (1.0 + pow2neg(51)) + 4.0).sqrt() * (1.0 + pow2neg(50));
        let top = (y * 4294967296.0).ceil() as u64;
        let mut s = [0u64; MAX_N + 1];
        s[r - 1] = top;
        if top == u64::MAX {
            s[..r - 1].fill(u64::MAX);
        }
        loop {
            let mut u = [0u64; TMP + 1];
            u[..two_r].copy_from_slice(&x[..two_r]);
            let mut q = [0u64; MAX_N + 2];
            divrem(&mut u[..two_r + 1], &s[..r], &mut q[..r + 1]);
            let mut sum = [0u64; MAX_N + 2];
            let mut c = false;
            for k in 0..=r {
                let a = if k < r { s[k] } else { 0 };
                let (s1, c1) = a.overflowing_add(q[k]);
                let (s2, c2) = s1.overflowing_add(c as u64);
                sum[k] = s2;
                c = c1 | c2;
            }
            shr1(&mut sum[..r + 1]);
            let mut cmp = sum[r].cmp(&0);
            if cmp == Ordering::Equal {
                for k in (0..r).rev() {
                    if sum[k] != s[k] {
                        cmp = sum[k].cmp(&s[k]);
                        break;
                    }
                }
            }
            if cmp != Ordering::Less {
                break;
            }
            s[..r].copy_from_slice(&sum[..r]);
        }
        let mut sq = [0u64; TMP];
        mul_slices(&s[..r], &s[..r], &mut sq[..two_r]);
        let sticky = sq[..two_r] != x[..two_r];
        round_norm::<N>(false, e2, &s[..r], sticky)
    }

    /// 1 / self, correctly rounded
    pub fn recip(self) -> Self {
        Self::ONE / self
    }

    fn ln2() -> Self {
        round_norm::<N>(false, 0, &LN2, false)
    }

    /// ln 2 as its top N - 1 limbs and the rest
    fn ln2_parts() -> (Self, Self) {
        let mut top = [0u64; N];
        top[1..].copy_from_slice(&LN2[LN2_N + 1 - N..]);
        let c1 = Big {
            neg: false,
            exp: 0,
            m: top,
        };
        // up to 15 limbs c2 ends at ln 2's 1024th bit, which fixes the bits of `exp`
        let low = if N <= 15 { LN2_N - 16 } else { 0 };
        (
            c1,
            Self::from_limbs(false, &LN2[low..LN2_N + 1 - N], -64 * (LN2_N - low) as i64),
        )
    }

    /// e^self, within 2^8 ulp for |self| < 2^50 (see the module documentation)
    ///
    /// # Panics
    ///
    /// For |self| of 2^50 or more.
    pub fn exp(self) -> Self {
        if self.is_zero() || self.exp < -64 * N as i64 - 1 {
            return Self::ONE;
        }
        assert!(self.exp <= 50, "Big::exp: argument out of range");
        let xf = self.to_f64();
        let k = (xf / std::f64::consts::LN_2).round() as i64;
        let kb = Self::from_i64(k);
        let r = if mutate::on(mutate::EXP_ROUNDED_LN2) {
            self - kb * Self::ln2()
        } else {
            let (c1, c2) = Self::ln2_parts();
            (self - kb * c1) - kb * c2
        };
        const S: i64 = 24;
        let rs = r.ldexp(-S);
        let mut term = rs;
        let mut sum = rs;
        let mut i = 2u64;
        while !term.is_zero() && term.exp > sum.exp - 64 * N as i64 - 8 {
            term = (term * rs).div_u64(i);
            sum = sum + term;
            i += 1;
        }
        let two = Self::from_u64(2);
        for _ in 0..S {
            sum = sum * (sum + two);
        }
        (Self::ONE + sum).ldexp(k)
    }

    /// the natural logarithm, with the error given in the module documentation
    ///
    /// # Panics
    ///
    /// Unless positive.
    pub fn ln(self) -> Self {
        assert!(!self.neg && !self.is_zero(), "Big::ln of a number not positive");
        let mut f = Big { exp: 0, ..self };
        let mut e = self.exp;
        if f.to_f64() < std::f64::consts::FRAC_1_SQRT_2 {
            f = f.ldexp(1);
            e -= 1;
        }
        let x = f.to_f64();
        let z = (x - 1.0) / (x + 1.0);
        let s = (0..12).rev().fold(0.0, |s, k| s * (z * z) + 1.0 / (2 * k + 1) as f64);
        let mut y = Self::from_f64(2.0 * z * s);
        for _ in 0..10 {
            let ey = y.exp();
            let d = ((f - ey) / (f + ey)).ldexp(1);
            y = y + d;
            if d.is_zero() || d.exp <= -(64 * N as i64) - 4 {
                break;
            }
        }
        y + Self::from_i64(e) * Self::ln2()
    }

    /// `sum_j a[j] b[k - j]` for j = 0..=k, through the accumulator with the exponent known first
    ///
    /// # Panics
    ///
    /// Unless `a` and `b` have more than k elements.
    pub fn cauchy(a: &[Self], b: &[Self], k: usize) -> Self {
        sum_prods(k + 1, |j| (&a[j], &b[k - j]))
    }

    /// `sum_j a[j] b[j]`, through the accumulator with the exponent known first
    ///
    /// # Panics
    ///
    /// Unless `a` and `b` have the same length.
    pub fn dot(a: &[Self], b: &[Self]) -> Self {
        assert_eq!(a.len(), b.len());
        sum_prods(a.len(), |j| (&a[j], &b[j]))
    }

    /// y = m x for the row-major `rows × cols` matrix m
    ///
    /// # Panics
    ///
    /// Unless the lengths are rows·cols, cols and rows.
    pub fn matvec(m: &[Self], rows: usize, cols: usize, x: &[Self], y: &mut [Self]) {
        assert!(m.len() == rows * cols && x.len() == cols && y.len() == rows);
        for (yi, row) in y.iter_mut().zip(m.chunks_exact(cols.max(1))) {
            *yi = Self::dot(row, x);
        }
        if cols == 0 {
            y.fill(Self::ZERO);
        }
    }

    /// [`Big::matvec`] with the rows spread over rayon's current pool. Each row is the same [`Big::dot`], so the
    /// result has `matvec`'s bits at any number of threads.
    ///
    /// # Panics
    ///
    /// Unless the lengths are rows·cols, cols and rows.
    pub fn matvec_par(m: &[Self], rows: usize, cols: usize, x: &[Self], y: &mut [Self]) {
        assert!(m.len() == rows * cols && x.len() == cols && y.len() == rows);
        if cols == 0 {
            y.fill(Self::ZERO);
            return;
        }
        let split = mutate::on(mutate::PAR_SPLIT_DOT);
        if !lu::worth_threads::<N>(rows, cols) {
            return Self::matvec(m, rows, cols, x, y);
        }
        y.par_iter_mut()
            .zip(m.par_chunks_exact(cols))
            .with_min_len(lu::grain::<N>(cols))
            .for_each(|(yi, row)| *yi = lu::terms(None, None, row, x, split));
    }

    /// parsed from a decimal ("-1.234e-5", "3.14159...", "42"), correctly rounded
    ///
    /// # Errors
    ///
    /// A message when `s` is not a decimal number or its exponent is beyond 10^6.
    pub fn parse(s: &str) -> Result<Self, String> {
        let (neg, digits, e10) = crate::qd::lex_decimal(s)?;
        let d = digits.len() as i64;
        if d == 0 {
            return Ok(Self::ZERO);
        }
        if e10.saturating_add(d).abs() > 1_000_000 || e10.abs() > 1_000_000 {
            return Err(format!("{s}: exponent out of range"));
        }
        let n = BigU::from_dec(&digits);
        if e10 >= 0 {
            return Ok(Self::from_mag(neg, &n.mul(&BigU::pow_small(10, e10 as u64)), 0, false));
        }
        let k = (-e10) as u64;
        let bits10 = k * 3322 / 1000 + 2;
        let sh = (64 * N as u64 + 66 + bits10).saturating_sub(n.bits());
        let (q, sticky) = n.shl(sh).div_pow10(k);
        Ok(Self::from_mag(neg, &q, -(sh as i64), sticky))
    }

    /// scientific notation with `digits` significant digits (at most about 0.30103 · 64 N), correctly rounded from the
    /// exact value, "-1.2345e-05" style
    ///
    /// # Panics
    ///
    /// For an exponent above 2^22 in size (values past about 10^1262611 or below its inverse), whose exact decimal
    /// digits would fill the memory.
    pub fn to_sci(self, digits: usize) -> String {
        assert!(self.exp.unsigned_abs() <= 1 << 22, "Big::to_sci: exponent out of range");
        let max = (64.0 * N as f64 * std::f64::consts::LOG10_2).ceil() as usize;
        crate::qd::sci_dy(&self.to_dy(), false, digits.min(max))
    }
}

impl<const N: usize> Neg for Big<N> {
    type Output = Big<N>;
    fn neg(self) -> Big<N> {
        Big {
            neg: !self.neg && !self.is_zero(),
            ..self
        }
    }
}

impl<const N: usize> Add for Big<N> {
    type Output = Big<N>;
    fn add(self, o: Big<N>) -> Big<N> {
        let () = Self::OK;
        if self.is_zero() {
            return o;
        }
        if o.is_zero() {
            return self;
        }
        let (a, b) = if self.cmp_mag(&o) != Ordering::Less {
            (self, o)
        } else {
            (o, self)
        };
        let l = N + 3;
        let d = (a.exp - b.exp) as u64;
        let mut w = [0u64; MAX_N + 3];
        let mut v = [0u64; MAX_N + 3];
        w[2..N + 2].copy_from_slice(&a.m);
        v[2..N + 2].copy_from_slice(&b.m);
        shr_jam(&mut v[..l], d);
        let mut c = false;
        if a.neg == b.neg {
            for k in 0..l {
                let (s1, c1) = w[k].overflowing_add(v[k]);
                let (s2, c2) = s1.overflowing_add(c as u64);
                w[k] = s2;
                c = c1 | c2;
            }
        } else {
            for k in 0..l {
                let (s1, c1) = w[k].overflowing_sub(v[k]);
                let (s2, c2) = s1.overflowing_sub(c as u64);
                w[k] = s2;
                c = c1 | c2;
            }
        }
        let Some(hi) = w[..l].iter().rposition(|&x| x != 0) else {
            return Self::ZERO;
        };
        let lz = (l - 1 - hi) as u32 * 64 + w[hi].leading_zeros();
        if lz > 0 {
            shl_bits(&mut w[..l], lz);
        }
        round_norm::<N>(a.neg, a.exp + 64 - lz as i64, &w[..l], false)
    }
}

impl<const N: usize> Sub for Big<N> {
    type Output = Big<N>;
    fn sub(self, o: Big<N>) -> Big<N> {
        self + (-o)
    }
}

impl<const N: usize> Mul for Big<N> {
    type Output = Big<N>;
    fn mul(self, o: Big<N>) -> Big<N> {
        let () = Self::OK;
        if self.is_zero() || o.is_zero() {
            return Self::ZERO;
        }
        let mut t = [0u64; TMP];
        mul_limbs::<N>(&self.m, &o.m, &mut t);
        let mut exp = self.exp + o.exp;
        if t[2 * N - 1] >> 63 == 0 {
            shl_bits(&mut t[..2 * N], 1);
            exp -= 1;
        }
        round_norm::<N>(self.neg != o.neg, exp, &t[..2 * N], false)
    }
}

impl<const N: usize> Div for Big<N> {
    type Output = Big<N>;
    /// correctly rounded
    ///
    /// # Panics
    ///
    /// When the divisor is zero.
    fn div(self, o: Big<N>) -> Big<N> {
        let () = Self::OK;
        assert!(!o.is_zero(), "Big: division by zero");
        if self.is_zero() {
            return Self::ZERO;
        }
        let mut u = [0u64; TMP];
        u[N + 1..2 * N + 1].copy_from_slice(&self.m);
        let mut q = [0u64; MAX_N + 2];
        divrem(&mut u[..2 * N + 2], &o.m, &mut q[..N + 2]);
        let sticky = u[..N].iter().any(|&x| x != 0);
        let neg = self.neg != o.neg;
        let e = self.exp - o.exp;
        if q[N + 1] != 0 {
            shl_bits(&mut q[..N + 2], 63);
            round_norm::<N>(neg, e + 1, &q[..N + 2], sticky)
        } else {
            round_norm::<N>(neg, e, &q[..N + 1], sticky)
        }
    }
}

impl<const N: usize> PartialOrd for Big<N> {
    fn partial_cmp(&self, o: &Big<N>) -> Option<Ordering> {
        if self.neg != o.neg {
            return Some(if self.neg { Ordering::Less } else { Ordering::Greater });
        }
        let m = self.cmp_mag(o);
        Some(if self.neg { m.reverse() } else { m })
    }
}

/// The accumulator of a sum of products of [`Big<N>`]: a two's-complement window of 2N + 2 limbs on which each product
/// is added at its full length of 2N limbs, rounded once by [`BigAcc::finish`]. The error is bounded in the module
/// documentation.
#[derive(Clone, Copy, Debug)]
pub struct BigAcc<const N: usize> {
    w: [u64; ACC_L],
    e: i64,
    any: bool,
}

impl<const N: usize> Default for BigAcc<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> BigAcc<N> {
    const L: usize = 2 * N + 2;

    /// the empty sum
    pub fn new() -> Self {
        let () = Big::<N>::OK;
        BigAcc {
            w: [0; ACC_L],
            e: 0,
            any: false,
        }
    }

    /// the empty sum, with the window anchored at the exponent `e` (the largest `a.exponent() + b.exponent()` of the
    /// products to come: [`BigAcc::add_prod`] then never shifts the window)
    pub fn anchored(e: i64) -> Self {
        let mut s = Self::new();
        s.e = e;
        s.any = true;
        s
    }

    /// the window shifted right by d bits, toward minus infinity
    fn shift_right(&mut self, d: u64) {
        let l = Self::L;
        let s = if self.w[l - 1] >> 63 == 1 { u64::MAX } else { 0 };
        if d >= 64 * l as u64 {
            self.w[..l].fill(s);
            return;
        }
        let (q, r) = ((d / 64) as usize, (d % 64) as u32);
        for k in 0..l {
            let lo = if k + q < l { self.w[k + q] } else { s };
            let hi = if k + q + 1 < l { self.w[k + q + 1] } else { s };
            self.w[k] = if r == 0 { lo } else { (lo >> r) | (hi << (64 - r)) };
        }
    }

    /// self += a b
    pub fn add_prod(&mut self, a: &Big<N>, b: &Big<N>) {
        if a.is_zero() || b.is_zero() {
            return;
        }
        let ep = a.exp + b.exp;
        if !self.any {
            self.any = true;
            self.e = ep;
        } else if ep > self.e {
            if self.w[..Self::L].iter().any(|&x| x != 0) {
                self.shift_right((ep - self.e) as u64);
            }
            self.e = ep;
        }
        self.add_prod_below(a, b);
    }

    /// self += a b, for a b of exponent at most the window's
    #[inline(always)]
    fn add_prod_below(&mut self, a: &Big<N>, b: &Big<N>) {
        let mut p = [0u64; TMP];
        mul_limbs::<N>(&a.m, &b.m, &mut p);
        self.add_limbs(&mut p, a.exp + b.exp, a.neg != b.neg);
    }

    /// self += the products f(j), j < n, of exponent at most the window's, eight at a time through IFMA; false, and
    /// nothing added, where the CPU or N does not take that path
    #[cfg(all(target_arch = "x86_64", not(feature = "portable")))]
    fn add_prods_ifma<'a, F: Fn(usize) -> (&'a Big<N>, &'a Big<N>)>(&mut self, n: usize, f: F) -> bool {
        if N < ifma::MIN_N || n < 8 || !ifma::available() {
            return false;
        }
        let drop_carry = mutate::on(mutate::IFMA_DROP_CARRY);
        let (mut a, mut b) = ([[0u64; 8]; N], [[0u64; 8]; N]);
        let mut lanes = [(0i64, false); 8];
        let mut out = [[0u64; 8]; TMP];
        let mut k = 0;
        let mut j = 0;
        while j < n || k > 0 {
            if j < n {
                let (x, y) = f(j);
                j += 1;
                if x.is_zero() || y.is_zero() {
                    continue;
                }
                for i in 0..N {
                    a[i][k] = x.m[i];
                    b[i][k] = y.m[i];
                }
                lanes[k] = (x.exp + y.exp, x.neg != y.neg);
                k += 1;
                if k < 8 {
                    continue;
                }
            }
            // SAFETY: ifma::available() holds, checked above. Lanes k and up hold earlier terms, left unused.
            unsafe { ifma::products::<N>(&a, &b, &mut out, drop_carry) };
            for (l, &(e, neg)) in lanes[..k].iter().enumerate() {
                let mut p = [0u64; TMP];
                for (w, x) in p[..2 * N].iter_mut().enumerate() {
                    *x = out[w][l];
                }
                self.add_limbs(&mut p, e, neg);
            }
            k = 0;
        }
        true
    }

    /// self += (-1)^neg p, the 2N limbs p of a product of exponent e at most the window's
    #[inline(always)]
    fn add_limbs(&mut self, p: &mut [u64; TMP], e: i64, neg: bool) {
        if mutate::on(mutate::ACC_DROP_LOW) {
            p[..N].fill(0);
        }
        let d = self.e - e;
        debug_assert!(d >= 0);
        let sh = 64 - d;
        let (q, r) = (sh.div_euclid(64), sh.rem_euclid(64) as u32);
        let n2 = 2 * N;
        let mut s = [0u64; TMP];
        if r == 0 {
            s[..n2].copy_from_slice(&p[..n2]);
        } else {
            s[0] = p[0] << r;
            for i in 1..n2 {
                s[i] = (p[i] << r) | (p[i - 1] >> (64 - r));
            }
            s[n2] = p[n2 - 1] >> (64 - r);
        }
        let drop_carry = mutate::on(mutate::ACC_DROP_CARRY);
        let k0 = q.max(0) as usize;
        let k1 = ((q + n2 as i64 + 1).max(0) as usize).min(Self::L);
        if k1 <= k0 {
            return;
        }
        let i0 = (k0 as i64 - q) as usize;
        let mut c = false;
        let win = &mut self.w[k0..k1];
        let src = &s[i0..i0 + (k1 - k0)];
        if neg {
            for (k, (w, &x)) in win.iter_mut().zip(src).enumerate() {
                let (s1, c1) = w.overflowing_sub(x);
                let (s2, c2) = s1.overflowing_sub(c as u64);
                *w = s2;
                c = (c1 | c2) && !(drop_carry && k0 + k == k0 + N + 1);
            }
        } else {
            for (k, (w, &x)) in win.iter_mut().zip(src).enumerate() {
                let (s1, c1) = w.overflowing_add(x);
                let (s2, c2) = s1.overflowing_add(c as u64);
                *w = s2;
                c = (c1 | c2) && !(drop_carry && k0 + k == k0 + N + 1);
            }
        }
        let mut k = k1;
        while c && k < Self::L {
            let (s, cc) = if neg {
                self.w[k].overflowing_sub(1)
            } else {
                self.w[k].overflowing_add(1)
            };
            self.w[k] = s;
            c = cc;
            k += 1;
        }
    }

    /// the sum, rounded to nearest even
    pub fn finish(&self) -> Big<N> {
        let l = Self::L;
        let mut t = [0u64; ACC_L];
        t[..l].copy_from_slice(&self.w[..l]);
        let neg = t[l - 1] >> 63 == 1;
        if neg {
            let mut c = true;
            for x in t[..l].iter_mut() {
                let (s, o) = (!*x).overflowing_add(c as u64);
                *x = s;
                c = o;
            }
        }
        let Some(hi) = t[..l].iter().rposition(|&x| x != 0) else {
            return Big::ZERO;
        };
        let lz = (l - 1 - hi) as u32 * 64 + t[hi].leading_zeros();
        if lz > 0 {
            shl_bits(&mut t[..l], lz);
        }
        round_norm::<N>(neg, self.e + 64 - lz as i64, &t[..l], false)
    }
}

/// the sum of `n` products `f(j)`, the largest exponent found first
fn sum_prods<'a, const N: usize, F: Fn(usize) -> (&'a Big<N>, &'a Big<N>)>(n: usize, f: F) -> Big<N> {
    let top = (0..n)
        .map(&f)
        .filter(|(a, b)| !a.is_zero() && !b.is_zero())
        .map(|(a, b)| a.exp + b.exp)
        .max();
    let Some(e) = top else {
        return Big::ZERO;
    };
    let mut acc = BigAcc::<N>::anchored(e);
    #[cfg(all(target_arch = "x86_64", not(feature = "portable")))]
    if acc.add_prods_ifma(n, &f) {
        return acc.finish();
    }
    for j in 0..n {
        let (a, b) = f(j);
        if !a.is_zero() && !b.is_zero() {
            acc.add_prod_below(a, b);
        }
    }
    acc.finish()
}

/// whether the sums of products of eight or more terms at N >= 4 go through IFMA on this CPU
#[cfg(feature = "mutate")]
fn ifma_runs() -> bool {
    #[cfg(all(target_arch = "x86_64", not(feature = "portable")))]
    return ifma::available();
    #[cfg(not(all(target_arch = "x86_64", not(feature = "portable"))))]
    false
}

impl<const N: usize> Real for Big<N> {
    const NAME: &'static str = "big";
    const PARTS: usize = (64 * N).div_ceil(52);
    const ZERO: Self = Big::<N>::ZERO;
    const ONE: Self = Big::<N>::ONE;
    const ROUNDOFF: f64 = pow2neg(64 * N);
    const UNIT: f64 = pow2neg(64 * N - 1);
    const EPSILON: f64 = pow2neg(64 * N - 1);

    fn from_f64(x: f64) -> Self {
        Big::from_f64(x)
    }
    fn to_f64(self) -> f64 {
        Big::to_f64(self)
    }
    fn from_dd(x: DD) -> Self {
        Big::from_dd(x)
    }
    fn to_dd(self) -> DD {
        Big::to_dd(self)
    }
    fn mul_f(self, b: f64) -> Self {
        self * Big::from_f64(b)
    }
    fn is_finite(self) -> bool {
        true
    }
    fn recip(self) -> Self {
        Big::recip(self)
    }
    fn sqrt(self) -> Self {
        Big::sqrt(self)
    }
    fn exp(self) -> Self {
        Big::exp(self)
    }
    fn ln(self) -> Self {
        Big::ln(self)
    }
    fn recip_int(k: u64) -> Self {
        assert!((1..1 << 60).contains(&k), "recip_int: k out of range");
        Self::ONE.div_u64(k)
    }
    fn from_ratio(p: i64, q: u64) -> Self {
        assert!((1..1 << 60).contains(&q), "from_ratio: q out of range");
        Big::from_i64(p).div_u64(q)
    }

    type Acc = BigAcc<N>;
    fn acc_zero() -> BigAcc<N> {
        BigAcc::new()
    }
    fn acc_add_prod(mut acc: BigAcc<N>, a: Self, b: Self) -> BigAcc<N> {
        acc.add_prod(&a, &b);
        acc
    }
    fn acc_finish(acc: BigAcc<N>) -> Self {
        acc.finish()
    }
    fn cauchy(a: &[Self], b: &[Self], k: usize) -> Self {
        if crate::real::mutate::on(crate::real::mutate::PLAIN_CAUCHY) {
            let mut s = a[0] * b[k];
            for j in 1..=k {
                s = s + a[j] * b[k - j];
            }
            return s;
        }
        Big::cauchy(a, b, k)
    }

    fn parse(s: &str) -> Result<Self, String> {
        Big::parse(s)
    }
    fn to_sci(self, digits: usize) -> String {
        Big::to_sci(self, digits)
    }
}
