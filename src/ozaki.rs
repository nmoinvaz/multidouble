//! Products of double-double, quad-double and octo-double matrices by Ozaki scheme II in f64 (K. Ozaki, Y. Uchino,
//! T. Imamura, Ozaki Scheme II: A GEMM-oriented emulation of floating-point matrix multiplication using an integer
//! modular technique, Int. J. High Perform. Comput. Appl., 2026, doi:10.1177/10943420261467787), for the trailing
//! updates of the blocked LUs ([`crate::linalg::QDLu`], [`crate::linalg::ODLu`]), for a constant matrix applied to a
//! field ([`crate::field::DMat`], `products_long`, inner dimensions up to 512) and for the double-double matrix
//! product ([`crate::dot::dd_matmul`], inner dimensions up to 2^16).
//!
//! Each row of the first factor L (m x K) and each column of the second U (K x n) is scaled by a power of two, so that
//! its largest entry lies in [2^(B-1), 2^B), and each of the P parts of each scaled entry is rounded to an integer:
//! L' and U', integers of at most 2^B + P. Their product X = L' U' is formed exactly from residues modulo Q primes m_k
//! below 2^25: the residue matrices are multiplied in f64, and K <= 32 products of balanced residues (at most 2^24)
//! sum to at most 2^53, so every sum is exact. The CRT joins the Q residues of each entry into X itself, as digits,
//! which are rounded to the format and scaled back. Every step is integer arithmetic in f64 except the rounding of the
//! parts and that last rounding, so every backend gives the same bits. The parameters (`Params`):
//!
//! | format        | P | B   | Q  | digits of L' and U' | digits of X   |
//! |---------------|---|-----|----|---------------------|---------------|
//! | double-double | 2 | 186 | 18 | 8 of 24 bits        | 20 of 23 bits |
//! | quad-double   | 4 | 218 | 18 | 10 of 24 bits       | 19 of 24 bits |
//! | octo-double   | 8 | 439 | 36 | 20 of 22 bits       | 40 of 23 bits |
//!
//! An entry of the product L U then errs by at most P 2^-B T_ij, T_ij = max_h |l_ih| sum_h |u_hj| + max_h |u_hj|
//! sum_h |l_ih|, from the rounding of the parts, by at most 2^(-B-1) T_ij from the digits of X left out, and by a
//! rounding of X to the format; the LU's own updates err by about K u S_ij, S_ij = sum_h |l_ih u_hj|, u = 2^-209 in
//! quad-double and 2^-418 in octo-double. T_ij can exceed S_ij by any factor: in a row of L whose entries span many
//! binades, the small ones keep few bits, and they matter where they meet the large entries of U. So each entry also
//! gets S_ij in f64 (from the leading parts, a product of K terms), and the entries with T_ij > 2^10 S_ij are flagged
//! for the caller to form in the format instead, as are the zero products of nonzero terms. The others err by at most
//! about (P + 1/2) 2^(10-B) S_ij before the rounding to the format, which adds up to 2^-212 S_ij in quad-double and
//! 2^-424 S_ij in octo-double (tested, not proved): in all about 2^-205.8 S_ij and 2^-423.7 S_ij, within the error
//! of the format's own updates. That check uses products and sums in a fixed order, so it too is the same on every
//! backend.
//!
//! The double-double format takes 18 moduli, as quad-double does, for SME's tiles (`crate::sme`) and the groups of
//! `sums`, with B = 186: the unflagged entries err by at most about 2.5 2^-176 S_ij = 2^-174.7 S_ij before the
//! rounding, which gives hi the float nearest X and lo the float nearest the rest, as the exact sums of `crate::dot`
//! are rounded. Their bound is about 2^-142.6 S_ij, so the two give the same double-double but where X lies within
//! about 2^-142 S_ij of a midpoint of that rounding.
use crate::dd::{ilog2, pow2i as pow2};
use crate::exact::BigU;
use crate::od::Limb;
use crate::qv::renorm5;
use crate::simd::Simd;
use crate::v8::{M8, V8};
use std::sync::OnceLock;

/// largest inner dimension of `products`: 32 (2^24)^2 = 2^53
pub(crate) const KMAX: usize = 32;
/// largest inner dimension of `products_long`, which reduces its sums after every KMAX terms: the moduli's product
/// exceeds 2^4 K (2^B + P)^2 for K <= 512 in both formats (2^449.99 against 2^449 in quad-double)
pub(crate) const KLONG: usize = 512;
/// 1.5 2^52: x + RND - RND rounds x to the nearest integer (ties to even) for |x| <= 2^51
const RND: f64 = 6_755_399_441_055_744.0;
/// the largest T_ij / S_ij formed by residues
const LOSS: f64 = 1024.0;

/// The scheme for one format: P parts per entry, Q moduli, ND digits of a scaled entry, NS slots of the CRT sum, and
/// the result's NC components (pairs of the sum's digits); the rest in `Params`.
pub(crate) struct Fmt<const P: usize, const Q: usize, const ND: usize, const NS: usize, const NC: usize>;

/// double-double
pub(crate) type Dd = Fmt<2, 18, 8, 20, 5>;
/// quad-double
pub(crate) type Qd = Fmt<4, 18, 10, 19, 5>;
/// octo-double
pub(crate) type Od = Fmt<8, 36, 20, 40, 10>;

/// The parameters of `Fmt`.
pub(crate) trait Params<const P: usize, const Q: usize, const ND: usize, const NS: usize, const NC: usize> {
    /// a scaled entry's largest magnitude lies in [2^(B-1), 2^B)
    const B: i32;
    /// the width of a scaled entry's digits, weights 2^0 .. 2^(WI (ND - 1))
    const WI: i32;
    /// the width of the CRT sum's slots and digits, weights 2^0 .. 2^(WO (NS - 1))
    const WO: i32;
    /// the lowest slot formed
    const S0: usize;
    /// the lowest digit kept, of weight 2^(B - 2): the digits J0 .. J0 + 2 NC - 1 in NC pairs
    const J0: usize;
    /// the largest inner dimension K, a power of two, whose products the CRT covers: |X| <= K (2^B + P)^2 below
    /// M / 16
    const KCRT: usize;
    /// the moduli and the constants, formed once
    fn crt() -> &'static Crt<Q, ND, NS, NC>;
    /// NC nonoverlapping components, the largest first, rounded to the format
    fn round<S: Simd>(c: [V8<S>; NC]) -> [V8<S>; P];
}

impl Params<2, 18, 8, 20, 5> for Dd {
    const B: i32 = 186;
    const WI: i32 = 24;
    const WO: i32 = 23;
    // the slots below sum to at most 2^167.2
    const S0: usize = 6;
    const J0: usize = 8;
    const KCRT: usize = 1 << 16;
    fn crt() -> &'static Crt<18, 8, 20, 5> {
        static C: OnceLock<Crt<18, 8, 20, 5>> = OnceLock::new();
        C.get_or_init(Self::new_crt)
    }
    /// renormalized to four parts (`renorm5`, which errs by at most about 2^-212 of X), then each lane rounded as
    /// `crate::dot::nearest_dd` rounds the exact sums: hi the float nearest the four parts' sum, lo the float nearest
    /// the rest
    #[inline(always)]
    fn round<S: Simd>(c: [V8<S>; 5]) -> [V8<S>; 2] {
        let [q0, q1, q2, q3] = renorm5(c[0], c[1], c[2], c[3], c[4]);
        let q = [q0.to_array(), q1.to_array(), q2.to_array(), q3.to_array()];
        let (mut hi, mut lo) = ([0.0; 8], [0.0; 8]);
        for i in 0..8 {
            let d = crate::dot::nearest_dd([q[0][i], q[1][i], q[2][i], q[3][i]]);
            (hi[i], lo[i]) = (d.hi, d.lo);
        }
        [V8::from_array(hi), V8::from_array(lo)]
    }
}

impl Params<4, 18, 10, 19, 5> for Qd {
    const B: i32 = 218;
    const WI: i32 = 24;
    const WO: i32 = 24;
    // the slots below sum to at most 2^196.2
    const S0: usize = 7;
    const J0: usize = 9;
    const KCRT: usize = KLONG;
    fn crt() -> &'static Crt<18, 10, 19, 5> {
        static C: OnceLock<Crt<18, 10, 19, 5>> = OnceLock::new();
        C.get_or_init(Self::new_crt)
    }
    #[inline(always)]
    fn round<S: Simd>(c: [V8<S>; 5]) -> [V8<S>; 4] {
        renorm5(c[0], c[1], c[2], c[3], c[4])
    }
}

impl Params<8, 36, 20, 40, 10> for Od {
    const B: i32 = 439;
    const WI: i32 = 22;
    const WO: i32 = 23;
    // the slots below sum to at most 2^420.2
    const S0: usize = 17;
    const J0: usize = 19;
    const KCRT: usize = KLONG;
    fn crt() -> &'static Crt<36, 20, 40, 10> {
        static C: OnceLock<Crt<36, 20, 40, 10>> = OnceLock::new();
        C.get_or_init(Self::new_crt)
    }
    #[inline(always)]
    fn round<S: Simd>(c: [V8<S>; 10]) -> [V8<S>; 8] {
        <V8<S> as Limb>::renorm(c)
    }
}

/// The moduli and the constants of the residues and of the CRT.
pub(crate) struct Crt<const Q: usize, const ND: usize, const NS: usize, const NC: usize> {
    m: [f64; Q],
    minv: [f64; Q],
    /// 2^(WI d) c_k mod m_k, balanced, with c_k = (M / m_k)^-1 mod m_k: the first factor's digit weights
    pa: [[f64; ND]; Q],
    /// 2^(WI d) mod m_k, balanced: the second factor's
    pb: [[f64; ND]; Q],
    /// M / m_k in WO-bit limbs, M the product of the moduli
    lim: [[f64; NS]; Q],
    /// M in WO-bit limbs
    plim: [f64; NS],
    /// 2^(WO (J0 + 2u) - 2 (B - 1)): the weight of the digit pair u (digits J0 + 2u, J0 + 2u + 1) scaled back by both
    /// factors' 2^(1 - B)
    cw: [f64; NC],
}

fn is_prime(x: u64) -> bool {
    x >= 2 && (2..).take_while(|d| d * d <= x).all(|d| !x.is_multiple_of(d))
}

/// the product of the given moduli in w-bit limbs
fn limbs<const NS: usize>(m: impl Iterator<Item = u64>, w: i32) -> [f64; NS] {
    let mut l = vec![1u64];
    for v in m {
        let mut carry = 0u64;
        for x in l.iter_mut() {
            let t = *x * v + carry;
            *x = t & ((1 << w) - 1);
            carry = t >> w;
        }
        while carry > 0 {
            l.push(carry & ((1 << w) - 1));
            carry >>= w;
        }
    }
    assert!(l.len() <= NS);
    std::array::from_fn(|j| l.get(j).copied().unwrap_or(0) as f64)
}

/// r mod m in (-m / 2, m / 2)
fn balanced(r: u64, m: u64) -> f64 {
    if r > m / 2 {
        r as f64 - m as f64
    } else {
        r as f64
    }
}

/// x rounded to the nearest integer, |x| <= 2^51
#[inline(always)]
fn round<S: Simd>(x: V8<S>) -> V8<S> {
    x.add(V8::splat(RND)).sub(V8::splat(RND))
}

/// whether the backend fuses a b + c in one instruction (SSE2 and the plain array call `f64::mul_add`)
const fn fused(name: &str) -> bool {
    !matches!(name.as_bytes()[0], b's' | b'p')
}

/// a b + c for integers whose product and sum are exact in f64: the fused form where the backend has one, else a
/// product and a sum, which give the same bits
#[inline(always)]
fn madd<S: Simd>(a: V8<S>, b: V8<S>, c: V8<S>) -> V8<S> {
    if const { fused(S::NAME) } {
        a.fma(b, c)
    } else {
        a.mul(b).add(c)
    }
}

/// x mod m, balanced (|result| <= (m + 3) / 2), for an integer |x| < 2^53 - 2^25
#[inline(always)]
fn reduce<S: Simd>(x: V8<S>, m: f64, minv: f64) -> V8<S> {
    x.sub(round(x.mul(V8::splat(minv))).mul(V8::splat(m)))
}

/// M = prod m_i >= 2^j, from M's bit length in big-integer arithmetic: M >= 2^j exactly when M has more than j bits
fn crt_covers(m: &[u64], j: i32) -> bool {
    m.iter().fold(BigU::from_u64(1), |p, &v| p.mul_small(v)).bits() as i64 > j as i64
}

/// The scaling of a row or column whose largest magnitude is 2^e times [1, 2): factors f1 f2 = 2^(B - 1 - e), each a
/// normal f64, and 2^e, which scales the product back.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Scale {
    pub f1: f64,
    pub f2: f64,
    pub back: f64,
}

impl<const P: usize, const Q: usize, const ND: usize, const NS: usize, const NC: usize> Fmt<P, Q, ND, NS, NC>
where
    Self: Params<P, Q, ND, NS, NC>,
{
    fn new_crt() -> Crt<Q, ND, NS, NC> {
        let (b, wi, wo, j0) = (Self::B, Self::WI, Self::WO, Self::J0 as i32);
        // the Q largest primes at most 2^25 - 17, so that a reduction's |r| <= (m + 3) / 2 stays below 2^24 - 6
        let mut m = [0u64; Q];
        let mut x = (1u64 << 25) - 17;
        for v in m.iter_mut() {
            while !is_prime(x) {
                x -= 2;
            }
            *v = x;
            x -= 2;
        }
        assert!(Self::KCRT.is_power_of_two() && Self::KCRT >= KLONG);
        let lk = Self::KCRT.trailing_zeros() as i32;
        // |X| <= K (2^B + P)^2, and X / M below 2^-4 leaves the quotient estimate of `join` exact
        assert!(crt_covers(&m, 2 * b + lk + 4), "M below 2^(2B + log2 K + 4)");
        // a residue's sum of ND digit products: digits at most P 2^(WI - 1), weights below 2^24
        assert!((ND * P) as f64 * pow2(wi - 1 + 24) < pow2(53) - pow2(25));
        // the top digit of a scaled entry, below 2^(B - WI (ND - 1)), is at most 2^(WI - 1)
        assert!(b - wi * (ND as i32 - 1) < wi);
        // a slot's Q products of a residue and a limb, with the quotient's and the carry's terms
        assert!(Q as f64 * pow2(24 + wo) < pow2(52) * 1.2);
        // the kept digits start at 2^(B - 2) and reach above |X|
        assert!(wo * j0 == b - 2 && Self::J0 + 2 * NC <= NS);
        assert!(2 * b + lk < wo * (j0 + 2 * NC as i32) - 1);
        // the slots left out sum to at most 2^(B - 18), with |slot| < 2^52.2
        assert!(52.2 + (wo * (Self::S0 as i32 - 1)) as f64 + 0.01 < (b - 18) as f64);
        let pow = crate::lane32::pow_mod;
        let c: [u64; Q] = std::array::from_fn(|k| {
            let r = m
                .iter()
                .enumerate()
                .filter(|&(j, _)| j != k)
                .fold(1u64, |a, (_, &v)| a * (v % m[k]) % m[k]);
            pow(r, m[k] - 2, m[k])
        });
        let w = |k: usize, d: usize| pow(2, wi as u64 * d as u64, m[k]);
        Crt {
            m: m.map(|v| v as f64),
            minv: m.map(|v| 1.0 / v as f64),
            pa: std::array::from_fn(|k| std::array::from_fn(|d| balanced(w(k, d) * c[k] % m[k], m[k]))),
            pb: std::array::from_fn(|k| std::array::from_fn(|d| balanced(w(k, d), m[k]))),
            lim: std::array::from_fn(|k| limbs(m.iter().enumerate().filter(|&(j, _)| j != k).map(|(_, &v)| v), wo)),
            plim: limbs(m.iter().copied(), wo),
            cw: std::array::from_fn(|u| pow2(wo * (j0 + 2 * u as i32) - 2 * (b - 1))),
        }
    }

    /// the scaling of a row or column of largest leading part a (0: a zero row, scaled by 1)
    fn scale(a: f64) -> Scale {
        if a == 0.0 {
            return Scale {
                f1: 1.0,
                f2: 1.0,
                back: 1.0,
            };
        }
        let e = ilog2(a);
        let s = Self::B - 1 - e;
        Scale {
            f1: pow2(s / 2),
            f2: pow2(s - s / 2),
            back: pow2(e),
        }
    }

    /// The residues of 8 entries x (P parts per lane) scaled by f1 f2: the parts of x f1 f2 rounded to integers,
    /// summed as WI-bit digits, then reduced modulo each m_k with the digit weights p (`Crt::pa` or `Crt::pb`); `put(k,
    /// r)`.
    #[inline(always)]
    fn residues<S: Simd>(x: [V8<S>; P], f1: V8<S>, f2: V8<S>, p: &[[f64; ND]; Q], mut put: impl FnMut(usize, V8<S>)) {
        let c = Self::crt();
        let mut d = [V8::<S>::zero(); ND];
        for part in x {
            let mut y = part.mul(f1).mul(f2);
            for (j, dj) in d.iter_mut().enumerate().rev() {
                let w = Self::WI * j as i32;
                // y holds the bits below 2^(w + WI); the digit r takes those from 2^w up, exactly
                let r = round(y.mul(V8::splat(pow2(-w))));
                y = y.sub(r.mul(V8::splat(pow2(w))));
                *dj = dj.add(r);
            }
        }
        for k in 0..Q {
            // |d_j| <= P 2^(WI - 1) and |p| < 2^24: the ND products sum below 2^53 - 2^25 (`new_crt`)
            let s = d
                .iter()
                .zip(&p[k])
                .fold(V8::zero(), |s, (&dj, &pj)| madd(dj, V8::splat(pj), s));
            put(k, reduce(s, c.m[k], c.minv[k]));
        }
    }

    /// the length of an 8-row block's data (`residues_l`): its residues [k][h][lane], the leading parts' magnitudes
    /// [h][lane], then per lane the scale-back factor, the largest and the sum of those magnitudes
    pub(crate) const fn l_len(kk: usize) -> usize {
        (Q + 1) * kk * 8 + 24
    }

    /// the length of the residues in an 8-row block's data, which lead it (`l_len`)
    pub(crate) const fn lr_len(kk: usize) -> usize {
        Q * kk * 8
    }

    /// the length of a column's data (`residues_u`): its residues [k][h], the leading parts' magnitudes [h], then the
    /// scale-back factor, the largest and the sum of those magnitudes
    pub(crate) const fn u_len(kk: usize) -> usize {
        (Q + 1) * kk + 3
    }

    /// The first factor's data for one 8-row block (`l_len`): entry (row block lane, h) of L for h < kk is x(h), its
    /// residues taken times c_k.
    #[inline(always)]
    pub(crate) fn residues_l<S: Simd>(kk: usize, x: impl Fn(usize) -> [V8<S>; P], out: &mut [f64]) {
        debug_assert!(kk <= Self::KCRT && out.len() >= Self::l_len(kk));
        let (mut amax, mut asum) = (V8::<S>::zero(), V8::<S>::zero());
        for h in 0..kk {
            let a = x(h)[0].abs();
            a.store(&mut out[(Q * kk + h) * 8..(Q * kk + h + 1) * 8]);
            amax = amax.max(a);
            asum = asum.add(a);
        }
        let sc = amax.to_array().map(Self::scale);
        let f1 = V8::from_array(sc.map(|s| s.f1));
        let f2 = V8::from_array(sc.map(|s| s.f2));
        for h in 0..kk {
            Self::residues(x(h), f1, f2, &Self::crt().pa, |k, r| {
                let o = (k * kk + h) * 8;
                r.store(&mut out[o..o + 8]);
            });
        }
        let o = (Q + 1) * kk * 8;
        V8::<S>::from_array(sc.map(|s| s.back)).store(&mut out[o..o + 8]);
        amax.store(&mut out[o + 8..o + 16]);
        asum.store(&mut out[o + 16..o + 24]);
    }

    /// The second factor's data for one column (`u_len`): its entries x(b) on the 8-row blocks b < kk / 8 (kk a
    /// multiple of 8).
    #[inline(always)]
    pub(crate) fn residues_u<S: Simd>(kk: usize, x: impl Fn(usize) -> [V8<S>; P], out: &mut [f64]) {
        debug_assert!(kk <= Self::KCRT && kk.is_multiple_of(8) && out.len() >= Self::u_len(kk));
        for b in 0..kk / 8 {
            x(b)[0].abs().store(&mut out[Q * kk + 8 * b..Q * kk + 8 * b + 8]);
        }
        let a = &out[Q * kk..(Q + 1) * kk];
        let (amax, asum) = (
            a.iter().fold(0.0f64, |m, &v| m.max(v)),
            a.iter().fold(0.0f64, |m, &v| m + v),
        );
        let sc = Self::scale(amax);
        let (f1, f2) = (V8::splat(sc.f1), V8::splat(sc.f2));
        for b in 0..kk / 8 {
            Self::residues(x(b), f1, f2, &Self::crt().pb, |k, r| {
                let o = k * kk + 8 * b;
                r.store(&mut out[o..o + 8]);
            });
        }
        let o = (Q + 1) * kk;
        out[o..o + 3].copy_from_slice(&[sc.back, amax, asum]);
    }

    /// The products L U on one 8-row block and W columns, from the block's data ar (`residues_l`) and the columns'
    /// br[w] (`residues_u`), as the P parts of each column, and per column the lanes whose T_ij exceeds 2^10 S_ij,
    /// whose T_ij or product is not finite, or whose product is exactly zero with S_ij > 0 (every term lost to
    /// cancellation or to the scaling), which the caller forms in the format instead. drop_last: the CRT with the last
    /// residue zeroed (a control).
    #[inline(always)]
    pub(crate) fn products<S: Simd, const W: usize>(
        kk: usize,
        ar: &[f64],
        br: [&[f64]; W],
        drop_last: bool,
    ) -> ([[V8<S>; P]; W], [M8<S>; W]) {
        debug_assert!(kk <= KMAX);
        let c = Self::crt();
        let mut y = [[V8::<S>::zero(); Q]; W];
        for k in 0..Q {
            let mut acc = [V8::<S>::zero(); W];
            let a = &ar[k * kk * 8..(k + 1) * kk * 8];
            for h in 0..kk {
                let l = V8::load(&a[h * 8..h * 8 + 8]);
                for w in 0..W {
                    acc[w] = madd(l, V8::splat(br[w][k * kk + h]), acc[w]);
                }
            }
            for w in 0..W {
                y[w][k] = reduce(acc[w], c.m[k], c.minv[k]);
            }
        }
        Self::finish(kk, &ar[Q * kk * 8..], br, y, drop_last)
    }

    /// The products of the live 8-row blocks rb (data `residues_l` in ar, kq apart) and up to 8 columns j of cols
    /// (data `residues_u` in br, qk apart), each with its flags given to apply(j, rb, product, flag): by `products`,
    /// or, when sme and on NEON with SME (`crate::sme`), from its outer products of each block against all the
    /// columns, the same bits.
    #[allow(clippy::too_many_arguments)]
    #[inline(always)]
    pub(crate) fn trailing<S: Simd>(
        sme: bool,
        kk: usize,
        ar: &[f64],
        kq: usize,
        live: &[usize],
        br: &[f64],
        qk: usize,
        cols: &[usize],
        drop_last: bool,
        mut apply: impl FnMut(usize, usize, [V8<S>; P], M8<S>),
    ) {
        let col = |j: usize| &br[j * qk..(j + 1) * qk];
        if sme && S::NAME == "neon" && crate::sme::available() {
            let us: Vec<&[f64]> = cols.iter().map(|&j| col(j)).collect();
            let mut bt = vec![0.0f64; crate::sme::len::<Q>(kk)];
            Self::transpose_u(kk, &us, &mut bt);
            let mut sums = vec![0.0f64; Q * 64];
            for &rb in live {
                let arb = &ar[rb * kq..(rb + 1) * kq];
                crate::sme::sums::<Q>(kk, arb, &bt, &mut sums);
                let (groups, rest) = us.as_chunks::<4>();
                for (g, bs) in groups.iter().enumerate() {
                    let t = std::array::from_fn(|w| 4 * g + w);
                    let (p, f) = Self::products_from::<S, 4>(kk, arb, *bs, &sums, t, drop_last);
                    for w in 0..4 {
                        apply(cols[4 * g + w], rb, p[w], f[w]);
                    }
                }
                for (w, &b) in rest.iter().enumerate() {
                    let t = 4 * groups.len() + w;
                    let ([p], [f]) = Self::products_from::<S, 1>(kk, arb, [b], &sums, [t], drop_last);
                    apply(cols[t], rb, p, f);
                }
            }
            return;
        }
        for &rb in live {
            let arb = &ar[rb * kq..(rb + 1) * kq];
            let (groups, rest) = cols.as_chunks::<4>();
            for js in groups {
                let (p, f) = Self::products::<S, 4>(kk, arb, std::array::from_fn(|t| col(js[t])), drop_last);
                for (t, &j) in js.iter().enumerate() {
                    apply(j, rb, p[t], f[t]);
                }
            }
            for &j in rest {
                let ([p], [f]) = Self::products::<S, 1>(kk, arb, [col(j)], drop_last);
                apply(j, rb, p, f);
            }
        }
    }

    /// The residues of up to 8 columns' data br[t] (`residues_u`) in the layout of `crate::sme::sums`, [k][h][t],
    /// zero past the last column.
    fn transpose_u(kk: usize, br: &[&[f64]], out: &mut [f64]) {
        debug_assert!(br.len() <= 8 && out.len() >= Q * kk * 8);
        for k in 0..Q {
            for h in 0..kk {
                let o = (k * kk + h) * 8;
                for t in 0..8 {
                    out[o + t] = br.get(t).map_or(0.0, |b| b[k * kk + h]);
                }
            }
        }
    }

    /// `products` from its residue products' sums formed by `crate::sme::sums`, of the block ar against the columns
    /// in the layout of `transpose_u`, for the columns br[w] at places t[w] there: the same results, as the sums are
    /// the same integers.
    #[inline(always)]
    fn products_from<S: Simd, const W: usize>(
        kk: usize,
        ar: &[f64],
        br: [&[f64]; W],
        sums: &[f64],
        t: [usize; W],
        drop_last: bool,
    ) -> ([[V8<S>; P]; W], [M8<S>; W]) {
        debug_assert!(kk <= KMAX && sums.len() >= Q * 64);
        let c = Self::crt();
        let mut y = [[V8::<S>::zero(); Q]; W];
        for k in 0..Q {
            for w in 0..W {
                let o = (k * 8 + t[w]) * 8;
                y[w][k] = reduce(V8::load(&sums[o..o + 8]), c.m[k], c.minv[k]);
            }
        }
        Self::finish(kk, &ar[Q * kk * 8..], br, y, drop_last)
    }

    /// The residues of an 8-row block or of up to 8 columns for `products_sme`: x's residues in the layout [k][h][lane]
    /// over kk (`residues_l`, or `transpose_u` of the columns) copied chunk by chunk, KMAX of h at a time, each chunk
    /// in the layout of `crate::sme::sums`.
    fn chunked(kk: usize, x: &[f64], out: &mut [f64]) {
        debug_assert!(x.len() >= Q * kk * 8 && out.len() >= Q * kk * 8);
        for h0 in (0..kk).step_by(KMAX) {
            let n = KMAX.min(kk - h0);
            let o = &mut out[Q * h0 * 8..Q * (h0 + n) * 8];
            for k in 0..Q {
                o[k * n * 8..(k + 1) * n * 8].copy_from_slice(&x[(k * kk + h0) * 8..(k * kk + h0 + n) * 8]);
            }
        }
    }

    /// `products_long` of an 8-row block with up to 8 columns from SME's outer products (`crate::sme::sums`): ac and
    /// bc the residues of the block and of the columns, `chunked`; at the block's data past its residues; br the
    /// columns' data (`residues_u`); sums room for Q 64 values; apply(w, product, flag) per column. Each residue's sum
    /// goes as `products_long` forms it, reduced after every KMAX terms, a stretch's sum one call's, so the sums are the
    /// same integers and the products the same bits.
    #[allow(clippy::too_many_arguments)]
    #[inline(always)]
    fn products_sme<S: Simd>(
        kk: usize,
        ac: &[f64],
        at: &[f64],
        bc: &[f64],
        br: &[&[f64]],
        sums: &mut [f64],
        drop_last: bool,
        mut apply: impl FnMut(usize, [V8<S>; P], M8<S>),
    ) {
        debug_assert!(kk <= Self::KCRT && br.len() <= 8 && sums.len() >= Q * 64);
        let c = Self::crt();
        let mut acc = [[V8::<S>::zero(); Q]; 8];
        for h0 in (0..kk).step_by(KMAX) {
            let n = KMAX.min(kk - h0);
            let (a, b) = (&ac[Q * h0 * 8..Q * (h0 + n) * 8], &bc[Q * h0 * 8..Q * (h0 + n) * 8]);
            crate::sme::sums::<Q>(n, a, b, sums);
            for (t, ct) in acc.iter_mut().enumerate().take(br.len()) {
                for (k, v) in ct.iter_mut().enumerate() {
                    let o = (k * 8 + t) * 8;
                    let x = V8::load(&sums[o..o + 8]);
                    *v = if h0 == 0 {
                        x
                    } else {
                        reduce(*v, c.m[k], c.minv[k]).add(x)
                    };
                }
            }
        }
        let y: [[V8<S>; Q]; 8] = acc.map(|a| std::array::from_fn(|k| reduce(a[k], c.m[k], c.minv[k])));
        let (groups, rest) = br.as_chunks::<4>();
        for (g, bs) in groups.iter().enumerate() {
            let (p, f) = Self::finish::<S, 4>(kk, at, *bs, std::array::from_fn(|w| y[4 * g + w]), drop_last);
            for w in 0..4 {
                apply(4 * g + w, p[w], f[w]);
            }
        }
        for (w, &b) in rest.iter().enumerate() {
            let t = 4 * groups.len() + w;
            let ([p], [f]) = Self::finish::<S, 1>(kk, at, [b], [y[t]], drop_last);
            apply(t, p, f);
        }
    }

    /// The products of every 8-row block rb < nb against every column j of cols (data `residues_u`) for an inner
    /// dimension kk <= KCRT, each with its flags given to apply(j, rb, product, flag), as `trailing` for longer sums:
    /// a(rb, data) forms block rb's data (`residues_l`), once for all the columns. By `products_long`, or, when sme and
    /// on NEON with SME (`crate::sme`), by `products_sme` on the columns 8 at a time, the same bits.
    #[inline(always)]
    pub(crate) fn all_products<S: Simd>(
        sme: bool,
        kk: usize,
        nb: usize,
        mut a: impl FnMut(usize, &mut [f64]),
        cols: &[&[f64]],
        drop_last: bool,
        mut apply: impl FnMut(usize, usize, [V8<S>; P], M8<S>),
    ) {
        let (qr, len) = (Self::lr_len(kk), crate::sme::len::<Q>(kk));
        let mut o = vec![0.0f64; Self::l_len(kk)];
        if sme && S::NAME == "neon" && crate::sme::available() {
            let mut bt = vec![0.0f64; len];
            let mut bc = vec![0.0f64; cols.len().div_ceil(8) * len];
            for (c8, out) in cols.chunks(8).zip(bc.chunks_exact_mut(len)) {
                Self::transpose_u(kk, c8, &mut bt);
                Self::chunked(kk, &bt, out);
            }
            let (mut ac, mut sums) = (vec![0.0f64; len], vec![0.0f64; Q * 64]);
            for rb in 0..nb {
                a(rb, &mut o);
                Self::chunked(kk, &o[..qr], &mut ac);
                for (g, (c8, b)) in cols.chunks(8).zip(bc.chunks_exact(len)).enumerate() {
                    Self::products_sme::<S>(kk, &ac, &o[qr..], b, c8, &mut sums, drop_last, |t, p, f| {
                        apply(8 * g + t, rb, p, f)
                    });
                }
            }
            return;
        }
        let mut ar = vec![0.0f32; qr];
        for rb in 0..nb {
            a(rb, &mut o);
            for (x, &y) in ar.iter_mut().zip(&o[..qr]) {
                // a residue, below 2^24 in magnitude, exact in f32
                *x = y as f32;
            }
            let at = &o[qr..];
            let (groups, rest) = cols.as_chunks::<4>();
            for (g, bs) in groups.iter().enumerate() {
                let (p, f) = Self::products_long::<S, 4>(kk, &ar, at, *bs, drop_last);
                for w in 0..4 {
                    apply(4 * g + w, rb, p[w], f[w]);
                }
            }
            for (w, &b) in rest.iter().enumerate() {
                let ([p], [f]) = Self::products_long::<S, 1>(kk, &ar, at, [b], drop_last);
                apply(4 * groups.len() + w, rb, p, f);
            }
        }
    }

    /// `products` for an inner dimension kk <= KCRT: each residue's sum is reduced modulo m_k after every KMAX terms
    /// (a reduced sum, below 2^24, and KMAX products below (2^24 - 6)^2 stay below 2^53 - 2^25), so that kk <= KMAX
    /// gives `products`' bits. The block's residues ar come in f32 (below 2^24 in magnitude, so exact), at half the
    /// memory traffic, and the rest of its data in at. The moduli go G at a time (`sums`), so that their sums' chains
    /// overlap; every sum is an exact integer, so the order of the terms within a stretch of KMAX does not change it.
    #[inline(always)]
    pub(crate) fn products_long<S: Simd, const W: usize>(
        kk: usize,
        ar: &[f32],
        at: &[f64],
        br: [&[f64]; W],
        drop_last: bool,
    ) -> ([[V8<S>; P]; W], [M8<S>; W]) {
        debug_assert!(kk <= Self::KCRT);
        let mut y = [[V8::<S>::zero(); Q]; W];
        // 4 to 6 lane vectors of sums at once: Q is a multiple of 6 in every format
        match W {
            1 => Self::sums::<S, W, 6>(kk, ar, br, &mut y),
            2 => Self::sums::<S, W, 3>(kk, ar, br, &mut y),
            3 => Self::sums::<S, W, 2>(kk, ar, br, &mut y),
            _ => Self::sums::<S, W, 1>(kk, ar, br, &mut y),
        }
        Self::finish(kk, at, br, y, drop_last)
    }

    /// the residues y[w][k] of `products_long`, the moduli G at a time
    #[inline(always)]
    fn sums<S: Simd, const W: usize, const G: usize>(kk: usize, ar: &[f32], br: [&[f64]; W], y: &mut [[V8<S>; Q]; W]) {
        const { assert!(Q.is_multiple_of(G)) };
        let c = Self::crt();
        for k0 in (0..Q).step_by(G) {
            // every stretch of KMAX terms as slices of its own length, so that the loop over them checks no bounds
            let a: [&[[f32; 8]]; G] = std::array::from_fn(|g| &ar[(k0 + g) * kk * 8..].as_chunks::<8>().0[..kk]);
            let b: [[&[f64]; W]; G] = std::array::from_fn(|g| br.map(|v| &v[(k0 + g) * kk..][..kk]));
            let mut acc = [[V8::<S>::zero(); W]; G];
            for h0 in (0..kk).step_by(KMAX) {
                if h0 > 0 {
                    for (g, ag) in acc.iter_mut().enumerate() {
                        for v in ag.iter_mut() {
                            *v = reduce(*v, c.m[k0 + g], c.minv[k0 + g]);
                        }
                    }
                }
                let n = KMAX.min(kk - h0);
                let ac: [&[[f32; 8]]; G] = a.map(|v| &v[h0..h0 + n]);
                let bc: [[&[f64]; W]; G] = b.map(|v| v.map(|u| &u[h0..h0 + n]));
                for h in 0..n {
                    for g in 0..G {
                        let l = V8::load_f32(&ac[g][h]);
                        for w in 0..W {
                            acc[g][w] = madd(l, V8::splat(bc[g][w][h]), acc[g][w]);
                        }
                    }
                }
            }
            for g in 0..G {
                for w in 0..W {
                    y[w][k0 + g] = reduce(acc[g][w], c.m[k0 + g], c.minv[k0 + g]);
                }
            }
        }
    }

    /// The products from their residues y (`products`, `products_long`): S_ij, the flags and the CRT, from the
    /// block's data past its residues at and the columns' br.
    #[inline(always)]
    fn finish<S: Simd, const W: usize>(
        kk: usize,
        at: &[f64],
        br: [&[f64]; W],
        mut y: [[V8<S>; Q]; W],
        drop_last: bool,
    ) -> ([[V8<S>; P]; W], [M8<S>; W]) {
        if drop_last {
            for yw in y.iter_mut() {
                yw[Q - 1] = V8::zero();
            }
        }
        // S_ij in f64, products then sums in order (not fused), as every backend forms them
        let mut sij = [V8::<S>::zero(); W];
        let al = &at[..kk * 8];
        for h in 0..kk {
            let l = V8::load(&al[h * 8..h * 8 + 8]);
            for w in 0..W {
                sij[w] = sij[w].add(l.mul(V8::splat(br[w][Q * kk + h])));
            }
        }
        let o = kk * 8;
        let (rs, rmax, rsum) = (
            V8::load(&at[o..o + 8]),
            V8::load(&at[o + 8..o + 16]),
            V8::load(&at[o + 16..o + 24]),
        );
        let cu = |w: usize, i: usize| br[w][(Q + 1) * kk + i];
        let p = Self::join(&y, rs, std::array::from_fn(|w| cu(w, 0)));
        let inf = V8::<S>::splat(f64::INFINITY);
        // a loop, not array::from_fn, whose closure would compile out of line without the backend's features
        let mut flag = [V8::<S>::zero().ne(V8::zero()); W];
        for (w, f) in flag.iter_mut().enumerate() {
            let t = rmax.mul(V8::splat(cu(w, 2))).add(rsum.mul(V8::splat(cu(w, 1))));
            // kept where S LOSS >= T with T and the product finite: S LOSS and T can both overflow
            let kept = sij[w]
                .mul(V8::splat(LOSS))
                .ge(t)
                .and(inf.gt(t))
                .and(inf.gt(p[w][0].abs()));
            // a zero product of nonzero terms, which the ordered updates may leave nonzero
            let lost = p[w][0].eq(V8::zero()).and(sij[w].gt(V8::zero()));
            *f = kept.not().or(lost);
        }
        (p, flag)
    }

    /// X from its residues y_k = X c_k mod m_k, for W columns at once (interleaved, so that their chains of dependent
    /// operations overlap): X = sum_k y_k M / m_k - q M with M the moduli's product and q the nearest integer to sum_k
    /// y_k / m_k (|X| / M < 2^-4, so the estimate is exact). The slots j >= S0 are formed and carried into balanced
    /// WO-bit digits exactly; the digits from 2^(B - 2) up, paired, are a nonoverlapping expansion of NC parts, which
    /// the format's renormalization rounds. Left out are the slots below S0 and the digits below 2^(B - 2) (at most
    /// 2^(B - 3)), so X = 0 gives exactly 0; then the scale-back 2^(2 - 2B) rs cs, with rs cs applied in one product
    /// where it is a double (so that only the result rounds), else the larger of rs and cs first.
    #[inline(always)]
    fn join<S: Simd, const W: usize>(y: &[[V8<S>; Q]; W], rs: V8<S>, cs: [f64; W]) -> [[V8<S>; P]; W] {
        let c = Self::crt();
        let (radix, inv) = (pow2(Self::WO), pow2(-Self::WO));
        let z = V8::<S>::zero();
        let mut q = [z; W];
        for k in 0..Q {
            for w in 0..W {
                q[w] = y[w][k].mul(V8::splat(c.minv[k])).add(q[w]);
            }
        }
        let q = q.map(round);
        let mut carry = [z; W];
        let mut dig = [[z; W]; NS];
        for j in Self::S0..NS {
            // Q products below 2^(24 + WO) each, |q M_j| < Q 2^WO, |carry| <= 2^(53 - WO): every sum below 2^53
            let mut s = [z; W];
            for k in 0..Q {
                let l = V8::splat(c.lim[k][j]);
                for w in 0..W {
                    s[w] = madd(y[w][k], l, s[w]);
                }
            }
            for w in 0..W {
                let t = s[w].sub(q[w].mul(V8::splat(c.plim[j]))).add(carry[w]);
                carry[w] = round(t.mul(V8::splat(inv)));
                dig[j][w] = t.sub(carry[w].mul(V8::splat(radix)));
            }
        }
        // loops, not array::from_fn and map, whose closures would compile out of line without the backend's features
        let mut out = [[z; P]; W];
        for (w, ow) in out.iter_mut().enumerate() {
            // pair u: |pair| < 2^(2 WO - 0.9), a multiple of 2^(WO (J0 + 2u)) before scaling, so the pairs do not
            // overlap
            let mut pairs = [z; NC];
            for (i, v) in pairs.iter_mut().enumerate() {
                let (u, j) = (NC - 1 - i, Self::J0 + 2 * (NC - 1 - i));
                *v = dig[j + 1][w]
                    .mul(V8::splat(radix))
                    .add(dig[j][w])
                    .mul(V8::splat(c.cw[u]));
            }
            let x = Self::round(pairs);
            let cv = V8::splat(cs[w]);
            let rfirst = rs.ge(cv);
            let (big, small) = (rfirst.sel(rs, cv), rfirst.sel(cv, rs));
            // rs cs is exact where it is a double, normal or subnormal; x big alone can overflow where rs cs < 1 < big
            let rc = rs.mul(cv);
            let once = rc.ne(z).and(rc.ne(V8::splat(f64::INFINITY)));
            for (o, v) in ow.iter_mut().zip(x) {
                *o = once.sel(v.mul(rc), v.mul(big).mul(small));
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// the Q largest primes at most 2^25 - 17, as `new_crt` takes them
    fn moduli(q: usize) -> Vec<u64> {
        let mut x = (1u64 << 25) - 17;
        (0..q)
            .map(|_| {
                while !is_prime(x) {
                    x -= 2;
                }
                x -= 2;
                x + 2
            })
            .collect()
    }

    /// `crt_covers` is M >= 2^j by an exact comparison, for both formats' moduli at their bound (2B + 9 + 4) and at
    /// every j around M's size; Control: one modulus fewer misses quad-double's bound, which has under one bit to
    /// spare
    #[test]
    fn crt_covers_is_the_exact_comparison() {
        for (q, b) in [(18, 218), (36, 439)] {
            let m = moduli(q);
            let prod = m.iter().fold(BigU::from_u64(1), |p, &v| p.mul_small(v));
            assert!(crt_covers(&m, 2 * b + 13));
            for j in 0..(25 * q as i32 + 8) {
                let want = prod.cmp(&BigU::from_u64(1).shl(j as u64)) != std::cmp::Ordering::Less;
                assert_eq!(crt_covers(&m, j), want, "q {q} j {j}");
            }
        }
        assert!(!crt_covers(&moduli(17), 2 * 218 + 13));
    }
    use crate::dd::DD;
    use crate::od::{OdAcc, OD};
    use crate::qd::{QdAcc, QD};
    use crate::simd::Kernel;
    use std::marker::PhantomData;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn sym(&mut self) -> f64 {
            (self.next() >> 11) as f64 / (1u64 << 53) as f64 * 2.0 - 1.0
        }
    }

    /// a format's scalar for the tests
    trait Num<const P: usize>: Copy + std::ops::Sub<Output = Self> {
        const ZERO: Self;
        /// the parts as they are
        fn raw(x: [f64; P]) -> Self;
        fn parts(self) -> [f64; P];
        fn to_f64(self) -> f64;
        /// random parts, the leading one in [-2^e, 2^e]
        fn rand(r: &mut Rng, e: i32) -> Self;
        /// sum_h l_h u_h, error-free to well below the format's precision
        fn dot(l: &[Self], u: &[Self]) -> Self;
    }

    impl Num<2> for DD {
        const ZERO: DD = DD::ZERO;
        fn raw(x: [f64; 2]) -> DD {
            DD { hi: x[0], lo: x[1] }
        }
        fn parts(self) -> [f64; 2] {
            [self.hi, self.lo]
        }
        fn to_f64(self) -> f64 {
            self.hi
        }
        fn rand(r: &mut Rng, e: i32) -> DD {
            let (hi, lo) = crate::dd::two_sum(r.sym(), r.sym() * 1e-17);
            DD { hi, lo }.mul_pwr2(pow2(e))
        }
        fn dot(l: &[DD], u: &[DD]) -> DD {
            let q = l
                .iter()
                .zip(u)
                .fold(QdAcc::zero(), |a, (&x, &y)| a.add_prod(QD::from_dd(x), QD::from_dd(y)))
                .finish();
            DD { hi: q.x[0], lo: q.x[1] }
        }
    }

    impl Num<4> for QD {
        const ZERO: QD = QD::ZERO;
        fn raw(x: [f64; 4]) -> QD {
            QD { x }
        }
        fn parts(self) -> [f64; 4] {
            self.x
        }
        fn to_f64(self) -> f64 {
            QD::to_f64(self)
        }
        fn rand(r: &mut Rng, e: i32) -> QD {
            QD::new([r.sym(), r.sym() * 1e-17, r.sym() * 1e-34, r.sym() * 1e-51]).mul_pwr2(pow2(e))
        }
        fn dot(l: &[QD], u: &[QD]) -> QD {
            l.iter()
                .zip(u)
                .fold(QdAcc::zero(), |a, (&x, &y)| a.add_prod(x, y))
                .finish()
        }
    }

    impl Num<8> for OD {
        const ZERO: OD = OD::ZERO;
        fn raw(x: [f64; 8]) -> OD {
            OD { x }
        }
        fn parts(self) -> [f64; 8] {
            self.x
        }
        fn to_f64(self) -> f64 {
            OD::to_f64(self)
        }
        fn rand(r: &mut Rng, e: i32) -> OD {
            OD::new(std::array::from_fn(|q| r.sym() * 10f64.powi(-17 * q as i32))).mul_pwr2(pow2(e))
        }
        fn dot(l: &[OD], u: &[OD]) -> OD {
            l.iter()
                .zip(u)
                .fold(OdAcc::zero(), |a, (&x, &y)| a.add_prod(x, y))
                .finish()
        }
    }

    /// lane i of P parts
    fn lane<S: Simd, T: Num<P>, const P: usize>(p: [V8<S>; P], i: usize) -> T {
        T::raw(p.map(|v| v.to_array()[i]))
    }

    /// One random 16 x 32 by 32 x 5 product in the format of T: rows and columns at scales from 2^-964 to 2^700, each
    /// spanning 54 or 44 binades, a zero row and a zero column; every third row is 2^-60 smaller from h = 16 on and
    /// the odd columns 2^-60 smaller below h = 16, so that their products meet the large entries of one factor with
    /// the small ones of the other (T_ij / S_ij near 2^60). Returns the worst error over the unflagged entries with
    /// S_ij above 2^(B - 1018) (the error then lies above the subnormals) in units of S_ij and of T_ij, and the number
    /// of flagged entries; checks that the flags are those of T_ij > 2^10 S_ij formed in scalar f64, and that zero
    /// products come out exactly zero.
    #[derive(Clone)]
    struct Worst<T, const P: usize, const Q: usize, const ND: usize, const NS: usize, const NC: usize> {
        seed: u64,
        drop_last: bool,
        t: PhantomData<T>,
    }

    impl<T: Num<P>, const P: usize, const Q: usize, const ND: usize, const NS: usize, const NC: usize> Kernel
        for Worst<T, P, Q, ND, NS, NC>
    where
        Fmt<P, Q, ND, NS, NC>: Params<P, Q, ND, NS, NC>,
    {
        type Output = (f64, f64, usize);
        fn run<S: Simd>(self) -> (f64, f64, usize) {
            let mut r = Rng(self.seed);
            let (m, kk, n) = (16usize, KMAX, 5usize);
            let rowe: Vec<i32> = (0..m).map(|i| [0, -40, 300, -850, 7][i % 5]).collect();
            let cole = [3, -100, 0, 700, -20];
            let l: Vec<Vec<T>> = (0..m)
                .map(|i| {
                    (0..kk)
                        .map(|h| {
                            let split = if i % 3 == 0 && h >= 16 { 60 } else { 0 };
                            if i == 6 {
                                T::ZERO
                            } else {
                                T::rand(&mut r, rowe[i] - (h % 7) as i32 * 9 - split)
                            }
                        })
                        .collect()
                })
                .collect();
            let u: Vec<Vec<T>> = (0..n)
                .map(|j| {
                    (0..kk)
                        .map(|h| {
                            let split = if j % 2 == 1 && h < 16 { 60 } else { 0 };
                            if j == 2 {
                                T::ZERO
                            } else {
                                T::rand(&mut r, cole[j] - (h % 5) as i32 * 11 - split)
                            }
                        })
                        .collect()
                })
                .collect();
            let mut br = vec![vec![0.0; Fmt::<P, Q, ND, NS, NC>::u_len(kk)]; n];
            for j in 0..n {
                let xu = |b: usize| -> [V8<S>; P] {
                    std::array::from_fn(|q| V8::from_array(std::array::from_fn(|i| u[j][b * 8 + i].parts()[q])))
                };
                Fmt::<P, Q, ND, NS, NC>::residues_u::<S>(kk, xu, &mut br[j]);
            }
            let smin = pow2(<Fmt<P, Q, ND, NS, NC>>::B - 1018);
            let (mut ws, mut wt, mut flagged) = (0.0f64, 0.0f64, 0);
            for rb in 0..m / 8 {
                let mut ar = vec![0.0; Fmt::<P, Q, ND, NS, NC>::l_len(kk)];
                let x = |h: usize| -> [V8<S>; P] {
                    std::array::from_fn(|q| V8::from_array(std::array::from_fn(|i| l[rb * 8 + i][h].parts()[q])))
                };
                Fmt::<P, Q, ND, NS, NC>::residues_l::<S>(kk, x, &mut ar);
                let (p, flag) = Fmt::<P, Q, ND, NS, NC>::products::<S, 5>(
                    kk,
                    &ar,
                    std::array::from_fn(|j| &br[j][..]),
                    self.drop_last,
                );
                for j in 0..n {
                    for i in 0..8 {
                        let row = rb * 8 + i;
                        let exact = T::dot(&l[row], &u[j]);
                        let la: Vec<f64> = (0..kk).map(|h| l[row][h].parts()[0].abs()).collect();
                        let ua: Vec<f64> = (0..kk).map(|h| u[j][h].parts()[0].abs()).collect();
                        let sij = (0..kk).fold(0.0, |a, h| a + la[h] * ua[h]);
                        let (rmax, rsum) = (
                            la.iter().fold(0.0f64, |a, &v| a.max(v)),
                            la.iter().fold(0.0, |a, &v| a + v),
                        );
                        let (cmax, csum) = (
                            ua.iter().fold(0.0f64, |a, &v| a.max(v)),
                            ua.iter().fold(0.0, |a, &v| a + v),
                        );
                        let tij = rmax * csum + rsum * cmax;
                        let f = flag[j].bits() >> i & 1 == 1;
                        // kept where S LOSS >= T holds with T and the product finite, so a NaN in either is flagged
                        let pl: T = lane(p[j], i);
                        let kept = sij * LOSS >= tij && tij < f64::INFINITY && pl.parts()[0].abs() < f64::INFINITY;
                        assert_eq!(f, !kept, "row {row} column {j}");
                        if f {
                            flagged += 1;
                            continue;
                        }
                        let e = (pl - exact).to_f64().abs();
                        assert!(e.is_finite(), "row {row} column {j}: {e}");
                        if tij == 0.0 {
                            assert_eq!(e, 0.0);
                        } else if sij > smin {
                            ws = ws.max(e / sij);
                            wt = wt.max(e / tij);
                        }
                    }
                }
            }
            (ws, wt, flagged)
        }
    }

    /// `Worst` over three seeds on every backend: the unflagged entries err by less than `bound` S_ij, and some but
    /// not most entries are flagged. Control: the CRT with its last residue zeroed errs by far more.
    fn within_bound<T: Num<P>, const P: usize, const Q: usize, const ND: usize, const NS: usize, const NC: usize>(
        bound: f64,
    ) where
        Fmt<P, Q, ND, NS, NC>: Params<P, Q, ND, NS, NC>,
    {
        let worst = |seed, drop_last| Worst::<T, P, Q, ND, NS, NC> {
            seed,
            drop_last,
            t: PhantomData,
        };
        for seed in 1..4 {
            for (name, (ws, wt, f)) in crate::simd::for_each_available(worst(seed, false)) {
                println!(
                    "{name}: worst error {:.1} bits below S_ij, {:.1} below T_ij; {f} of 80 entries flagged",
                    -ws.log2(),
                    -wt.log2()
                );
                assert!(ws < bound, "{name}: {ws:e}");
                assert!(f > 0 && f < 40, "{name}: {f}");
            }
        }
        let (ws, _, _) = crate::simd::dispatch(worst(1, true));
        println!("control: worst error {ws:.2e} S_ij");
        assert!(ws > 1.0, "{ws:e}");
    }

    /// On every backend the unflagged entries err by less than 2^-205 S_ij (and about 2^-214 T_ij); the flags are
    /// those of T_ij > 2^10 S_ij. Control: the CRT with its last residue zeroed errs by far more.
    #[test]
    fn product_is_within_its_bound() {
        within_bound::<QD, 4, 18, 10, 19, 5>(pow2(-205));
    }

    /// The double-double products: the unflagged entries err by less than 2^-104 S_ij against the quad-double sums cut
    /// to two parts, the roundings to double-double (`crate::dot` checks the products against the exact sums); the
    /// flags are those of T_ij > 2^10 S_ij. Control as above.
    #[test]
    fn dd_product_is_within_its_bound() {
        within_bound::<DD, 2, 18, 8, 20, 5>(pow2(-104));
    }

    /// The octo-double products: the unflagged entries err by less than 2^-423 S_ij, most of it the rounding to the
    /// format (`od_rounding_reaches_its_bound`). Control as above.
    #[test]
    fn od_product_is_within_its_bound() {
        within_bound::<OD, 8, 36, 20, 40, 10>(pow2(-423));
    }

    /// The rounding to octo-double alone reaches 2^-424 S_ij on an unflagged entry: l = (1/2 x 9) and u = (2^-53h,
    /// h = 0..8) give (1/2) sum_h 2^-53h, nine bits 53 apart, of which the eight parts keep the first eight on every
    /// backend. The error, 2^-425 against S_ij = 1/2 to within 2^-53, is below 2^-423 S_ij. Control: it exceeds
    /// (P + 1/2) 2^(10-B) S_ij = 2^-425.9 S_ij, the bound before the rounding.
    #[test]
    fn od_rounding_reaches_its_bound() {
        let one = One::<OD, 8, 36, 20, 40, 10> {
            l: vec![0.5; 9],
            u: (0..9).map(|h| pow2(-53 * h)).collect(),
            t: PhantomData,
        };
        let want: [f64; 8] = std::array::from_fn(|q| 0.5 * pow2(-53 * q as i32));
        for (name, (p, f)) in crate::simd::for_each_available(one) {
            let x = p.parts();
            assert!(!f && x == want, "{name}: {x:?} {f}");
            // the ninth bit plus what the parts miss of the first eight
            let err = 0.5 * pow2(-424) + (0..8).map(|q| want[q] - x[q]).sum::<f64>();
            let s = 0.5;
            assert!(err < pow2(-423) * s, "{name}: {err:e}");
            assert!(err > 8.5 * pow2(-429) * s, "{name}: {err:e}");
        }
    }

    /// The product of one row l and one column u (padded with zeros to KMAX), the same row on every lane: lane 0's
    /// product and flag.
    #[derive(Clone)]
    struct One<T, const P: usize, const Q: usize, const ND: usize, const NS: usize, const NC: usize> {
        l: Vec<f64>,
        u: Vec<f64>,
        t: PhantomData<T>,
    }

    impl<T: Num<P>, const P: usize, const Q: usize, const ND: usize, const NS: usize, const NC: usize> Kernel
        for One<T, P, Q, ND, NS, NC>
    where
        Fmt<P, Q, ND, NS, NC>: Params<P, Q, ND, NS, NC>,
    {
        type Output = (T, bool);
        fn run<S: Simd>(self) -> (T, bool) {
            let kk = KMAX;
            let at = |v: &[f64], h: usize| v.get(h).copied().unwrap_or(0.0);
            let part = |v: f64| -> [V8<S>; P] { std::array::from_fn(|q| V8::splat(if q == 0 { v } else { 0.0 })) };
            let mut ar = vec![0.0; Fmt::<P, Q, ND, NS, NC>::l_len(kk)];
            let mut br = vec![0.0; Fmt::<P, Q, ND, NS, NC>::u_len(kk)];
            Fmt::<P, Q, ND, NS, NC>::residues_l::<S>(kk, |h| part(at(&self.l, h)), &mut ar);
            let xu = |b: usize| -> [V8<S>; P] {
                std::array::from_fn(|q| {
                    V8::from_array(std::array::from_fn(
                        |i| if q == 0 { at(&self.u, b * 8 + i) } else { 0.0 },
                    ))
                })
            };
            Fmt::<P, Q, ND, NS, NC>::residues_u::<S>(kk, xu, &mut br);
            let ([p], [f]) = Fmt::<P, Q, ND, NS, NC>::products::<S, 1>(kk, &ar, [&br[..]], false);
            (lane(p, 0), f.bits() & 1 == 1)
        }
    }

    /// Near the overflow threshold in the format of T: l = (3/8, 3/8) and u = (3 2^1021, 3 2^1021) give 9 2^1019,
    /// kept, though the scaled sum 4.5 times the larger scale 2^1022 overflows (control: that order gives inf); and
    /// l = (2^1023, 2^-13 x 31) against u = (0, 2^1023 x 31), whose 2^-13 entries the row scale rounds to zero, is
    /// flagged because T overflows (control: its product is 0, not 31 2^1010, and S LOSS >= T holds as inf >= inf).
    fn overflow<T: Num<P>, const P: usize, const Q: usize, const ND: usize, const NS: usize, const NC: usize>()
    where
        Fmt<P, Q, ND, NS, NC>: Params<P, Q, ND, NS, NC>,
    {
        let big = One::<T, P, Q, ND, NS, NC> {
            l: vec![0.375; 2],
            u: vec![3.0 * pow2(1021); 2],
            t: PhantomData,
        };
        let lost = One::<T, P, Q, ND, NS, NC> {
            l: [pow2(1023)].into_iter().chain([pow2(-13); 31]).collect(),
            u: [0.0].into_iter().chain([pow2(1023); 31]).collect(),
            t: PhantomData,
        };
        let want = 9.0 * pow2(1019);
        let exact = |x: f64| x == want;
        for (name, (p, f)) in crate::simd::for_each_available(big) {
            let x = p.parts();
            assert!(
                !f && exact(x[0]) && x[1..].iter().all(|&v| v == 0.0),
                "{name}: {x:?} {f}"
            );
            // the scaled sum times 2^1022 then 2^-2, rs = 2^-2 and cs = 2^1022
            let naive = x[0] / pow2(1020) * pow2(1022) * pow2(-2);
            assert!(!exact(naive), "{name}: {naive}");
        }
        for (name, (p, f)) in crate::simd::for_each_available(lost) {
            assert!(f, "{name}: {:?}", p.parts());
            assert_eq!(p.parts()[0], 0.0, "{name}");
        }
        let (s, t) = (
            31.0 * pow2(1010),
            pow2(1023) * (31.0 * pow2(1023)) + (pow2(1023) + 31.0 * pow2(-13)) * pow2(1023),
        );
        assert!(s.is_finite() && s * LOSS >= t, "{s} {t}");
    }

    #[test]
    fn overflowing_scales_and_bounds() {
        overflow::<DD, 2, 18, 8, 20, 5>();
        overflow::<QD, 4, 18, 10, 19, 5>();
        overflow::<OD, 8, 36, 20, 40, 10>();
    }
}
