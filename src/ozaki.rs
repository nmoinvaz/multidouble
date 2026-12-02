//! Products of quad-double matrices by Ozaki scheme II in f64 (K. Ozaki, Y. Uchino, T. Imamura, Ozaki Scheme II: A
//! GEMM-oriented emulation of floating-point matrix multiplication using an integer modular technique, Int. J. High
//! Perform. Comput. Appl., 2026, doi:10.1177/10943420261467787), for the trailing update of the blocked quad-double LU
//! ([`crate::linalg::QDLu`]).
//!
//! Each row of the first factor L (m x K) and each column of the second U (K x n) is scaled by a power of two, so that
//! its largest entry lies in [2^(B-1), 2^B), and each part of each scaled entry is rounded to an integer: L' and U',
//! integers of at most 2^B + 2. Their product X = L' U' is formed exactly from residues modulo Q primes m_k below 2^25:
//! the residue matrices are multiplied in f64, and K <= 32 products of balanced residues (at most 2^24) sum to at most
//! 2^53, so every sum is exact. The CRT joins the Q residues of each entry into X itself, as 24-bit digits, which are
//! rounded to quad-double and scaled back. Every step is integer arithmetic in f64 except the rounding of the parts and
//! that last rounding, so every backend gives the same bits.
//!
//! An entry of the product L U then errs by at most 2^(2-B) T_ij, T_ij = max_h |l_ih| sum_h |u_hj| + max_h |u_hj|
//! sum_h |l_ih|, from the rounding of the parts, plus a rounding of X to quad-double; the LU's own updates in
//! quad-double err by about K 2^-209 S_ij, S_ij = sum_h |l_ih u_hj|. T_ij can exceed S_ij by any factor: in a row of
//! L whose entries span many binades, the small ones keep few bits, and they matter where they meet the large entries
//! of U. So each entry also gets S_ij in f64 (from the leading parts, a product of K terms), and the entries with
//! T_ij > 2^10 S_ij are flagged for the caller to form in quad-double; the others err by at most about 2^-206 S_ij,
//! as the quad-double updates do. That check uses products and sums in a fixed order, so it too is the same on every
//! backend.
use crate::qv::{renorm5, QV};
use crate::simd::Simd;
use crate::v8::{M8, V8};
use std::sync::OnceLock;

/// largest inner dimension: 32 (2^24)^2 = 2^53
pub(crate) const KMAX: usize = 32;
/// moduli
pub(crate) const Q: usize = 18;
/// a scaled entry's largest magnitude lies in [2^(B-1), 2^B)
const B: i32 = 218;
/// 24-bit digits of a scaled entry, weights 2^0 .. 2^216
const ND: usize = 10;
/// 24-bit slots of the CRT sum, weights 2^0 .. 2^432
const NS: usize = 19;
/// the lowest slot formed: those below sum to at most 2^196.2
const S0: usize = 7;
/// 2^24
const R24: f64 = 16_777_216.0;
/// 1.5 2^52: x + RND - RND rounds x to the nearest integer (ties to even) for |x| <= 2^51
const RND: f64 = 6_755_399_441_055_744.0;
/// the largest T_ij / S_ij formed by residues: 2^(2 - B) T_ij <= 2^-206 S_ij
const LOSS: f64 = 1024.0;

/// The moduli and the constants of the residues and of the CRT.
struct Crt {
    m: [f64; Q],
    minv: [f64; Q],
    /// 2^(24 d) c_k mod m_k, balanced, with c_k = (P / m_k)^-1 mod m_k: the first factor's digit weights
    pa: [[f64; ND]; Q],
    /// 2^(24 d) mod m_k, balanced: the second factor's
    pb: [[f64; ND]; Q],
    /// P / m_k in 24-bit limbs, P the product of the moduli
    lim: [[f64; NS]; Q],
    /// P in 24-bit limbs
    plim: [f64; NS],
    /// 2^(216 + 48 u - 2 (B - 1)): the weight of the digit pair u (digits 9 + 2u, 10 + 2u) scaled back by both
    /// factors' 2^(1 - B)
    cw: [f64; 5],
}

fn is_prime(x: u64) -> bool {
    x >= 2 && (2..).take_while(|d| d * d <= x).all(|d| !x.is_multiple_of(d))
}

/// the product of the given moduli in 24-bit limbs
fn limbs(m: impl Iterator<Item = u64>) -> [f64; NS] {
    let mut l = vec![1u64];
    for v in m {
        let mut carry = 0u64;
        for x in l.iter_mut() {
            let t = *x * v + carry;
            *x = t & 0xff_ffff;
            carry = t >> 24;
        }
        while carry > 0 {
            l.push(carry & 0xff_ffff);
            carry >>= 24;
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

fn crt() -> &'static Crt {
    static C: OnceLock<Crt> = OnceLock::new();
    C.get_or_init(|| {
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
        let bits: f64 = m.iter().map(|&v| (v as f64).log2()).sum();
        // |X| <= K (2^B + 2)^2, and X / P below 2^-4 leaves the quotient estimate of `join` exact
        assert!(bits >= (2 * B) as f64 + (KMAX as f64).log2() + 4.0, "{bits}");
        let pow = crate::lane32::pow_mod;
        let c: [u64; Q] = std::array::from_fn(|k| {
            let r = m
                .iter()
                .enumerate()
                .filter(|&(j, _)| j != k)
                .fold(1u64, |a, (_, &v)| a * (v % m[k]) % m[k]);
            pow(r, m[k] - 2, m[k])
        });
        let w = |k: usize, d: usize| pow(2, 24 * d as u64, m[k]);
        Crt {
            m: m.map(|v| v as f64),
            minv: m.map(|v| 1.0 / v as f64),
            pa: std::array::from_fn(|k| std::array::from_fn(|d| balanced(w(k, d) * c[k] % m[k], m[k]))),
            pb: std::array::from_fn(|k| std::array::from_fn(|d| balanced(w(k, d), m[k]))),
            lim: std::array::from_fn(|k| limbs(m.iter().enumerate().filter(|&(j, _)| j != k).map(|(_, &v)| v))),
            plim: limbs(m.iter().copied()),
            cw: std::array::from_fn(|u| 2f64.powi(216 + 48 * u as i32 - 2 * (B - 1))),
        }
    })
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

/// e with 2^e <= a < 2^(e + 1), for a > 0 (non-finite a gives 1023)
pub(crate) fn ilog2(a: f64) -> i32 {
    let b = a.to_bits();
    match ((b >> 52) & 0x7ff) as i32 {
        0 => 63 - (b & ((1 << 52) - 1)).leading_zeros() as i32 - 1074,
        0x7ff => 1023,
        ex => ex - 1023,
    }
}

/// 2^e, -1074 <= e <= 1023
pub(crate) fn pow2(e: i32) -> f64 {
    if e >= -1022 {
        f64::from_bits(((e + 1023) as u64) << 52)
    } else {
        f64::from_bits(1u64 << (e + 1074))
    }
}

/// The scaling of a row or column whose largest magnitude is 2^e times [1, 2): factors f1 f2 = 2^(B - 1 - e), each a
/// normal f64, and 2^e, which scales the product back.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Scale {
    pub f1: f64,
    pub f2: f64,
    pub back: f64,
}

impl Scale {
    /// for a row or column of largest leading part a (0: a zero row, scaled by 1)
    pub fn of(a: f64) -> Scale {
        if a == 0.0 {
            return Scale {
                f1: 1.0,
                f2: 1.0,
                back: 1.0,
            };
        }
        let e = ilog2(a);
        let s = B - 1 - e;
        Scale {
            f1: pow2(s / 2),
            f2: pow2(s - s / 2),
            back: pow2(e),
        }
    }
}

/// The residues of 8 entries x (four parts per lane) scaled by f1 f2: the parts of x f1 f2 rounded to integers, summed
/// as 24-bit digits, then reduced modulo each m_k with the digit weights p (`Crt::pa` or `Crt::pb`); `put(k, r)`.
#[inline(always)]
fn residues<S: Simd>(x: [V8<S>; 4], f1: V8<S>, f2: V8<S>, p: &[[f64; ND]; Q], mut put: impl FnMut(usize, V8<S>)) {
    let c = crt();
    let mut d = [V8::<S>::zero(); ND];
    for part in x {
        let mut y = part.mul(f1).mul(f2);
        for (j, dj) in d.iter_mut().enumerate().rev() {
            let w = (24 * j) as i32;
            // y holds the bits below 2^(24 j + 24); the digit r takes those from 2^(24 j) up, exactly
            let r = round(y.mul(V8::splat(pow2(-w))));
            y = y.sub(r.mul(V8::splat(pow2(w))));
            *dj = dj.add(r);
        }
    }
    for k in 0..Q {
        // |d_j| <= 2^25 and |p| < 2^24: ten products sum below 2^52.4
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

/// the length of a column's data (`residues_u`): its residues [k][h], the leading parts' magnitudes [h], then the
/// scale-back factor, the largest and the sum of those magnitudes
pub(crate) const fn u_len(kk: usize) -> usize {
    (Q + 1) * kk + 3
}

/// The first factor's data for one 8-row block (`l_len`): entry (row block lane, h) of L for h < kk is x(h), its
/// residues taken times c_k.
#[inline(always)]
pub(crate) fn residues_l<S: Simd>(kk: usize, x: impl Fn(usize) -> [V8<S>; 4], out: &mut [f64]) {
    debug_assert!(kk <= KMAX && out.len() >= l_len(kk));
    let (mut amax, mut asum) = (V8::<S>::zero(), V8::<S>::zero());
    for h in 0..kk {
        let a = x(h)[0].abs();
        a.store(&mut out[(Q * kk + h) * 8..(Q * kk + h + 1) * 8]);
        amax = amax.max(a);
        asum = asum.add(a);
    }
    let sc = amax.to_array().map(Scale::of);
    let f1 = V8::from_array(sc.map(|s| s.f1));
    let f2 = V8::from_array(sc.map(|s| s.f2));
    for h in 0..kk {
        residues(x(h), f1, f2, &crt().pa, |k, r| {
            let o = (k * kk + h) * 8;
            r.store(&mut out[o..o + 8]);
        });
    }
    let o = (Q + 1) * kk * 8;
    V8::<S>::from_array(sc.map(|s| s.back)).store(&mut out[o..o + 8]);
    amax.store(&mut out[o + 8..o + 16]);
    asum.store(&mut out[o + 16..o + 24]);
}

/// The second factor's data for one column (`u_len`): its entries x(b) on the 8-row blocks b < kk / 8 (kk a multiple
/// of 8).
#[inline(always)]
pub(crate) fn residues_u<S: Simd>(kk: usize, x: impl Fn(usize) -> [V8<S>; 4], out: &mut [f64]) {
    debug_assert!(kk <= KMAX && kk.is_multiple_of(8) && out.len() >= u_len(kk));
    for b in 0..kk / 8 {
        x(b)[0].abs().store(&mut out[Q * kk + 8 * b..Q * kk + 8 * b + 8]);
    }
    let a = &out[Q * kk..(Q + 1) * kk];
    let (amax, asum) = (
        a.iter().fold(0.0f64, |m, &v| m.max(v)),
        a.iter().fold(0.0f64, |m, &v| m + v),
    );
    let sc = Scale::of(amax);
    let (f1, f2) = (V8::splat(sc.f1), V8::splat(sc.f2));
    for b in 0..kk / 8 {
        residues(x(b), f1, f2, &crt().pb, |k, r| {
            let o = k * kk + 8 * b;
            r.store(&mut out[o..o + 8]);
        });
    }
    let o = (Q + 1) * kk;
    out[o..o + 3].copy_from_slice(&[sc.back, amax, asum]);
}

/// The products L U on one 8-row block and W columns, from the block's data ar (`residues_l`) and the columns' br[w]
/// (`residues_u`), and per column the lanes whose T_ij exceeds 2^10 S_ij, or whose T_ij or product is not finite,
/// which the caller forms in quad-double instead. drop_last: the CRT with the last residue zeroed (a control).
#[inline(always)]
pub(crate) fn products<S: Simd, const W: usize>(
    kk: usize,
    ar: &[f64],
    br: [&[f64]; W],
    drop_last: bool,
) -> ([QV<S>; W], [M8<S>; W]) {
    let c = crt();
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
    if drop_last {
        for yw in y.iter_mut() {
            yw[Q - 1] = V8::zero();
        }
    }
    // S_ij in f64, products then sums in order (not fused), as every backend forms them
    let mut sij = [V8::<S>::zero(); W];
    let al = &ar[Q * kk * 8..(Q + 1) * kk * 8];
    for h in 0..kk {
        let l = V8::load(&al[h * 8..h * 8 + 8]);
        for w in 0..W {
            sij[w] = sij[w].add(l.mul(V8::splat(br[w][Q * kk + h])));
        }
    }
    let o = (Q + 1) * kk * 8;
    let (rs, rmax, rsum) = (
        V8::load(&ar[o..o + 8]),
        V8::load(&ar[o + 8..o + 16]),
        V8::load(&ar[o + 16..o + 24]),
    );
    let cu = |w: usize, i: usize| br[w][(Q + 1) * kk + i];
    let p = join(&y, rs, std::array::from_fn(|w| cu(w, 0)));
    let inf = V8::<S>::splat(f64::INFINITY);
    let flag = std::array::from_fn(|w| {
        let t = rmax.mul(V8::splat(cu(w, 2))).add(rsum.mul(V8::splat(cu(w, 1))));
        // kept where S LOSS >= T with T and the product finite: S LOSS and T can both overflow
        let kept = sij[w]
            .mul(V8::splat(LOSS))
            .ge(t)
            .and(inf.gt(t))
            .and(inf.gt(p[w].c[0].abs()));
        kept.not()
    });
    (p, flag)
}

/// X from its residues y_k = X c_k mod m_k, for W columns at once (interleaved, so that their chains of dependent
/// operations overlap). X = sum_j s_j 2^(24 j) with s_j = sum_k y_k (P / m_k)_j - q P_j, q the nearest integer to
/// sum_k y_k / m_k (|X| / P < 2^-4, so the estimate is exact). The slots j >= 7 are formed and carried into balanced
/// 24-bit digits exactly; the digits from 2^216 up, paired, are a nonoverlapping expansion of five parts, which QD's
/// renormalization rounds to a quad-double. Left out are the slots below 2^168 (at most 2^196.2) and the digits below
/// 2^216 (at most 2^215), so X = 0 gives exactly 0; then the scale-back 2^(2 - 2B) rs cs, with rs cs applied in one
/// product where it is a double (so that only the result rounds), else the larger of rs and cs first.
#[inline(always)]
fn join<S: Simd, const W: usize>(y: &[[V8<S>; Q]; W], rs: V8<S>, cs: [f64; W]) -> [QV<S>; W] {
    let c = crt();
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
    for j in S0..NS {
        // eighteen products below 2^48 each, |q P_j| < 10 2^24, |carry| <= 2^29.1: every sum below 2^52.3
        let mut s = [z; W];
        for k in 0..Q {
            let l = V8::splat(c.lim[k][j]);
            for w in 0..W {
                s[w] = madd(y[w][k], l, s[w]);
            }
        }
        for w in 0..W {
            let t = s[w].sub(q[w].mul(V8::splat(c.plim[j]))).add(carry[w]);
            carry[w] = round(t.mul(V8::splat(1.0 / R24)));
            dig[j][w] = t.sub(carry[w].mul(V8::splat(R24)));
        }
    }
    std::array::from_fn(|w| {
        // pair u: |pair| < 2^47.1, a multiple of 2^(216 + 48 u) before scaling, so the pairs do not overlap
        let pair = |u: usize| {
            dig[10 + 2 * u][w]
                .mul(V8::splat(R24))
                .add(dig[9 + 2 * u][w])
                .mul(V8::splat(c.cw[u]))
        };
        let x = renorm5(pair(4), pair(3), pair(2), pair(1), pair(0));
        let cv = V8::splat(cs[w]);
        let rfirst = rs.ge(cv);
        let (big, small) = (rfirst.sel(rs, cv), rfirst.sel(cv, rs));
        // rs cs is exact where it is a double, normal or subnormal; x big alone can overflow where rs cs < 1 < big
        let rc = rs.mul(cv);
        let once = rc.ne(z).and(rc.ne(V8::splat(f64::INFINITY)));
        QV {
            c: x.map(|v| once.sel(v.mul(rc), v.mul(big).mul(small))),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::qd::{QdAcc, QD};
    use crate::simd::Kernel;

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

    fn rand_qd(r: &mut Rng, e: i32) -> QD {
        QD::new(r.sym(), r.sym() * 1e-17, r.sym() * 1e-34, r.sym() * 1e-51).mul_pwr2(pow2(e))
    }

    /// One random 16 x 32 by 32 x 5 product: rows and columns at scales from 2^-964 to 2^700, each spanning 54 or 44
    /// binades, a zero row and a zero column; every third row is 2^-60 smaller from h = 16 on and the odd columns
    /// 2^-60 smaller below h = 16, so that their products meet the large entries of one factor with the small ones of
    /// the other (T_ij / S_ij near 2^60). Returns the worst error over the unflagged entries in units of S_ij and
    /// of T_ij, and the number of flagged entries; checks that the flags are those of T_ij > 2^10 S_ij formed in
    /// scalar f64, and that zero products come out exactly zero.
    #[derive(Clone)]
    struct Worst {
        seed: u64,
        drop_last: bool,
    }

    impl Kernel for Worst {
        type Output = (f64, f64, usize);
        fn run<S: Simd>(self) -> (f64, f64, usize) {
            let mut r = Rng(self.seed);
            let (m, kk, n) = (16usize, KMAX, 5usize);
            let rowe: Vec<i32> = (0..m).map(|i| [0, -40, 300, -850, 7][i % 5]).collect();
            let cole = [3, -100, 0, 700, -20];
            let l: Vec<Vec<QD>> = (0..m)
                .map(|i| {
                    (0..kk)
                        .map(|h| {
                            let split = if i % 3 == 0 && h >= 16 { 60 } else { 0 };
                            if i == 6 {
                                QD::ZERO
                            } else {
                                rand_qd(&mut r, rowe[i] - (h % 7) as i32 * 9 - split)
                            }
                        })
                        .collect()
                })
                .collect();
            let u: Vec<Vec<QD>> = (0..n)
                .map(|j| {
                    (0..kk)
                        .map(|h| {
                            let split = if j % 2 == 1 && h < 16 { 60 } else { 0 };
                            if j == 2 {
                                QD::ZERO
                            } else {
                                rand_qd(&mut r, cole[j] - (h % 5) as i32 * 11 - split)
                            }
                        })
                        .collect()
                })
                .collect();
            let mut br = vec![vec![0.0; u_len(kk)]; n];
            for j in 0..n {
                let xu = |b: usize| -> [V8<S>; 4] {
                    std::array::from_fn(|q| V8::from_array(std::array::from_fn(|i| u[j][b * 8 + i].x[q])))
                };
                residues_u::<S>(kk, xu, &mut br[j]);
            }
            let (mut ws, mut wt, mut flagged) = (0.0f64, 0.0f64, 0);
            for rb in 0..m / 8 {
                let mut ar = vec![0.0; l_len(kk)];
                let x = |h: usize| -> [V8<S>; 4] {
                    std::array::from_fn(|q| V8::from_array(std::array::from_fn(|i| l[rb * 8 + i][h].x[q])))
                };
                residues_l::<S>(kk, x, &mut ar);
                let (p, flag) = products::<S, 5>(kk, &ar, std::array::from_fn(|j| &br[j][..]), self.drop_last);
                for j in 0..n {
                    for i in 0..8 {
                        let row = rb * 8 + i;
                        let exact = (0..kk)
                            .fold(QdAcc::zero(), |a, h| a.add_prod(l[row][h], u[j][h]))
                            .finish();
                        let la: Vec<f64> = (0..kk).map(|h| l[row][h].x[0].abs()).collect();
                        let ua: Vec<f64> = (0..kk).map(|h| u[j][h].x[0].abs()).collect();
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
                        let pl = p[j].lane(i);
                        let kept = sij * LOSS >= tij && tij < f64::INFINITY && pl.x[0].abs() < f64::INFINITY;
                        assert_eq!(f, !kept, "row {row} column {j}");
                        if f {
                            flagged += 1;
                            continue;
                        }
                        let e = (pl - exact).to_f64().abs();
                        assert!(e.is_finite(), "row {row} column {j}: {e}");
                        if tij == 0.0 {
                            assert_eq!(e, 0.0);
                        } else if sij > 2f64.powi(-800) {
                            ws = ws.max(e / sij);
                            wt = wt.max(e / tij);
                        }
                    }
                }
            }
            (ws, wt, flagged)
        }
    }

    /// On every backend the unflagged entries err by less than 2^-205 S_ij (and about 2^-214 T_ij); the flags are
    /// those of T_ij > 2^10 S_ij. Control: the CRT with its last residue zeroed errs by far more.
    #[test]
    fn product_is_within_its_bound() {
        for seed in 1..4 {
            for (name, (ws, wt, f)) in crate::simd::for_each_available(Worst { seed, drop_last: false }) {
                println!(
                    "{name}: worst error {:.1} bits below S_ij, {:.1} below T_ij; {f} of 80 entries flagged",
                    -ws.log2(),
                    -wt.log2()
                );
                assert!(ws < 2f64.powi(-205), "{name}: {ws:e}");
                assert!(f > 0 && f < 40, "{name}: {f}");
            }
        }
        let (ws, _, _) = crate::simd::dispatch(Worst {
            seed: 1,
            drop_last: true,
        });
        println!("control: worst error {ws:.2e} S_ij");
        assert!(ws > 1.0, "{ws:e}");
    }

    /// The product of one row l and one column u (padded with zeros to KMAX), the same row on every lane: lane 0's
    /// product and flag.
    #[derive(Clone)]
    struct One {
        l: Vec<f64>,
        u: Vec<f64>,
    }

    impl Kernel for One {
        type Output = (QD, bool);
        fn run<S: Simd>(self) -> (QD, bool) {
            let kk = KMAX;
            let at = |v: &[f64], h: usize| v.get(h).copied().unwrap_or(0.0);
            let mut ar = vec![0.0; l_len(kk)];
            let mut br = vec![0.0; u_len(kk)];
            let zero = V8::<S>::zero();
            residues_l::<S>(kk, |h| [V8::splat(at(&self.l, h)), zero, zero, zero], &mut ar);
            let xu = |b: usize| {
                [
                    V8::from_array(std::array::from_fn(|i| at(&self.u, b * 8 + i))),
                    zero,
                    zero,
                    zero,
                ]
            };
            residues_u::<S>(kk, xu, &mut br);
            let ([p], [f]) = products::<S, 1>(kk, &ar, [&br[..]], false);
            (p.lane(0), f.bits() & 1 == 1)
        }
    }

    /// Near the overflow threshold: l = (3/8, 3/8) and u = (3 2^1021, 3 2^1021) give 9 2^1019, kept, though the
    /// scaled sum 4.5 times the larger scale 2^1022 overflows (control: that order gives inf); and l = (2^1023, 2^-13
    /// x 31) against u = (0, 2^1023 x 31), whose 2^-13 entries the row scale rounds to zero, is flagged because T
    /// overflows (control: its product is 0, not 31 2^1010, and S LOSS >= T holds as inf >= inf).
    #[test]
    fn overflowing_scales_and_bounds() {
        let big = One {
            l: vec![0.375; 2],
            u: vec![3.0 * pow2(1021); 2],
        };
        let lost = One {
            l: [pow2(1023)].into_iter().chain([pow2(-13); 31]).collect(),
            u: [0.0].into_iter().chain([pow2(1023); 31]).collect(),
        };
        let want = 9.0 * pow2(1019);
        let exact = |x: f64| x == want;
        for (name, (p, f)) in crate::simd::for_each_available(big.clone()) {
            assert!(!f && exact(p.x[0]) && p.x[1..] == [0.0; 3], "{name}: {p:?} {f}");
            // the scaled sum times 2^1022 then 2^-2, rs = 2^-2 and cs = 2^1022
            let naive = p.x[0] / pow2(1020) * pow2(1022) * pow2(-2);
            assert!(!exact(naive), "{name}: {naive}");
        }
        for (name, (p, f)) in crate::simd::for_each_available(lost.clone()) {
            assert!(f, "{name}: {p:?}");
            assert_eq!(p.x[0], 0.0, "{name}");
        }
        let (s, t) = (
            31.0 * pow2(1010),
            pow2(1023) * (31.0 * pow2(1023)) + (pow2(1023) + 31.0 * pow2(-13)) * pow2(1023),
        );
        assert!(s.is_finite() && s * LOSS >= t, "{s} {t}");
    }
}
