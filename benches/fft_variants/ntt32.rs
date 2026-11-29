//! NTT with two 32-bit primes and Garner's CRT. Rows are 8 lanes of u32, one digit sequence per slab (no pairing of two
//! real sequences as in the float FFT), values plain in [0, p), twiddles in Montgomery form (R = 2^32), so a
//! butterfly's product is one `redc` of a 32 x 32 -> 64 multiply. The weights are the sums of digit products per
//! frequency, accumulated lazily as the sums of the products' high and low 32 bits (p > 2^31 leaves no room to add two
//! products), reduced once per weight.
#![allow(dead_code)]

use crate::common::*;
use multidouble::native::V8;
use std::sync::OnceLock;

type R = [u32; 8];

/// the primes (2-adic orders 30 and 28, both > 17) and a generator of each group
pub const PRIMES: [u32; 3] = [3221225473, 3489660929, 4293918721];

#[derive(Clone, Copy, Debug)]
pub struct Prime {
    pub p: u32,
    /// p^-1 mod 2^32
    pub pinv: u32,
    /// 2^64 mod p
    pub r2: u32,
    pub g: u32,
}

fn pow_mod(mut a: u64, mut e: u64, p: u64) -> u64 {
    let mut r = 1u64;
    a %= p;
    while e > 0 {
        if e & 1 == 1 {
            r = r * a % p;
        }
        a = a * a % p;
        e >>= 1;
    }
    r
}

impl Prime {
    pub fn new(p: u32) -> Prime {
        // p prime
        let mut d = 2u64;
        while d * d <= p as u64 {
            assert!(p as u64 % d != 0, "{p} is not prime");
            d += 1;
        }
        let mut inv = p;
        for _ in 0..5 {
            inv = inv.wrapping_mul(2u32.wrapping_sub(p.wrapping_mul(inv)));
        }
        assert_eq!(p.wrapping_mul(inv), 1);
        // a generator: g^((p - 1) / q) != 1 for each prime q | p - 1
        let mut qs = Vec::new();
        let mut m = p as u64 - 1;
        let mut f = 2u64;
        while f * f <= m {
            if m % f == 0 {
                qs.push(f);
                while m % f == 0 {
                    m /= f;
                }
            }
            f += 1;
        }
        if m > 1 {
            qs.push(m);
        }
        let g = (2u64..)
            .find(|&g| qs.iter().all(|&q| pow_mod(g, (p as u64 - 1) / q, p as u64) != 1))
            .unwrap() as u32;
        Prime {
            p,
            pinv: inv,
            r2: ((1u128 << 64) % p as u128) as u32,
            g,
        }
    }
}

/// t 2^-32 mod p for t < p 2^32, in [0, p)
#[inline(always)]
fn redc(t: u64, p: u32, pinv: u32) -> u32 {
    let m = (t as u32).wrapping_mul(pinv);
    let mp = (m as u64) * (p as u64);
    let (r, borrow) = ((t >> 32) as u32).overflowing_sub((mp >> 32) as u32);
    if borrow {
        r.wrapping_add(p)
    } else {
        r
    }
}

/// A Montgomery constant: w 2^32 mod p and w 2^32 p^-1 mod 2^32, so the low half of a product's reduction multiplier
/// is one 32-bit product a (w pinv).
pub type Mw = [u32; 2];

pub fn mont(w: u64, pr: &Prime) -> Mw {
    let wm = ((w << 32) % pr.p as u64) as u32;
    [wm, wm.wrapping_mul(pr.pinv)]
}

/// the modulus of a sum of products and the Montgomery constant of 2^16
#[derive(Clone, Copy)]
pub struct Dot {
    pub p: u32,
    pub pinv: u32,
    pub c16: Mw,
}

impl Dot {
    pub fn new(pr: &Prime) -> Dot {
        Dot {
            p: pr.p,
            pinv: pr.pinv,
            c16: mont(1 << 16, pr),
        }
    }
}

/// Garner's CRT of two primes p0 < p1: constants of the centered integer x0 + p0 ((x1 - x0) / p0 mod p1)
#[derive(Clone, Copy)]
pub struct Crt2 {
    pub p0: u32,
    pub p1: u32,
    /// p0^-1 mod p1, Montgomery
    pub inv01: Mw,
    pub m: u64,
    /// the first residue above the centered range: (m + 1) / 2
    pub half: u64,
}

impl Crt2 {
    pub fn new(pr: &[Prime]) -> Crt2 {
        let (p0, p1) = (pr[0], pr[1]);
        assert!(p0.p < p1.p);
        let m = p0.p as u64 * p1.p as u64;
        Crt2 {
            p0: p0.p,
            p1: p1.p,
            inv01: mont(pow_mod(p0.p as u64 % p1.p as u64, p1.p as u64 - 2, p1.p as u64), &p1),
            m,
            half: m / 2 + 1,
        }
    }
}

/// The row operations on 8 lanes of u32 residues in [0, p): the portable form, which the compiler may vectorize, and
/// NEON and AVX2 forms (the latter when the build enables avx2).
#[cfg(not(any(target_arch = "aarch64", all(target_arch = "x86_64", target_feature = "avx2"))))]
pub mod lane {
    use super::{Crt2, Dot, Mw, R};

    #[inline(always)]
    pub fn mulw(a: &R, w: Mw, p: u32) -> R {
        std::array::from_fn(|l| {
            let t = a[l] as u64 * w[0] as u64;
            let m = a[l].wrapping_mul(w[1]);
            let (r, borrow) = ((t >> 32) as u32).overflowing_sub(((m as u64 * p as u64) >> 32) as u32);
            if borrow {
                r.wrapping_add(p)
            } else {
                r
            }
        })
    }

    #[inline(always)]
    pub fn add(a: &R, b: &R, p: u32) -> R {
        std::array::from_fn(|l| {
            let (s, c) = a[l].overflowing_add(b[l]);
            if c || s >= p {
                s.wrapping_sub(p)
            } else {
                s
            }
        })
    }

    #[inline(always)]
    pub fn sub(a: &R, b: &R, p: u32) -> R {
        std::array::from_fn(|l| {
            let (d, c) = a[l].overflowing_sub(b[l]);
            if c {
                d.wrapping_add(p)
            } else {
                d
            }
        })
    }

    /// sum_(r = lo..=hi) x[r] y[q - r] 2^-32 mod p, with y split into 16-bit halves (yl + 2^16 yh), so the sums of
    /// products stay under p 2^32
    #[inline(always)]
    pub fn dot(x: &[R], yl: &[R], yh: &[R], lo: usize, hi: usize, q: usize, k: &Dot) -> R {
        let (p, pinv, c16) = (k.p, k.pinv, k.c16);
        let (mut a, mut b) = ([0u64; 8], [0u64; 8]);
        for r in lo..=hi {
            let (xv, l, h) = (&x[r], &yl[q - r], &yh[q - r]);
            for ln in 0..8 {
                a[ln] += xv[ln] as u64 * l[ln] as u64;
                b[ln] += xv[ln] as u64 * h[ln] as u64;
            }
        }
        let ra: R = std::array::from_fn(|l| super::redc(a[l], p, pinv));
        let rb: R = std::array::from_fn(|l| super::redc(b[l], p, pinv));
        add(&ra, &mulw(&rb, c16, p), p)
    }

    /// the centered integer of the residues (x0 mod p0, x1 mod p1) by Garner's formula
    #[inline(always)]
    pub fn crt2(x0: &R, x1: &R, c: &Crt2) -> [i64; 8] {
        let v1 = mulw(&sub(x1, x0, c.p1), c.inv01, c.p1);
        std::array::from_fn(|l| {
            let s = x0[l] as u64 + v1[l] as u64 * c.p0 as u64;
            (if s >= c.half { s.wrapping_sub(c.m) } else { s }) as i64
        })
    }
}

#[cfg(target_arch = "aarch64")]
pub mod lane {
    use super::{Crt2, Dot, Mw, R};
    use core::arch::aarch64::*;

    #[inline(always)]
    unsafe fn mul4(a: uint32x4_t, w: uint32x4_t, wq: uint32x4_t, p: uint32x4_t) -> uint32x4_t {
        let tl = vmull_u32(vget_low_u32(a), vget_low_u32(w));
        let th = vmull_high_u32(a, w);
        let hi = vuzp2q_u32(vreinterpretq_u32_u64(tl), vreinterpretq_u32_u64(th));
        let m = vmulq_u32(a, wq);
        let ml = vmull_u32(vget_low_u32(m), vget_low_u32(p));
        let mh = vmull_high_u32(m, p);
        let mhi = vuzp2q_u32(vreinterpretq_u32_u64(ml), vreinterpretq_u32_u64(mh));
        vaddq_u32(vsubq_u32(hi, mhi), vandq_u32(vcltq_u32(hi, mhi), p))
    }

    #[inline(always)]
    unsafe fn sub4(a: uint32x4_t, b: uint32x4_t, p: uint32x4_t) -> uint32x4_t {
        vaddq_u32(vsubq_u32(a, b), vandq_u32(vcltq_u32(a, b), p))
    }

    #[inline(always)]
    unsafe fn add4(a: uint32x4_t, b: uint32x4_t, p: uint32x4_t) -> uint32x4_t {
        // a + b mod p = a - (p - b) mod p
        sub4(a, vsubq_u32(p, b), p)
    }

    #[inline(always)]
    unsafe fn ld(a: &R) -> (uint32x4_t, uint32x4_t) {
        (vld1q_u32(a.as_ptr()), vld1q_u32(a.as_ptr().add(4)))
    }

    #[inline(always)]
    unsafe fn st(x: uint32x4_t, y: uint32x4_t) -> R {
        let mut r = [0u32; 8];
        vst1q_u32(r.as_mut_ptr(), x);
        vst1q_u32(r.as_mut_ptr().add(4), y);
        r
    }

    #[inline(always)]
    pub fn mulw(a: &R, w: Mw, p: u32) -> R {
        unsafe {
            let (x, y) = ld(a);
            let (wv, wq, pv) = (vdupq_n_u32(w[0]), vdupq_n_u32(w[1]), vdupq_n_u32(p));
            st(mul4(x, wv, wq, pv), mul4(y, wv, wq, pv))
        }
    }

    #[inline(always)]
    pub fn add(a: &R, b: &R, p: u32) -> R {
        unsafe {
            let ((x, y), (u, v), pv) = (ld(a), ld(b), vdupq_n_u32(p));
            st(add4(x, u, pv), add4(y, v, pv))
        }
    }

    #[inline(always)]
    pub fn sub(a: &R, b: &R, p: u32) -> R {
        unsafe {
            let ((x, y), (u, v), pv) = (ld(a), ld(b), vdupq_n_u32(p));
            st(sub4(x, u, pv), sub4(y, v, pv))
        }
    }

    /// a 64-bit sum's t 2^-32 mod p, t < p 2^32, two lanes
    #[inline(always)]
    unsafe fn redc2(t: uint64x2_t, p: uint32x2_t, pinv: uint32x2_t) -> uint32x2_t {
        let hi = vshrn_n_u64::<32>(t);
        let m = vmul_u32(vmovn_u64(t), pinv);
        let mhi = vshrn_n_u64::<32>(vmull_u32(m, p));
        vadd_u32(vsub_u32(hi, mhi), vand_u32(vclt_u32(hi, mhi), p))
    }

    /// sum_(r = lo..=hi) x[r] y[q - r] 2^-32 mod p, with y split into 16-bit halves (yl + 2^16 yh), so the sums of
    /// products stay under p 2^32
    #[inline(always)]
    pub fn dot(x: &[R], yl: &[R], yh: &[R], lo: usize, hi: usize, q: usize, k: &Dot) -> R {
        let (p, pinv, c16) = (k.p, k.pinv, k.c16);
        unsafe {
            let z = vdupq_n_u64(0);
            let (mut a0, mut a1, mut a2, mut a3, mut b0, mut b1, mut b2, mut b3) = (z, z, z, z, z, z, z, z);
            for r in lo..=hi {
                let (x0, x1) = ld(&x[r]);
                let (l0, l1) = ld(&yl[q - r]);
                let (h0, h1) = ld(&yh[q - r]);
                a0 = vmlal_u32(a0, vget_low_u32(x0), vget_low_u32(l0));
                a1 = vmlal_high_u32(a1, x0, l0);
                a2 = vmlal_u32(a2, vget_low_u32(x1), vget_low_u32(l1));
                a3 = vmlal_high_u32(a3, x1, l1);
                b0 = vmlal_u32(b0, vget_low_u32(x0), vget_low_u32(h0));
                b1 = vmlal_high_u32(b1, x0, h0);
                b2 = vmlal_u32(b2, vget_low_u32(x1), vget_low_u32(h1));
                b3 = vmlal_high_u32(b3, x1, h1);
            }
            let (pd, qd, pq) = (vdup_n_u32(p), vdup_n_u32(pinv), vdupq_n_u32(p));
            let (wv, wq) = (vdupq_n_u32(c16[0]), vdupq_n_u32(c16[1]));
            let ra0 = vcombine_u32(redc2(a0, pd, qd), redc2(a1, pd, qd));
            let ra1 = vcombine_u32(redc2(a2, pd, qd), redc2(a3, pd, qd));
            let rb0 = vcombine_u32(redc2(b0, pd, qd), redc2(b1, pd, qd));
            let rb1 = vcombine_u32(redc2(b2, pd, qd), redc2(b3, pd, qd));
            st(
                add4(ra0, mul4(rb0, wv, wq, pq), pq),
                add4(ra1, mul4(rb1, wv, wq, pq), pq),
            )
        }
    }

    #[inline(always)]
    unsafe fn crt4(x0: uint32x4_t, x1: uint32x4_t, c: &Crt2) -> (uint64x2_t, uint64x2_t) {
        let p1 = vdupq_n_u32(c.p1);
        let v1 = mul4(sub4(x1, x0, p1), vdupq_n_u32(c.inv01[0]), vdupq_n_u32(c.inv01[1]), p1);
        let p0 = vdupq_n_u32(c.p0);
        let (half, m) = (vdupq_n_u64(c.half), vdupq_n_u64(c.m));
        let a = vaddw_u32(vmull_u32(vget_low_u32(v1), vget_low_u32(p0)), vget_low_u32(x0));
        let b = vaddw_high_u32(vmull_high_u32(v1, p0), x0);
        (
            vsubq_u64(a, vandq_u64(vcgeq_u64(a, half), m)),
            vsubq_u64(b, vandq_u64(vcgeq_u64(b, half), m)),
        )
    }

    /// the centered integer of the residues (x0 mod p0, x1 mod p1) by Garner's formula
    #[inline(always)]
    pub fn crt2(x0: &R, x1: &R, c: &Crt2) -> [i64; 8] {
        unsafe {
            let ((a0, a1), (b0, b1)) = (ld(x0), ld(x1));
            let (r0, r1) = crt4(a0, b0, c);
            let (r2, r3) = crt4(a1, b1, c);
            let mut out = [0i64; 8];
            let o = out.as_mut_ptr() as *mut u64;
            vst1q_u64(o, r0);
            vst1q_u64(o.add(2), r1);
            vst1q_u64(o.add(4), r2);
            vst1q_u64(o.add(6), r3);
            out
        }
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
pub mod lane {
    use super::{Crt2, Dot, Mw, R};
    use core::arch::x86_64::*;

    #[inline(always)]
    unsafe fn mul8(a: __m256i, w: __m256i, wq: __m256i, p: __m256i) -> __m256i {
        let te = _mm256_mul_epu32(a, w);
        let to = _mm256_mul_epu32(_mm256_srli_epi64(a, 32), w);
        let hi = _mm256_blend_epi32(_mm256_srli_epi64(te, 32), to, 0xAA);
        let m = _mm256_mullo_epi32(a, wq);
        let me = _mm256_mul_epu32(m, p);
        let mo = _mm256_mul_epu32(_mm256_srli_epi64(m, 32), p);
        let mhi = _mm256_blend_epi32(_mm256_srli_epi64(me, 32), mo, 0xAA);
        sub8(hi, mhi, p)
    }

    #[inline(always)]
    unsafe fn sub8(a: __m256i, b: __m256i, p: __m256i) -> __m256i {
        let ge = _mm256_cmpeq_epi32(_mm256_max_epu32(a, b), a);
        _mm256_add_epi32(_mm256_sub_epi32(a, b), _mm256_andnot_si256(ge, p))
    }

    #[inline(always)]
    unsafe fn ld(a: &R) -> __m256i {
        _mm256_loadu_si256(a.as_ptr() as *const __m256i)
    }

    #[inline(always)]
    unsafe fn st(x: __m256i) -> R {
        let mut r = [0u32; 8];
        _mm256_storeu_si256(r.as_mut_ptr() as *mut __m256i, x);
        r
    }

    #[inline(always)]
    pub fn mulw(a: &R, w: Mw, p: u32) -> R {
        unsafe {
            st(mul8(
                ld(a),
                _mm256_set1_epi32(w[0] as i32),
                _mm256_set1_epi32(w[1] as i32),
                _mm256_set1_epi32(p as i32),
            ))
        }
    }

    #[inline(always)]
    pub fn add(a: &R, b: &R, p: u32) -> R {
        unsafe {
            let pv = _mm256_set1_epi32(p as i32);
            st(sub8(ld(a), _mm256_sub_epi32(pv, ld(b)), pv))
        }
    }

    #[inline(always)]
    pub fn sub(a: &R, b: &R, p: u32) -> R {
        unsafe { st(sub8(ld(a), ld(b), _mm256_set1_epi32(p as i32))) }
    }

    /// a 64-bit sum's t 2^-32 mod p, t < p 2^32, in the low half of each of 4 lanes
    #[inline(always)]
    unsafe fn redc4(t: __m256i, p: __m256i, pinv: __m256i) -> __m256i {
        let m = _mm256_mul_epu32(t, pinv);
        let mhi = _mm256_srli_epi64(_mm256_mul_epu32(m, p), 32);
        sub8(_mm256_srli_epi64(t, 32), mhi, p)
    }

    /// sum_(r = lo..=hi) x[r] y[q - r] 2^-32 mod p, with y split into 16-bit halves (yl + 2^16 yh), so the sums of
    /// products stay under p 2^32
    #[inline(always)]
    pub fn dot(x: &[R], yl: &[R], yh: &[R], lo: usize, hi: usize, q: usize, k: &Dot) -> R {
        let (p, pinv, c16) = (k.p, k.pinv, k.c16);
        unsafe {
            let z = _mm256_setzero_si256();
            let (mut ae, mut ao, mut be, mut bo) = (z, z, z, z);
            for r in lo..=hi {
                let (xv, l, h) = (ld(&x[r]), ld(&yl[q - r]), ld(&yh[q - r]));
                let (xo, lo_, ho) = (
                    _mm256_shuffle_epi32::<0xF5>(xv),
                    _mm256_shuffle_epi32::<0xF5>(l),
                    _mm256_shuffle_epi32::<0xF5>(h),
                );
                ae = _mm256_add_epi64(ae, _mm256_mul_epu32(xv, l));
                ao = _mm256_add_epi64(ao, _mm256_mul_epu32(xo, lo_));
                be = _mm256_add_epi64(be, _mm256_mul_epu32(xv, h));
                bo = _mm256_add_epi64(bo, _mm256_mul_epu32(xo, ho));
            }
            let (pv, qv) = (_mm256_set1_epi32(p as i32), _mm256_set1_epi32(pinv as i32));
            let join = |e: __m256i, o: __m256i| {
                _mm256_blend_epi32(redc4(e, pv, qv), _mm256_slli_epi64(redc4(o, pv, qv), 32), 0xAA)
            };
            let (ra, rb) = (join(ae, ao), join(be, bo));
            let (wv, wq) = (_mm256_set1_epi32(c16[0] as i32), _mm256_set1_epi32(c16[1] as i32));
            let prod = mul8(rb, wv, wq, pv);
            st(sub8(ra, _mm256_sub_epi32(pv, prod), pv))
        }
    }

    /// the centered integer of the residues (x0 mod p0, x1 mod p1) by Garner's formula
    #[inline(always)]
    pub fn crt2(x0: &R, x1: &R, c: &Crt2) -> [i64; 8] {
        unsafe {
            let (a, b) = (ld(x0), ld(x1));
            let p1 = _mm256_set1_epi32(c.p1 as i32);
            let v1 = mul8(
                sub8(b, a, p1),
                _mm256_set1_epi32(c.inv01[0] as i32),
                _mm256_set1_epi32(c.inv01[1] as i32),
                p1,
            );
            let p0 = _mm256_set1_epi32(c.p0 as i32);
            let (m, bias) = (_mm256_set1_epi64x(c.m as i64), _mm256_set1_epi64x(i64::MIN));
            let half = _mm256_xor_si256(_mm256_set1_epi64x(c.half as i64), bias);
            let mask = _mm256_set1_epi64x(0xFFFF_FFFF);
            let centered = |s: __m256i| {
                // unsigned s >= half
                let ge = _mm256_cmpgt_epi64(_mm256_xor_si256(s, bias), _mm256_sub_epi64(half, _mm256_set1_epi64x(1)));
                _mm256_sub_epi64(s, _mm256_and_si256(ge, m))
            };
            let e = _mm256_add_epi64(_mm256_mul_epu32(v1, p0), _mm256_and_si256(a, mask));
            let o = _mm256_add_epi64(
                _mm256_mul_epu32(_mm256_shuffle_epi32::<0xF5>(v1), p0),
                _mm256_srli_epi64(a, 32),
            );
            let (e, o) = (centered(e), centered(o));
            let (lo, hi) = (_mm256_unpacklo_epi64(e, o), _mm256_unpackhi_epi64(e, o));
            let mut out = [0i64; 8];
            let q = out.as_mut_ptr() as *mut __m256i;
            _mm256_storeu_si256(q, _mm256_permute2x128_si256::<0x20>(lo, hi));
            _mm256_storeu_si256(q.add(1), _mm256_permute2x128_si256::<0x31>(lo, hi));
            out
        }
    }
}

use lane::{add, mulw, sub};

/// the twiddles w^k, k < L/2, in Montgomery form, of a primitive L-th root w, and of its inverse
pub struct Tw {
    pub f: Vec<Mw>,
    pub i: Vec<Mw>,
}

pub fn twiddles(pi: usize, m: usize) -> &'static Tw {
    static T: [[OnceLock<Tw>; 24]; 3] = [const { [const { OnceLock::new() }; 24] }; 3];
    T[pi][m].get_or_init(|| {
        let pr = Prime::new(PRIMES[pi]);
        let (p, l) = (pr.p as u64, 1u64 << m);
        let w = pow_mod(pr.g as u64, (p - 1) / l, p);
        let wi = pow_mod(w, l - 1, p);
        let table = |w: u64| -> Vec<Mw> {
            let mut v = Vec::with_capacity(l as usize / 2);
            let mut x = 1u64;
            for _ in 0..l / 2 {
                v.push(mont(x, &pr));
                x = x * w % p;
            }
            v
        };
        Tw {
            f: table(w),
            i: table(wi),
        }
    })
}

/// one forward butterfly stage of half-width h over rows lo..hi of each group's first half
#[inline(always)]
fn dif_stage(x: &mut [R], tw: &[Mw], p: u32, h: usize) {
    let step = x.len() / (2 * h);
    for g in x.chunks_exact_mut(2 * h) {
        let (lo, hi) = g.split_at_mut(h);
        for (k, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
            let (u, v) = (*a, *b);
            *a = add(&u, &v, p);
            *b = mulw(&sub(&u, &v, p), tw[k * step], p);
        }
    }
}

/// forward DIF NTT of one slab of L rows (rows nz.. zero on input), output in bit-reversed order
pub fn ntt_dif(x: &mut [R], tw: &[Mw], pr: &Prime, nz: usize) {
    let p = pr.p;
    let l = x.len();
    // the first stage: b = a w where the partner row is zero, nothing where both are
    let h = l / 2;
    let (lo, hi) = x.split_at_mut(h);
    for (k, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
        if k + h >= nz {
            if k < nz {
                *b = mulw(a, tw[k], p);
            }
        } else {
            let (u, v) = (*a, *b);
            *a = add(&u, &v, p);
            *b = mulw(&sub(&u, &v, p), tw[k], p);
        }
    }
    let mut h = l / 4;
    while h >= 1 {
        dif_stage(x, tw, p, h);
        h /= 2;
    }
}

/// inverse DIT NTT (unnormalized) of one slab, bit-reversed rows to natural rows
pub fn ntt_dit(x: &mut [R], twi: &[Mw], pr: &Prime) {
    let p = pr.p;
    let l = x.len();
    let mut h = 1;
    while h < l {
        let step = l / (2 * h);
        for g in (0..l).step_by(2 * h) {
            let (lo, hi) = x[g..g + 2 * h].split_at_mut(h);
            for (k, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
                let t = mulw(b, twi[k * step], p);
                let u = *a;
                *a = add(&u, &t, p);
                *b = sub(&u, &t, p);
            }
        }
        h *= 2;
    }
}

/// a block's digits [i t + r] as t slabs of len signed rows, the part the primes share
fn split(dig: &[V8], len: usize, t: usize, ds: &mut Vec<[i32; 8]>) {
    ds.clear();
    ds.resize(t * len, [0; 8]);
    for i in 0..len {
        for r in 0..t {
            let a = dig[i * t + r].to_array();
            // the digits are integers below 2^31: adding 1.5 2^52 leaves them in the low mantissa bits
            ds[r * len + i] = std::array::from_fn(|ln| (a[ln] + 6755399441055744.0).to_bits() as u32 as i32);
        }
    }
}

/// the slabs' residues mod p (rows len.. zero), each transformed
fn load(ds: &[[i32; 8]], len: usize, t: usize, l: usize, xs: &mut Vec<R>, pr: &Prime, tw: &[Mw]) {
    xs.clear();
    xs.resize(t * l, [0; 8]);
    for (slab, d) in xs.chunks_exact_mut(l).zip(ds.chunks_exact(len)) {
        for (x, d) in slab.iter_mut().zip(d) {
            *x = std::array::from_fn(|ln| (d[ln] as u32).wrapping_add(((d[ln] >> 31) as u32) & pr.p));
        }
        ntt_dif(slab, tw, pr, len);
    }
}

/// the weights' spectra: vs[(q - q0) L + f] = sum_(r + r' = q) X_r\[f\] Y_r'\[f\] 2^-32 (all frequencies)
fn pointwise(xs: &[R], ys: &[R], vs: &mut Vec<R>, p: &Plan, pr: &Prime) {
    let (t, q0, l) = (p.t, p.q0, p.l);
    vs.clear();
    vs.resize(p.nq * l, [0; 8]);
    let k = Dot::new(pr);
    let mut xr = [[0u32; 8]; 64];
    let mut yl = [[0u32; 8]; 64];
    let mut yh = [[0u32; 8]; 64];
    for f in 0..l {
        for r in 0..t {
            xr[r] = xs[r * l + f];
            let y = ys[r * l + f];
            yl[r] = std::array::from_fn(|ln| y[ln] & 0xffff);
            yh[r] = std::array::from_fn(|ln| y[ln] >> 16);
        }
        for q in q0..=2 * t - 2 {
            let (lo, hi) = (q.saturating_sub(t - 1), q.min(t - 1));
            vs[(q - q0) * l + f] = lane::dot(&xr, &yl, &yh, lo, hi, q, &k);
        }
    }
}

pub struct Ntt32 {
    pub np: usize,
    pr: Vec<Prime>,
    xs: Vec<R>,
    ys: Vec<R>,
    vs: Vec<R>,
    da: Vec<[i32; 8]>,
    db: Vec<[i32; 8]>,
    res: Vec<Vec<R>>,
}

impl Ntt32 {
    /// with np primes (2 or 3)
    pub fn new(np: usize) -> Self {
        Ntt32 {
            np,
            pr: PRIMES[..np].iter().map(|&p| Prime::new(p)).collect(),
            xs: Vec::new(),
            ys: Vec::new(),
            vs: Vec::new(),
            da: Vec::new(),
            db: Vec::new(),
            res: vec![Vec::new(); np],
        }
    }
    fn log2_m(&self) -> f64 {
        self.pr.iter().map(|p| (p.p as f64).log2()).sum()
    }
}

/// Garner's CRT of 2 or 3 residues: v0 = x0, v1 = (x1 - v0) / p0 mod p1, v2 = (x2 - v0 - v1 p0) / (p0 p1) mod p2, the
/// integer v0 + v1 p0 + v2 p0 p1 centered in (-M/2, M/2]
#[derive(Clone, Copy)]
struct Crt {
    np: usize,
    p: [u32; 3],
    pinv: [u32; 3],
    inv01m: u32,
    p0m2: u32,
    inv012m: u32,
    m: u128,
}

impl Crt {
    fn new(pr: &[Prime]) -> Crt {
        let g = |i: usize| pr.get(i).map_or(1, |p| p.p);
        let mont = |v: u64, p: u32| (((v as u128) << 32) % p as u128) as u32;
        let inv = |a: u64, p: u32| pow_mod(a % p as u64, p as u64 - 2, p as u64);
        let (p0, p1, p2) = (g(0), g(1), g(2));
        Crt {
            np: pr.len(),
            p: [p0, p1, p2],
            pinv: std::array::from_fn(|i| pr.get(i).map_or(1, |p| p.pinv)),
            inv01m: mont(inv(p0 as u64, p1), p1),
            p0m2: mont(p0 as u64, p2),
            inv012m: if pr.len() > 2 {
                mont(inv(p0 as u64 * p1 as u64, p2), p2)
            } else {
                0
            },
            m: pr.iter().map(|p| p.p as u128).product(),
        }
    }

    #[inline(always)]
    fn lane(&self, x: [u32; 3]) -> i64 {
        let (p0, p1, p2) = (self.p[0], self.p[1], self.p[2]);
        let v0 = x[0];
        let d1 = if x[1] >= v0 { x[1] - v0 } else { x[1] + (p1 - v0) };
        let v1 = redc(d1 as u64 * self.inv01m as u64, p1, self.pinv[1]);
        let mut c = v0 as u128 + v1 as u128 * p0 as u128;
        if self.np > 2 {
            let t = redc(v1 as u64 * self.p0m2 as u64, p2, self.pinv[2]);
            let s = (v0 as u64 + t as u64) % p2 as u64;
            let s = s as u32;
            let d2 = if x[2] >= s { x[2] - s } else { x[2] + (p2 - s) };
            let v2 = redc(d2 as u64 * self.inv012m as u64, p2, self.pinv[2]);
            c += v2 as u128 * p0 as u128 * p1 as u128;
        }
        (if 2 * c >= self.m {
            c as i128 - self.m as i128
        } else {
            c as i128
        }) as i64
    }
}

/// the centered integer of residues x modulo the primes pr (2 or 3 of them)
pub fn crt_test(x: &[u32], pr: &[Prime]) -> i64 {
    let y: [u32; 3] = std::array::from_fn(|i| x.get(i).copied().unwrap_or(0));
    Crt::new(pr).lane(y)
}

impl Engine for Ntt32 {
    fn name(&self) -> String {
        format!("ntt32x{}", self.np)
    }
    fn feasible(&self, p: &Plan) -> bool {
        // the digits are residues of themselves: |d| <= 2^(b-1) < p / 2
        // the weights are returned as i64, so a third prime adds no range
        p.b <= 30 && max_weight_log2(p) + 1.0 < self.log2_m().min(63.0)
    }
    fn conv(&mut self, p: &Plan, a: &[V8], b: &[V8], out: &mut Vec<[i64; LN]>, st: &mut Stages) -> f64 {
        let (t, l, nq) = (p.t, p.l, p.nq);
        let m = l.trailing_zeros() as usize;
        let t0 = cpu();
        split(a, p.la, t, &mut self.da);
        split(b, p.lb, t, &mut self.db);
        let (mut tf, mut tp, mut ti) = (cpu() - t0, 0.0, 0.0);
        for pi in 0..self.np {
            let pr = self.pr[pi];
            let tw = twiddles(pi, m);
            let t0 = cpu();
            load(&self.da, p.la, t, l, &mut self.xs, &pr, &tw.f);
            load(&self.db, p.lb, t, l, &mut self.ys, &pr, &tw.f);
            let t1 = cpu();
            pointwise(&self.xs, &self.ys, &mut self.vs, p, &pr);
            let t2 = cpu();
            for slab in self.vs.chunks_exact_mut(l) {
                ntt_dit(slab, &tw.i, &pr);
            }
            // the inverse's scale: the sums carry 2^-32, the transform L: times 2^32 / L, one redc by 2^64 / L
            let linv = pow_mod(l as u64, pr.p as u64 - 2, pr.p as u64);
            let cs = mont((linv << 32) % pr.p as u64, &pr);
            for row in self.vs.iter_mut() {
                *row = mulw(row, cs, pr.p);
            }
            std::mem::swap(&mut self.res[pi], &mut self.vs);
            let t3 = cpu();
            tf += t1 - t0;
            tp += t2 - t1;
            ti += t3 - t2;
        }
        let t0 = cpu();
        out.resize(p.lc * nq, [0; LN]);
        if self.np == 2 {
            let c = Crt2::new(&self.pr);
            for k in 0..p.lc {
                for qi in 0..nq {
                    out[k * nq + qi] = lane::crt2(&self.res[0][qi * l + k], &self.res[1][qi * l + k], &c);
                }
            }
        } else {
            let crt = Crt::new(&self.pr);
            for k in 0..p.lc {
                for qi in 0..nq {
                    let rows: [&R; 3] = std::array::from_fn(|pi| &self.res[pi][qi * l + k]);
                    out[k * nq + qi] = std::array::from_fn(|ln| crt.lane([rows[0][ln], rows[1][ln], rows[2][ln]]));
                }
            }
        }
        st.post += cpu() - t0;
        st.fwd += tf;
        st.pw += tp;
        st.inv += ti;
        0.0
    }
}

/// ns per butterfly (8 lanes) of the forward and inverse transforms of one slab, and of the forward with a full input
pub fn micro(m: usize) {
    let l = 1usize << m;
    let pr = Prime::new(PRIMES[0]);
    let tw = twiddles(0, m);
    let mut rng = crate::common::Rng(3);
    let mk = |rng: &mut crate::common::Rng| -> Vec<R> {
        (0..l)
            .map(|_| std::array::from_fn(|_| (rng.next() % pr.p as u64) as u32))
            .collect()
    };
    let mut x = mk(&mut rng);
    let n = 200;
    let bf = (l / 2 * m) as f64;
    for (name, nz) in [("dif nz=L/2", l / 2), ("dif nz=L", l)] {
        let t0 = cpu();
        for _ in 0..n {
            ntt_dif(&mut x, &tw.f, &pr, nz);
        }
        eprintln!("{name}: {:.2} ns/butterfly", (cpu() - t0) * 1e9 / n as f64 / bf);
    }
    let t0 = cpu();
    for _ in 0..n {
        ntt_dit(&mut x, &tw.i, &pr);
    }
    eprintln!("dit: {:.2} ns/butterfly", (cpu() - t0) * 1e9 / n as f64 / bf);
    // the forward stage's other parts at t = 7 slabs of l / 2 digits: the conversion and the residues
    let (t, la) = (7usize, l / 2);
    let dig: Vec<V8> = (0..la * t)
        .map(|_| {
            V8::from_array(std::array::from_fn(|_| {
                ((rng.next() % (1 << 24)) as i64 - (1 << 23)) as f64
            }))
        })
        .collect();
    let (mut ds, mut xs) = (Vec::new(), Vec::new());
    let t0 = cpu();
    for _ in 0..n / 4 {
        split(&dig, la, t, &mut ds);
    }
    let sp = (cpu() - t0) * 1e9 / (n / 4) as f64;
    let t0 = cpu();
    for _ in 0..n / 4 {
        load(&ds, la, t, l, &mut xs, &pr, &tw.f);
    }
    let ld = (cpu() - t0) * 1e9 / (n / 4) as f64;
    let t0 = cpu();
    for _ in 0..n / 4 {
        for slab in xs.chunks_exact_mut(l) {
            ntt_dif(slab, &tw.f, &pr, la);
        }
    }
    let tr = (cpu() - t0) * 1e9 / (n / 4) as f64;
    eprintln!("split {sp:.0} ns, load {ld:.0} ns (transforms alone {tr:.0} ns), t = {t}, per operand and prime");
    std::hint::black_box((&x, &xs));
}
