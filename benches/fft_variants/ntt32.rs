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
    /// floor(2^42 / p)
    pub mu: u64,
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
            mu: (1u64 << 42) / p as u64,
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

/// The row operations on 8 lanes of u32 residues in [0, p): the portable form, which the compiler may vectorize, and
/// NEON and AVX2 forms (the latter when the build enables avx2).
#[cfg(not(any(target_arch = "aarch64", all(target_arch = "x86_64", target_feature = "avx2"))))]
pub mod lane {
    use super::{Mw, R};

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
}

#[cfg(target_arch = "aarch64")]
pub mod lane {
    use super::{Mw, R};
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
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
pub mod lane {
    use super::{Mw, R};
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
}

use lane::{add, mulw, sub};

/// the twiddles w^k, k < L/2, in Montgomery form, of a primitive L-th root w, and of its inverse
pub struct Tw {
    pub f: Vec<Mw>,
    pub i: Vec<Mw>,
}

fn twiddles(pi: usize, m: usize) -> &'static Tw {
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

/// forward DIF NTT of one slab of L rows (rows nz.. zero on input), output in bit-reversed order
fn ntt_dif(x: &mut [R], tw: &[Mw], pr: &Prime, nz: usize) {
    let p = pr.p;
    let l = x.len();
    let mut h = l / 2;
    let mut first = true;
    while h >= 1 {
        let step = l / (2 * h);
        for g in (0..l).step_by(2 * h) {
            let (lo, hi) = x[g..g + 2 * h].split_at_mut(h);
            for (k, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
                let w = tw[k * step];
                if first && g + k + h >= nz {
                    if g + k >= nz {
                        continue;
                    }
                    *b = mulw(a, w, p);
                } else {
                    let (u, v) = (*a, *b);
                    *a = add(&u, &v, p);
                    *b = mulw(&sub(&u, &v, p), w, p);
                }
            }
        }
        first = false;
        h /= 2;
    }
}

/// inverse DIT NTT (unnormalized) of one slab, bit-reversed rows to natural rows
fn ntt_dit(x: &mut [R], twi: &[Mw], pr: &Prime) {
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

/// a block's digits [i t + r] as t slabs of L rows of residues, each slab transformed
fn load(dig: &[V8], len: usize, t: usize, l: usize, xs: &mut Vec<R>, pr: &Prime, tw: &[Mw]) {
    xs.clear();
    xs.resize(t * l, [0; 8]);
    let p = pr.p as i64;
    for i in 0..len {
        for r in 0..t {
            let a = dig[i * t + r].to_array();
            xs[r * l + i] = std::array::from_fn(|ln| {
                let v = a[ln] as i64;
                (if v < 0 { v + p } else { v }) as u32
            });
        }
    }
    for slab in xs.chunks_exact_mut(l) {
        ntt_dif(slab, tw, pr, len);
    }
}

/// a lazily accumulated sum (the products' high and low halves) reduced: (sh 2^32 + sl) 2^-32 mod p
#[inline(always)]
fn reduce_acc(sh: u64, sl: u64, pr: &Prime) -> u32 {
    let q = (sh * pr.mu) >> 42;
    let h = sh - q * pr.p as u64;
    let r = h + redc(sl, pr.p, pr.pinv) as u64;
    let p = pr.p as u64;
    let r = if r >= p { r - p } else { r };
    (if r >= p { r - p } else { r }) as u32
}

/// the weights' spectra: vs[(q - q0) L + f] = sum_(r + r' = q) X_r\[f\] Y_r'\[f\] 2^-32 (all frequencies)
fn pointwise(xs: &[R], ys: &[R], vs: &mut Vec<R>, p: &Plan, pr: &Prime) {
    let (t, q0, l) = (p.t, p.q0, p.l);
    vs.clear();
    vs.resize(p.nq * l, [0; 8]);
    let mut xr = [[0u32; 8]; 64];
    let mut yr = [[0u32; 8]; 64];
    for f in 0..l {
        for r in 0..t {
            xr[r] = xs[r * l + f];
            yr[r] = ys[r * l + f];
        }
        for q in q0..=2 * t - 2 {
            let (lo, hi) = (q.saturating_sub(t - 1), q.min(t - 1));
            let (mut sh, mut sl) = ([0u64; 8], [0u64; 8]);
            for r in lo..=hi {
                let (x, y) = (&xr[r], &yr[q - r]);
                for ln in 0..8 {
                    let pd = x[ln] as u64 * y[ln] as u64;
                    sh[ln] += pd >> 32;
                    sl[ln] += pd & 0xffff_ffff;
                }
            }
            vs[(q - q0) * l + f] = std::array::from_fn(|ln| reduce_acc(sh[ln], sl[ln], pr));
        }
    }
}

pub struct Ntt32 {
    pub np: usize,
    pr: Vec<Prime>,
    xs: Vec<R>,
    ys: Vec<R>,
    vs: Vec<R>,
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
        let (mut tf, mut tp, mut ti) = (0.0, 0.0, 0.0);
        for pi in 0..self.np {
            let pr = self.pr[pi];
            let tw = twiddles(pi, m);
            let t0 = cpu();
            load(a, p.la, t, l, &mut self.xs, &pr, &tw.f);
            load(b, p.lb, t, l, &mut self.ys, &pr, &tw.f);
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
        let crt = Crt::new(&self.pr);
        for k in 0..p.lc {
            for qi in 0..nq {
                let rows: [&R; 3] = std::array::from_fn(|pi| &self.res[pi.min(self.np - 1)][qi * l + k]);
                out[k * nq + qi] = std::array::from_fn(|ln| crt.lane([rows[0][ln], rows[1][ln], rows[2][ln]]));
            }
        }
        ti += cpu() - t0;
        st.fwd += tf;
        st.pw += tp;
        st.inv += ti;
        0.0
    }
}
