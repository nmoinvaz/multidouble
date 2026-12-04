//! Integer lane operations of the NTT of the relaxed series products ([`crate::series`]): 8 lanes of u32 residues in
//! [0, p), the Montgomery product (R = 2^32) of a row by a constant, modular sums, the weights' dot product and
//! Garner's CRT of two primes. The portable form is the definition; the AVX2 and NEON forms ([`crate::simd::Simd`])
//! give the same bits, as integer arithmetic does.
//!
//! The primes 3 * 2^30 + 1 and 13 * 2^28 + 1 are above 2^31, so the sum of two residues can overflow 32 bits, and the
//! sum of two products of residues cannot be formed in 64.

/// 8 lanes of u32
pub type R = [u32; 8];

/// A Montgomery constant: w 2^32 mod p and w 2^32 p^-1 mod 2^32, so the low half of a product's reduction multiplier
/// is one 32-bit product a (w pinv).
pub type Mw = [u32; 2];

/// the primes (2-adic orders 30 and 28, both > 17)
pub const PRIMES: [u32; 2] = [3221225473, 3489660929];

/// base^e mod p
pub fn pow_mod(mut a: u64, mut e: u64, p: u64) -> u64 {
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

/// A prime modulus: p, p^-1 mod 2^32 and a generator of the group.
#[derive(Clone, Copy, Debug)]
pub struct Prime {
    pub p: u32,
    pub pinv: u32,
    pub g: u32,
}

impl Prime {
    pub fn new(p: u32) -> Prime {
        let mut d = 2u64;
        while d * d <= p as u64 {
            assert!(!(p as u64).is_multiple_of(d), "{p} is not prime");
            d += 1;
        }
        let mut inv = p;
        for _ in 0..5 {
            inv = inv.wrapping_mul(2u32.wrapping_sub(p.wrapping_mul(inv)));
        }
        assert_eq!(p.wrapping_mul(inv), 1);
        // g^((p - 1) / q) != 1 for each prime q | p - 1
        let mut qs = Vec::new();
        let mut m = p as u64 - 1;
        let mut f = 2u64;
        while f * f <= m {
            if m.is_multiple_of(f) {
                qs.push(f);
                while m.is_multiple_of(f) {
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
        Prime { p, pinv: inv, g }
    }

    /// w as a Montgomery constant
    pub fn mont(&self, w: u64) -> Mw {
        let wm = ((w << 32) % self.p as u64) as u32;
        [wm, wm.wrapping_mul(self.pinv)]
    }
}

/// t 2^-32 mod p for t < p 2^32, in [0, p)
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub fn redc(t: u64, p: u32, pinv: u32) -> u32 {
    let m = (t as u32).wrapping_mul(pinv);
    let mp = (m as u64) * (p as u64);
    let (r, borrow) = ((t >> 32) as u32).overflowing_sub((mp >> 32) as u32);
    if borrow {
        r.wrapping_add(p)
    } else {
        r
    }
}

/// the modulus of a sum of products and the Montgomery constant of 2^16
#[derive(Clone, Copy, Debug)]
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
            c16: pr.mont(1 << 16),
        }
    }
}

/// Garner's CRT of two primes p0 < p1: the constants of the centered integer x0 + p0 ((x1 - x0) / p0 mod p1)
#[derive(Clone, Copy, Debug)]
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
    pub fn new(a: &Prime, b: &Prime) -> Crt2 {
        assert!(a.p < b.p);
        let m = a.p as u64 * b.p as u64;
        Crt2 {
            p0: a.p,
            p1: b.p,
            inv01: b.mont(pow_mod(a.p as u64 % b.p as u64, b.p as u64 - 2, b.p as u64)),
            m,
            half: m / 2 + 1,
        }
    }
}

/// The portable forms: plain loops over the lanes, which the compiler may vectorize.
pub mod portable {
    use super::{redc, Crt2, Dot, Mw, R};

    /// a w 2^-32 mod p, for w as a Montgomery constant
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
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

    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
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

    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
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

    /// sum_(r = lo..=hi) x[r] y[q - r] 2^-32 mod p, with y split into 16-bit halves (yl + 2^16 yh), so that the sums
    /// of products stay under p 2^32 (t < 2^16 terms)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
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
        let ra: R = std::array::from_fn(|l| redc(a[l], p, pinv));
        let rb: R = std::array::from_fn(|l| redc(b[l], p, pinv));
        add(&ra, &mulw(&rb, c16, p), p)
    }

    /// the centered integer of the residues (x0 mod p0, x1 mod p1) by Garner's formula
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn crt2(x0: &R, x1: &R, c: &Crt2) -> [i64; 8] {
        let v1 = mulw(&sub(x1, x0, c.p1), c.inv01, c.p1);
        std::array::from_fn(|l| {
            let s = x0[l] as u64 + v1[l] as u64 * c.p0 as u64;
            (if s >= c.half { s.wrapping_sub(c.m) } else { s }) as i64
        })
    }
}

/// The AVX2 forms, compiled inside the AVX2 and AVX-512 backends' `vectorize`.
#[cfg(target_arch = "x86_64")]
pub mod avx2 {
    use super::{Crt2, Dot, Mw, R};
    use core::arch::x86_64::*;

    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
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

    /// a - b mod p
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    unsafe fn sub8(a: __m256i, b: __m256i, p: __m256i) -> __m256i {
        let ge = _mm256_cmpeq_epi32(_mm256_max_epu32(a, b), a);
        _mm256_add_epi32(_mm256_sub_epi32(a, b), _mm256_andnot_si256(ge, p))
    }

    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    unsafe fn ld(a: &R) -> __m256i {
        _mm256_loadu_si256(a.as_ptr() as *const __m256i)
    }

    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    unsafe fn st(x: __m256i) -> R {
        let mut r = [0u32; 8];
        _mm256_storeu_si256(r.as_mut_ptr() as *mut __m256i, x);
        r
    }

    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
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

    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn add(a: &R, b: &R, p: u32) -> R {
        unsafe {
            let pv = _mm256_set1_epi32(p as i32);
            // a + b = a - (p - b) mod p
            st(sub8(ld(a), _mm256_sub_epi32(pv, ld(b)), pv))
        }
    }

    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    pub fn sub(a: &R, b: &R, p: u32) -> R {
        unsafe { st(sub8(ld(a), ld(b), _mm256_set1_epi32(p as i32))) }
    }

    /// a 64-bit sum's t 2^-32 mod p, t < p 2^32, in the low half of each of 4 lanes
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    unsafe fn redc4(t: __m256i, p: __m256i, pinv: __m256i) -> __m256i {
        let m = _mm256_mul_epu32(t, pinv);
        let mhi = _mm256_srli_epi64(_mm256_mul_epu32(m, p), 32);
        sub8(_mm256_srli_epi64(t, 32), mhi, p)
    }

    /// the even lanes' sums e and the odd lanes' o reduced (`redc4`) and joined; a function, not a closure, as a
    /// closure left out of line runs without the backend's features, its intrinsics as calls
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    unsafe fn join(e: __m256i, o: __m256i, p: __m256i, pinv: __m256i) -> __m256i {
        _mm256_blend_epi32(redc4(e, p, pinv), _mm256_slli_epi64(redc4(o, p, pinv), 32), 0xAA)
    }

    /// s - m where s >= half, unsigned, by signed compares of s and half - 1 biased by -2^63
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    unsafe fn centered(s: __m256i, bias: __m256i, half: __m256i, m: __m256i) -> __m256i {
        let ge = _mm256_cmpgt_epi64(_mm256_xor_si256(s, bias), _mm256_sub_epi64(half, _mm256_set1_epi64x(1)));
        _mm256_sub_epi64(s, _mm256_and_si256(ge, m))
    }

    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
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
            let (ra, rb) = (join(ae, ao, pv, qv), join(be, bo, pv, qv));
            let (wv, wq) = (_mm256_set1_epi32(c16[0] as i32), _mm256_set1_epi32(c16[1] as i32));
            let prod = mul8(rb, wv, wq, pv);
            st(sub8(ra, _mm256_sub_epi32(pv, prod), pv))
        }
    }

    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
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
            let e = _mm256_add_epi64(_mm256_mul_epu32(v1, p0), _mm256_and_si256(a, mask));
            let o = _mm256_add_epi64(
                _mm256_mul_epu32(_mm256_shuffle_epi32::<0xF5>(v1), p0),
                _mm256_srli_epi64(a, 32),
            );
            let (e, o) = (centered(e, bias, half, m), centered(o, bias, half, m));
            let (lo, hi) = (_mm256_unpacklo_epi64(e, o), _mm256_unpackhi_epi64(e, o));
            let mut out = [0i64; 8];
            let q = out.as_mut_ptr() as *mut __m256i;
            _mm256_storeu_si256(q, _mm256_permute2x128_si256::<0x20>(lo, hi));
            _mm256_storeu_si256(q.add(1), _mm256_permute2x128_si256::<0x31>(lo, hi));
            out
        }
    }
}

/// Test data shared by the backends' checks: rows of residues with the edge values mixed in, and the portable forms'
/// results.
#[cfg(test)]
pub(crate) mod check {
    use super::*;

    pub struct Rng(pub u64);
    impl Rng {
        pub fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }

    /// a residue below p: an edge value or a random one
    fn residue(rng: &mut Rng, p: u32) -> u32 {
        match rng.next() % 8 {
            0 => 0,
            1 => 1,
            2 => p - 1,
            3 => p - 2,
            4 => 1 << 31,
            5 => (1 << 31) - 1,
            _ => (rng.next() % p as u64) as u32,
        }
    }

    pub struct Case {
        pub pr: Prime,
        pub k: Dot,
        pub w: Mw,
        pub a: R,
        pub b: R,
        pub x: Vec<R>,
        pub yl: Vec<R>,
        pub yh: Vec<R>,
        pub lo: usize,
        pub hi: usize,
        pub q: usize,
        pub c: Crt2,
        pub x0: R,
        pub x1: R,
    }

    pub struct Want {
        pub mulw: R,
        pub add: R,
        pub sub: R,
        pub dot: R,
        pub crt2: [i64; 8],
    }

    impl Case {
        pub fn want(&self) -> Want {
            let p = self.pr.p;
            Want {
                mulw: portable::mulw(&self.a, self.w, p),
                add: portable::add(&self.a, &self.b, p),
                sub: portable::sub(&self.a, &self.b, p),
                dot: portable::dot(&self.x, &self.yl, &self.yh, self.lo, self.hi, self.q, &self.k),
                crt2: portable::crt2(&self.x0, &self.x1, &self.c),
            }
        }
    }

    /// n cases on both primes, dots of up to 60 terms
    pub fn cases(n: usize) -> Vec<Case> {
        let mut rng = Rng(0x2545_f491_4f6c_dd1d);
        let pr = [Prime::new(PRIMES[0]), Prime::new(PRIMES[1])];
        let c = Crt2::new(&pr[0], &pr[1]);
        (0..n)
            .map(|i| {
                let pr = pr[i % 2];
                let p = pr.p;
                let row = |rng: &mut Rng, p: u32| -> R { std::array::from_fn(|_| residue(rng, p)) };
                let t = 1 + (rng.next() % 60) as usize;
                let q = (rng.next() % (2 * t as u64 - 1)) as usize;
                let (lo, hi) = (q.saturating_sub(t - 1), q.min(t - 1));
                let x = (0..t).map(|_| row(&mut rng, p)).collect();
                let y: Vec<R> = (0..t).map(|_| row(&mut rng, p)).collect();
                Case {
                    pr,
                    k: Dot::new(&pr),
                    w: pr.mont(rng.next() % p as u64),
                    a: row(&mut rng, p),
                    b: row(&mut rng, p),
                    x,
                    yl: y.iter().map(|r| r.map(|v| v & 0xffff)).collect(),
                    yh: y.iter().map(|r| r.map(|v| v >> 16)).collect(),
                    lo,
                    hi,
                    q,
                    c,
                    x0: row(&mut rng, c.p0),
                    x1: row(&mut rng, c.p1),
                }
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::check::*;
    use super::*;
    use crate::simd::{for_each_available, Kernel, Simd};

    /// The portable forms are the definitions: they are checked against the arithmetic they stand for.
    #[test]
    fn portable_forms_are_the_arithmetic() {
        for c in cases(2000) {
            let (p, w) = (c.pr.p as u128, c.pr.p);
            let want = c.want();
            let inv32 = pow_mod(1 << 32, p as u64 - 2, p as u64) as u128;
            // w as a Montgomery constant is 2^32 w0, so a * w * 2^-32 = a w0
            let w0 = (c.w[0] as u128 * inv32) % p;
            for l in 0..8 {
                assert_eq!(want.mulw[l] as u128, c.a[l] as u128 * w0 % p);
                assert_eq!(want.add[l] as u128, (c.a[l] as u128 + c.b[l] as u128) % p);
                assert_eq!(want.sub[l] as u128, (c.a[l] as u128 + p - c.b[l] as u128) % p);
                // y = yl + 2^16 yh
                let s: u128 = (c.lo..=c.hi)
                    .map(|r| c.x[r][l] as u128 * (c.yl[c.q - r][l] as u128 + ((c.yh[c.q - r][l] as u128) << 16)) % p)
                    .sum();
                assert_eq!(want.dot[l] as u128, s % p * inv32 % p, "dot lane {l} prime {w}");
                // the centered integer of (x0, x1)
                let m = c.c.m as i128;
                let z = want.crt2[l] as i128;
                assert!(2 * z.abs() <= m);
                assert_eq!(z.rem_euclid(c.c.p0 as i128), c.x0[l] as i128);
                assert_eq!(z.rem_euclid(c.c.p1 as i128), c.x1[l] as i128);
            }
        }
    }

    /// the number of results of backend S that differ from the portable ones; `wrong` corrupts the dot's result
    #[derive(Clone)]
    struct Same {
        wrong: bool,
    }

    impl Kernel for Same {
        type Output = usize;
        #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
        #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
        fn run<S: Simd>(self) -> usize {
            let mut bad = 0;
            for c in cases(4000) {
                let want = c.want();
                let p = c.pr.p;
                let mut dot = S::ntt_dot(&c.x, &c.yl, &c.yh, c.lo, c.hi, c.q, &c.k);
                if self.wrong {
                    dot[3] ^= 1;
                }
                bad += (S::ntt_mulw(&c.a, c.w, p) != want.mulw) as usize
                    + (S::ntt_add(&c.a, &c.b, p) != want.add) as usize
                    + (S::ntt_sub(&c.a, &c.b, p) != want.sub) as usize
                    + (dot != want.dot) as usize
                    + (S::ntt_crt2(&c.x0, &c.x1, &c.c) != want.crt2) as usize;
            }
            bad
        }
    }

    #[test]
    fn backends_match_portable() {
        for (name, bad) in for_each_available(Same { wrong: false }) {
            assert_eq!(bad, 0, "backend {name}");
        }
    }

    /// Control: a backend whose dot is off by one bit is caught by the same comparison.
    #[test]
    fn control_wrong_dot_is_caught() {
        for (name, bad) in for_each_available(Same { wrong: true }) {
            assert!(bad > 0, "backend {name}");
        }
    }
}
