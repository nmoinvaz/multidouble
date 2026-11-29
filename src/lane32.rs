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
            assert!(p as u64 % d != 0, "{p} is not prime");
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
        Prime { p, pinv: inv, g }
    }

    /// w as a Montgomery constant
    pub fn mont(&self, w: u64) -> Mw {
        let wm = ((w << 32) % self.p as u64) as u32;
        [wm, wm.wrapping_mul(self.pinv)]
    }
}

/// t 2^-32 mod p for t < p 2^32, in [0, p)
#[inline(always)]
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

    /// sum_(r = lo..=hi) x[r] y[q - r] 2^-32 mod p, with y split into 16-bit halves (yl + 2^16 yh), so that the sums
    /// of products stay under p 2^32 (t < 2^16 terms)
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
        let ra: R = std::array::from_fn(|l| redc(a[l], p, pinv));
        let rb: R = std::array::from_fn(|l| redc(b[l], p, pinv));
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
