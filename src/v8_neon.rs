// The NEON backend's body, included twice: on aarch64 with `core::arch::aarch64::*` in scope, and in the x86 test
// build with the pure-Rust model of the same intrinsics in `v8::neon_model`, so its logic is checked bit for bit
// against the scalar operations on every CI runner, not only on ARM.
//
// Four 128-bit registers of two f64 each. NEON's FMLA is fused (one rounding), as the double-double algorithms need.

/// 8 f64 lanes in four NEON registers.
#[derive(Clone, Copy, Debug)]
pub struct V8(pub [float64x2_t; 4]);

macro_rules! four {
    ($f:ident, $a:expr) => {
        unsafe { V8([$f($a.0[0]), $f($a.0[1]), $f($a.0[2]), $f($a.0[3])]) }
    };
    ($f:ident, $a:expr, $b:expr) => {
        unsafe { V8([$f($a.0[0], $b.0[0]), $f($a.0[1], $b.0[1]), $f($a.0[2], $b.0[2]), $f($a.0[3], $b.0[3])]) }
    };
}

macro_rules! four_mask {
    ($f:ident, $a:expr, $b:expr) => {
        unsafe { M8([$f($a.0[0], $b.0[0]), $f($a.0[1], $b.0[1]), $f($a.0[2], $b.0[2]), $f($a.0[3], $b.0[3])]) }
    };
}

#[allow(unused_unsafe)]
impl V8 {
    pub const ISA: &'static str = "neon";
    #[inline(always)]
    pub fn splat(x: f64) -> Self {
        unsafe {
            let v = vdupq_n_f64(x);
            V8([v, v, v, v])
        }
    }
    #[inline(always)]
    pub fn zero() -> Self {
        Self::splat(0.0)
    }
    #[inline(always)]
    pub fn load(s: &[f64]) -> Self {
        assert!(s.len() >= 8);
        let p = s.as_ptr();
        unsafe { V8([vld1q_f64(p), vld1q_f64(p.add(2)), vld1q_f64(p.add(4)), vld1q_f64(p.add(6))]) }
    }
    /// 8 f32 widened to f64 (exact)
    #[inline(always)]
    pub fn load_f32(s: &[f32; 8]) -> Self {
        let p = s.as_ptr();
        unsafe {
            V8([
                vcvt_f64_f32(vld1_f32(p)),
                vcvt_f64_f32(vld1_f32(p.add(2))),
                vcvt_f64_f32(vld1_f32(p.add(4))),
                vcvt_f64_f32(vld1_f32(p.add(6))),
            ])
        }
    }
    #[inline(always)]
    pub fn store(self, s: &mut [f64]) {
        assert!(s.len() >= 8);
        let p = s.as_mut_ptr();
        unsafe {
            vst1q_f64(p, self.0[0]);
            vst1q_f64(p.add(2), self.0[1]);
            vst1q_f64(p.add(4), self.0[2]);
            vst1q_f64(p.add(6), self.0[3]);
        }
    }
    #[inline(always)]
    pub fn add(self, o: Self) -> Self {
        four!(vaddq_f64, self, o)
    }
    #[inline(always)]
    pub fn sub(self, o: Self) -> Self {
        four!(vsubq_f64, self, o)
    }
    #[inline(always)]
    pub fn mul(self, o: Self) -> Self {
        four!(vmulq_f64, self, o)
    }
    #[inline(always)]
    pub fn div(self, o: Self) -> Self {
        four!(vdivq_f64, self, o)
    }
    /// self * b + c with one rounding (vfmaq_f64(c, a, b) = c + a b)
    #[inline(always)]
    pub fn fma(self, b: Self, c: Self) -> Self {
        unsafe {
            V8([
                vfmaq_f64(c.0[0], self.0[0], b.0[0]),
                vfmaq_f64(c.0[1], self.0[1], b.0[1]),
                vfmaq_f64(c.0[2], self.0[2], b.0[2]),
                vfmaq_f64(c.0[3], self.0[3], b.0[3]),
            ])
        }
    }
    /// self * b - c with one rounding: -c + a b, the negation being exact
    #[inline(always)]
    pub fn fms(self, b: Self, c: Self) -> Self {
        unsafe {
            V8([
                vfmaq_f64(vnegq_f64(c.0[0]), self.0[0], b.0[0]),
                vfmaq_f64(vnegq_f64(c.0[1]), self.0[1], b.0[1]),
                vfmaq_f64(vnegq_f64(c.0[2]), self.0[2], b.0[2]),
                vfmaq_f64(vnegq_f64(c.0[3]), self.0[3], b.0[3]),
            ])
        }
    }
    #[inline(always)]
    pub fn neg(self) -> Self {
        four!(vnegq_f64, self)
    }
    #[inline(always)]
    pub fn abs(self) -> Self {
        four!(vabsq_f64, self)
    }
    #[inline(always)]
    pub fn max(self, o: Self) -> Self {
        four!(vmaxq_f64, self, o)
    }
    /// all lanes = lane j
    #[inline(always)]
    pub fn bcast(self, j: usize) -> Self {
        let mut a = [0.0; 8];
        self.store(&mut a);
        Self::splat(a[j])
    }
    #[inline(always)]
    pub fn sqrt(self) -> Self {
        four!(vsqrtq_f64, self)
    }
    /// the exponent bits only: 2^floor(log2 |x|) for normal x
    #[inline(always)]
    pub fn pow2_floor(self) -> Self {
        unsafe {
            let m = vdupq_n_u64(0x7ff0_0000_0000_0000);
            let f = |v: float64x2_t| vreinterpretq_f64_u64(vandq_u64(vreinterpretq_u64_f64(v), m));
            V8([f(self.0[0]), f(self.0[1]), f(self.0[2]), f(self.0[3])])
        }
    }
    /// self != o (true when either is NaN, as C's !=): the complement of the ordered equality
    #[inline(always)]
    pub fn ne(self, o: Self) -> M8 {
        self.eq(o).not()
    }
    /// self == o (false when either is NaN)
    #[inline(always)]
    pub fn eq(self, o: Self) -> M8 {
        four_mask!(vceqq_f64, self, o)
    }
    /// self > o (false when either is NaN)
    #[inline(always)]
    pub fn gt(self, o: Self) -> M8 {
        four_mask!(vcgtq_f64, self, o)
    }
    /// self >= o (false when either is NaN)
    #[inline(always)]
    pub fn ge(self, o: Self) -> M8 {
        four_mask!(vcgeq_f64, self, o)
    }
}

/// 8-lane mask (all-ones / all-zeros 64-bit lanes in four NEON registers).
#[derive(Clone, Copy, Debug)]
pub struct M8(pub [uint64x2_t; 4]);

#[allow(unused_unsafe)]
impl M8 {
    /// self, hidden from the optimizer as a comparison's result (`opaque`)
    #[inline(always)]
    pub fn opaque(self) -> Self {
        M8(opaque(self.0))
    }
    #[inline(always)]
    pub fn and(self, o: Self) -> Self {
        four_mask!(vandq_u64, self, o)
    }
    #[inline(always)]
    pub fn or(self, o: Self) -> Self {
        four_mask!(vorrq_u64, self, o)
    }
    #[inline(always)]
    pub fn not(self) -> Self {
        unsafe {
            let ones = vdupq_n_u64(u64::MAX);
            M8([
                veorq_u64(self.0[0], ones),
                veorq_u64(self.0[1], ones),
                veorq_u64(self.0[2], ones),
                veorq_u64(self.0[3], ones),
            ])
        }
    }
    /// per lane: t where set, f elsewhere
    #[inline(always)]
    pub fn sel(self, t: V8, f: V8) -> V8 {
        unsafe {
            V8([
                vbslq_f64(self.0[0], t.0[0], f.0[0]),
                vbslq_f64(self.0[1], t.0[1], f.0[1]),
                vbslq_f64(self.0[2], t.0[2], f.0[2]),
                vbslq_f64(self.0[3], t.0[3], f.0[3]),
            ])
        }
    }
    /// bit j = lane j
    #[inline(always)]
    pub fn bits(self) -> u8 {
        let mut b = 0u8;
        for k in 0..4 {
            let (lo, hi) = unsafe { (vgetq_lane_u64::<0>(self.0[k]), vgetq_lane_u64::<1>(self.0[k])) };
            b |= ((lo & 1) as u8) << (2 * k) | ((hi & 1) as u8) << (2 * k + 1);
        }
        b
    }
}

/// The integer row operations of the NTT (`crate::lane32`), on 8 lanes of u32 in two 128-bit registers.
#[allow(unused_unsafe, dead_code)]
pub mod ntt {
    use super::*;
    use crate::lane32::{Crt2, Dot, Mw, R};

    /// a w 2^-32 mod p on 4 lanes: wq = w pinv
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

    /// a - b mod p
    #[inline(always)]
    unsafe fn sub4(a: uint32x4_t, b: uint32x4_t, p: uint32x4_t) -> uint32x4_t {
        vaddq_u32(vsubq_u32(a, b), vandq_u32(vcltq_u32(a, b), p))
    }

    /// a + b mod p = a - (p - b) mod p
    #[inline(always)]
    unsafe fn add4(a: uint32x4_t, b: uint32x4_t, p: uint32x4_t) -> uint32x4_t {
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
