//! Shared by the variants: operands, digits at a width b, the plan, the recovery of the product's parts from its
//! weights, the exact reference and the timers. The recovery and the digit stage are the same code for every variant
//! (series.rs's `digits` and `parts_of`, with the digit width b in place of 16), so the variants differ only in how
//! they form the weights C_q[k] = sum_(r + r' = q) sum_(i + j = k) A_i[r] B_j[r'].
#![allow(dead_code)]

use multidouble::native::{DV, OV, QV, V8};
use multidouble::od::OD;
use multidouble::series::Expansion;
use multidouble::simd::Native;

pub const LN: usize = 8;
pub type L8 = [f64; LN];
pub type N = Native;

/// the most digits per coefficient the recovery's limbs hold
pub const T_MAX: usize = 160;
/// limbs of the recovered integer
pub const NL: usize = 40;

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    pub fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 * (1.0 / (1u64 << 53) as f64)
    }
    /// an octo-double of leading magnitude in [2^-d, 2^(1-d)), random sign, all parts in use
    pub fn od(&mut self, d: i32) -> OD {
        let mut x = [0.0f64; 8];
        let s = if self.next() & 1 == 0 { 1.0 } else { -1.0 };
        x[0] = s * (1.0 + self.unit()) * pow2(-d);
        for j in 1..8 {
            x[j] = (self.unit() - 0.5) * x[j - 1].abs() * pow2(-52);
        }
        OD::new(x)
    }
}

// ---- f64 helpers (series.rs) ----

#[inline(always)]
pub fn pow2(e: i32) -> f64 {
    f64::from_bits(((e + 1023) as u64) << 52)
}

pub fn scalbn(mut x: f64, mut n: i32) -> f64 {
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

#[inline]
pub fn expo(x: f64) -> i32 {
    let b = x.to_bits();
    let ex = ((b >> 52) & 0x7ff) as i32;
    if ex == 0 {
        -1010 - (b & ((1u64 << 52) - 1)).leading_zeros() as i32
    } else {
        ex - 1022
    }
}

#[inline(always)]
pub fn pow2_split(e: &[i32; LN]) -> (L8, L8) {
    (
        std::array::from_fn(|l| pow2(e[l] / 2)),
        std::array::from_fn(|l| pow2(e[l] - e[l] / 2)),
    )
}

pub const MAGIC: f64 = 6755399441055744.0;

/// x rounded to an integer on every lane (|x| < 2^51)
#[inline(always)]
pub fn rnd(x: V8) -> V8 {
    let m = V8::splat(MAGIC);
    x.add(m).sub(m)
}

// ---- operands ----

/// the precisions: parts per value
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Prec {
    Dd,
    Qd,
    Od,
}

impl Prec {
    pub fn np(self) -> usize {
        match self {
            Prec::Dd => 2,
            Prec::Qd => 4,
            Prec::Od => 8,
        }
    }
    /// bits kept: 53 per part
    pub fn bits(self) -> i32 {
        53 * self.np() as i32
    }
    pub fn name(self) -> &'static str {
        match self {
            Prec::Dd => "dd",
            Prec::Qd => "qd",
            Prec::Od => "od",
        }
    }
    pub fn parse(s: &str) -> Option<Prec> {
        match s {
            "dd" => Some(Prec::Dd),
            "qd" => Some(Prec::Qd),
            "od" => Some(Prec::Od),
            _ => None,
        }
    }
}

/// the leading exponent spread of a block, bits (cfg.spread's default)
pub const DEFAULT_SPREAD: i32 = 32;
static SPREAD_BITS: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(DEFAULT_SPREAD);

/// the spread h in bits of a block's scaled exponents (series.rs's cfg.spread, 32, times 1, 2 or 4 at most)
pub fn spread() -> i32 {
    SPREAD_BITS.load(std::sync::atomic::Ordering::Relaxed)
}

pub fn set_spread(h: i32) {
    SPREAD_BITS.store(h, std::sync::atomic::Ordering::Relaxed)
}

/// How the planted coefficients' sizes spread: `Random` draws each lane's leading exponent d in [0, spread()) (a block
/// of the series), `Full` takes d = 0 (every coefficient at full width), `Worst` plants every digit at +2^(b-1), so the
/// weights reach their bounds and the float FFT its largest error.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Random,
    Full,
    Worst,
}

/// A block of coefficients: lanes of NP-part values, and the scale 2^k to the integers the digits hold.
pub struct Operand<E> {
    pub x: Vec<E>,
    /// W0 - 1 on every lane: |x 2^k| < 2^W0
    pub k: [i32; LN],
    /// each coefficient's own scale, where the series' exponents vary along the block (empty: k for all)
    pub ks: Vec<[i32; LN]>,
}

/// the integers' width: prec + spread + 5 bits keeps each coefficient to 2^-(prec + 1) of itself
pub fn w0(prec: Prec) -> i32 {
    prec.bits() + spread() + 5
}

pub trait Make: Expansion<N> {
    fn make(x: &[OD; 8]) -> Self;
}
impl Make for OV {
    fn make(x: &[OD; 8]) -> Self {
        OV::from_lanes(x)
    }
}
impl Make for QV {
    fn make(x: &[OD; 8]) -> Self {
        OV::from_lanes(x).to_qv()
    }
}
impl Make for DV {
    fn make(x: &[OD; 8]) -> Self {
        OV::from_lanes(x).to_dv()
    }
}

pub fn operand<E: Make>(n: usize, prec: Prec, kind: Kind, seed: u64) -> Operand<E> {
    let mut r = Rng(seed);
    let x = (0..n)
        .map(|_| {
            let v: [OD; 8] = std::array::from_fn(|_| {
                let d = match kind {
                    Kind::Random => (r.next() % spread() as u64) as i32,
                    Kind::Full | Kind::Worst => 0,
                };
                r.od(d)
            });
            E::make(&v)
        })
        .collect();
    Operand {
        x,
        k: [w0(prec) - 1; LN],
        ks: Vec::new(),
    }
}

// ---- digits ----

/// The digits of a coefficient's 8 lanes: lane l of x times 2^k\[l\], each part rounded to an integer, as t balanced
/// b-bit digits d\[r\] (|d| <= 2^(b-1)): series.rs's `digits` with b in place of 16.
pub fn digits<E: Expansion<N>>(x: &E, k: &[i32; LN], t: usize, b: i32, d: &mut [V8]) {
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
    let (ir, rb) = (V8::splat(pow2(-b)), V8::splat(pow2(b)));
    let mut carry = V8::zero();
    for dr in d.iter_mut().take(t) {
        let v = dr.add(carry);
        let hi = rnd(v.mul(ir));
        *dr = v.sub(hi.mul(rb));
        carry = hi;
    }
    debug_assert!(carry.to_array().iter().all(|&c| c == 0.0), "digits: |x 2^k| too large");
}

/// a block's t digits of each coefficient, [i t + r]
pub fn digits_of<E: Expansion<N>>(a: &Operand<E>, t: usize, b: i32, len: usize, out: &mut Vec<V8>) {
    out.clear();
    out.resize(len * t, V8::zero());
    for (i, (v, d)) in a.x.iter().take(len).zip(out.chunks_exact_mut(t)).enumerate() {
        digits(v, a.ks.get(i).unwrap_or(&a.k), t, b, d);
    }
}

// ---- plan ----

/// A block pair's digits and weights: t digits of b bits per coefficient, W = b t - 2 bits, the weights q0..=2t-2
/// formed (nq of them).
#[derive(Clone, Copy, Debug)]
pub struct Plan {
    pub b: i32,
    pub t: usize,
    pub la: usize,
    pub lb: usize,
    /// transform length: a power of two >= la + lb - 1
    pub l: usize,
    /// output terms la + lb - 1
    pub lc: usize,
    pub q0: usize,
    /// weights formed: 2t - 1 - q0
    pub nq: usize,
}

/// series.rs's `plan` at digit width b: `even` makes t even (the float FFT's pairs of digit sequences), `full` forms
/// every weight (q0 = 0), else the truncation of the relaxed products.
pub fn plan(prec: Prec, b: i32, la: usize, lb: usize, even: bool, full: bool) -> Plan {
    let h = spread();
    let mut t = ((prec.bits() + h + 7 + b - 1) / b) as usize;
    if even {
        t += t % 2;
    }
    assert!(t <= T_MAX / 2);
    let w = b * t as i32 - 2;
    let lg = ((t * la.min(lb)) as f64).log2().ceil() as i32;
    let q0 = if full {
        0
    } else {
        (((2 * w - 2 * h - 2 - prec.bits() - 14 - lg) / b).max(0) as usize).min(2 * t - 2)
    };
    let lc = la + lb - 1;
    Plan {
        b,
        t,
        la,
        lb,
        l: lc.next_power_of_two(),
        lc,
        q0,
        nq: 2 * t - 1 - q0,
    }
}

/// the largest |C_q| any weight can reach: n_q <= t digit pairs, each of min(la, lb) products of |d| <= 2^(b-1)
pub fn max_weight_log2(p: &Plan) -> f64 {
    ((p.t * p.la.min(p.lb)) as f64).log2() + (2 * p.b - 2) as f64
}

// ---- recovery ----

/// the signed integer sum_q d\[q\] 2^(b q) as two's complement limbs (nl of them): (nl, negative)
fn limbs_of(d: &[i64], b: usize, w: &mut [u64; NL]) -> (usize, bool) {
    let nl = (d.len() * b).div_ceil(64) + 1;
    assert!(nl <= NL, "limbs_of: {} digits", d.len());
    let mut acc = [0i128; NL];
    for (qi, &x) in d.iter().enumerate() {
        let o = qi * b;
        acc[o / 64] += (x as i128) << (o % 64);
    }
    let mut carry = 0i128;
    for li in 0..nl {
        let v = acc[li] + carry;
        w[li] = v as u64;
        carry = v >> 64;
    }
    let neg = carry < 0;
    if neg {
        let mut c = true;
        for wl in w.iter_mut().take(nl) {
            let (r, cc) = (!*wl).overflowing_add(c as u64);
            *wl = r;
            c = cc;
        }
    }
    (nl, neg)
}

/// the magnitude w (nl limbs) times 2^e as out.len() parts of 53 bits from the top bit down, with the sign (series.rs's
/// `parts_of`)
fn parts_of_limbs(w: &[u64; NL], nl: usize, neg: bool, e: i32, out: &mut [f64]) {
    let Some(top) = (0..nl).rev().find(|&i| w[i] != 0) else {
        out.fill(0.0);
        return;
    };
    let hb = 64 * top as i64 + 63 - w[top].leading_zeros() as i64;
    let bit = |b: i64| -> u64 {
        if b + 53 <= 0 {
            return 0;
        }
        let (bb, sh) = if b < 0 { (0, -b) } else { (b, 0) };
        let (li, bo) = ((bb / 64) as usize, (bb % 64) as u32);
        let lo = w[li] >> bo;
        let hi = if bo > 0 && li + 1 < nl {
            w[li + 1] << (64 - bo)
        } else {
            0
        };
        (((lo | hi) & ((1u64 << 53) - 1)) << sh) & ((1u64 << 53) - 1)
    };
    let sg = if neg { -1.0 } else { 1.0 };
    for (j, o) in out.iter_mut().enumerate() {
        let b = hb - 52 - 53 * j as i64;
        let c = bit(b);
        *o = if c == 0 {
            0.0
        } else {
            let ex = (b + e as i64).clamp(-4000, 4000) as i32;
            scalbn(sg * c as f64, ex)
        };
    }
}

/// Carries a coefficient's weights into balanced b-bit digits (4 more than the weights, to flush the carry): the digits
/// of lane `ln`, or None when a carry is left past them.
#[inline(always)]
fn carry_digits(c: &[[i64; LN]], ln: usize, b: i32, d: &mut [i64]) -> bool {
    let half = 1i64 << (b - 1);
    let mut carry = 0i64;
    for (qi, di) in d.iter_mut().enumerate() {
        let mut v = carry;
        if qi < c.len() {
            v += c[qi][ln];
        }
        let hi = (v + half) >> b;
        *di = v - (hi << b);
        carry = hi;
    }
    carry == 0
}

/// The product's output terms from the weights c (nq per term, [k nq + q]): per term and lane, the carried digits
/// and the integer's NP parts; returns a checksum of the parts' bits (so the work is kept) and false when a carry is
/// left past the digits.
pub fn recover(c: &[[i64; LN]], p: &Plan, np: usize, parts: &mut Vec<[f64; LN]>) -> (u64, bool) {
    let nq = p.nq;
    let nd = nq + 5;
    let mut sum = 0u64;
    let mut ok = true;
    parts.resize(p.lc * np, [0.0; LN]);
    let mut d = [0i64; T_MAX + 8];
    let mut w = [0u64; NL];
    let mut pv = [0.0f64; 8];
    for k in 0..p.lc {
        let ck = &c[k * nq..(k + 1) * nq];
        let out = &mut parts[k * np..(k + 1) * np];
        for ln in 0..LN {
            ok &= carry_digits(ck, ln, p.b, &mut d[..nd]);
            let (nl, neg) = limbs_of(&d[..nd], p.b as usize, &mut w);
            // the scale 2^(b q0 - 2 W - s k) of the series' frame: a fixed, representative exponent
            parts_of_limbs(&w, nl, neg, p.b * p.q0 as i32 - 2 * 400, &mut pv[..np]);
            for (o, &v) in out.iter_mut().zip(&pv[..np]) {
                o[ln] = v;
                sum = sum.rotate_left(5) ^ v.to_bits();
            }
        }
    }
    (sum, ok)
}

// ---- reference ----

/// C_q[k] = sum_(r + r' = q) sum_(i + j = k) A[i][r] B[j][r'] for q in q0..q0 + nq, exact (i128), from the digit arrays
/// [i t + r] (V8 of integers), on every lane
pub fn naive_weights(a: &[V8], b: &[V8], p: &Plan, k: usize) -> Vec<[i128; LN]> {
    let t = p.t;
    let mut c = vec![[0i128; LN]; p.nq];
    let (lo, hi) = (k.saturating_sub(p.lb - 1), k.min(p.la - 1));
    for i in lo..=hi {
        let j = k - i;
        let ai: Vec<[f64; 8]> = a[i * t..(i + 1) * t].iter().map(|v| v.to_array()).collect();
        let bj: Vec<[f64; 8]> = b[j * t..(j + 1) * t].iter().map(|v| v.to_array()).collect();
        for r in 0..t {
            for r2 in 0..t {
                let q = r + r2;
                if q < p.q0 {
                    continue;
                }
                for ln in 0..LN {
                    c[q - p.q0][ln] += (ai[r][ln] as i64 as i128) * (bj[r2][ln] as i64 as i128);
                }
            }
        }
    }
    c
}

/// the output terms sampled by the exactness checks: the ends, the middle and a few between
pub fn sample_ks(lc: usize, n: usize) -> Vec<usize> {
    let mut r = Rng(0x1120);
    let mut v = vec![0, 1, lc / 2, lc - 2, lc - 1];
    for _ in 0..n.saturating_sub(5) {
        v.push((r.next() % lc as u64) as usize);
    }
    v.sort_unstable();
    v.dedup();
    v
}

/// Compares an engine's weights with the reference at the sampled terms: the number of (term, weight, lane) values that
/// differ.
pub fn mismatches(out: &[[i64; LN]], a: &[V8], b: &[V8], p: &Plan, ks: &[usize]) -> usize {
    let mut bad = 0;
    for &k in ks {
        let want = naive_weights(a, b, p, k);
        for (qi, w) in want.iter().enumerate() {
            for ln in 0..LN {
                if out[k * p.nq + qi][ln] as i128 != w[ln] {
                    bad += 1;
                }
            }
        }
    }
    bad
}

// ---- engines ----

/// time of the stages an engine reports, seconds of thread CPU time
#[derive(Clone, Copy, Default, Debug)]
pub struct Stages {
    pub fwd: f64,
    pub pw: f64,
    pub inv: f64,
    /// the weights out of the transform's output: scale and round (float), CRT (ntt32), center (ntt64)
    pub post: f64,
}

pub trait Engine {
    fn name(&self) -> String;
    /// the digit width b needs a range or an accuracy this engine can claim for the plan
    fn feasible(&self, p: &Plan) -> bool;
    /// whether the plan wants an even digit count
    fn even(&self) -> bool {
        false
    }
    /// Forms the weights of the pair, [k nq + q] for k < lc, from the digit arrays [i t + r]. Returns the largest
    /// distance of a computed weight from its integer (0 where the engine is exact by construction), or infinity when
    /// a weight is not a number.
    fn conv(&mut self, p: &Plan, a: &[V8], b: &[V8], out: &mut Vec<[i64; LN]>, st: &mut Stages) -> f64;
}

// ---- timers ----

#[cfg(unix)]
#[repr(C)]
struct Timespec {
    sec: i64,
    nsec: i64,
}

#[cfg(unix)]
mod clock {
    extern "C" {
        fn clock_gettime(clk: i32, ts: *mut super::Timespec) -> i32;
    }

    #[cfg(target_os = "macos")]
    const CLOCK_THREAD_CPUTIME_ID: i32 = 16;
    #[cfg(not(target_os = "macos"))]
    const CLOCK_THREAD_CPUTIME_ID: i32 = 3;
    #[cfg(target_os = "macos")]
    const CLOCK_MONOTONIC: i32 = 6;
    #[cfg(not(target_os = "macos"))]
    const CLOCK_MONOTONIC: i32 = 1;

    fn now(clk: i32) -> f64 {
        let mut ts = super::Timespec { sec: 0, nsec: 0 };
        // SAFETY: ts is a valid timespec and clk a clock of the platform
        unsafe { clock_gettime(clk, &mut ts) };
        ts.sec as f64 + ts.nsec as f64 * 1e-9
    }

    pub fn cpu() -> f64 {
        now(CLOCK_THREAD_CPUTIME_ID)
    }

    pub fn wall() -> f64 {
        now(CLOCK_MONOTONIC)
    }
}

/// Windows has no fine thread CPU clock (GetThreadTimes ticks at 15.6 ms): both clocks are the performance counter, so
/// the runs are pinned to one core and the load is recorded.
#[cfg(not(unix))]
mod clock {
    use std::sync::OnceLock;
    use std::time::Instant;

    pub fn wall() -> f64 {
        static T0: OnceLock<Instant> = OnceLock::new();
        T0.get_or_init(Instant::now).elapsed().as_secs_f64()
    }

    pub fn cpu() -> f64 {
        wall()
    }
}

/// thread CPU time, seconds (wall time on Windows)
pub fn cpu() -> f64 {
    clock::cpu()
}

/// wall time, seconds
pub fn wall() -> f64 {
    clock::wall()
}

/// the median and the coefficient of variation (stddev / mean) of a sample
pub fn med_cv(v: &[f64]) -> (f64, f64) {
    let mut s = v.to_vec();
    s.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med = if s.len() % 2 == 1 {
        s[s.len() / 2]
    } else {
        0.5 * (s[s.len() / 2 - 1] + s[s.len() / 2])
    };
    let mean = s.iter().sum::<f64>() / s.len() as f64;
    let var = s.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / s.len() as f64;
    (med, if mean > 0.0 { var.sqrt() / mean } else { 0.0 })
}
