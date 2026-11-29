//! The float FFT: series.rs's convolution of balanced digits (two real digit sequences per complex FFT, the weights'
//! spectra summed in the frequency domain, one inverse per weight pair) at a digit width b in place of 16, to any
//! transform length. The twiddles are exp(-2 pi i k / L) from the first octant, within one rounding of the exact ones.
#![allow(dead_code)]

use crate::common::*;
use multidouble::native::V8;
use std::sync::OnceLock;

/// a row of a slab: 8 lanes' real parts, then their imaginary parts
pub type C8 = [V8; 2];

#[inline(always)]
fn c0() -> C8 {
    [V8::zero(), V8::zero()]
}

pub struct Tables {
    pub tw: Vec<(f64, f64)>,
    pub rev: Vec<u32>,
}

fn sc(x: f64) -> (f64, f64) {
    let a = 2.0 * std::f64::consts::PI * x;
    (a.cos(), a.sin())
}

/// exp(-2 pi i k / l) for k < l / 2, the angle folded into the first octant (the fold's arguments are exact)
fn twiddle(k: usize, l: usize) -> (f64, f64) {
    let x = k as f64 / l as f64;
    let (c, s) = if x <= 0.125 {
        sc(x)
    } else if x <= 0.25 {
        let (c, s) = sc(0.25 - x);
        (s, c)
    } else if x <= 0.375 {
        let (c, s) = sc(x - 0.25);
        (-s, c)
    } else {
        let (c, s) = sc(0.5 - x);
        (-c, s)
    };
    (c, -s)
}

pub fn tables(m: usize) -> &'static Tables {
    static T: [OnceLock<Tables>; 24] = [const { OnceLock::new() }; 24];
    T[m].get_or_init(|| {
        let l = 1usize << m;
        Tables {
            tw: (0..l / 2).map(|k| twiddle(k, l)).collect(),
            rev: (0..l)
                .map(|i| {
                    if m == 0 {
                        0
                    } else {
                        (i.reverse_bits() >> (usize::BITS as usize - m)) as u32
                    }
                })
                .collect(),
        }
    })
}

/// in-place forward DIF FFT of one slab of L rows (rows nz.. zero on input); output in bit-reversed row order
fn fft_dif(x: &mut [C8], tb: &Tables, nz: usize) {
    let l = x.len();
    let mut h = l / 2;
    let mut first = true;
    while h >= 1 {
        let step = l / (2 * h);
        for g in (0..l).step_by(2 * h) {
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
        first = false;
        h /= 2;
    }
}

/// in-place inverse DIT FFT (unnormalized, conjugate twiddles) of one slab, bit-reversed rows to natural rows
fn ifft_dit(x: &mut [C8], tb: &Tables) {
    let l = x.len();
    let mut h = 1;
    while h < l {
        let step = l / (2 * h);
        for g in (0..l).step_by(2 * h) {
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

#[inline(always)]
fn unpack3(z: &C8, w: &C8) -> ([V8; 3], [V8; 3]) {
    let (zr, zi, wr, wi) = (z[0], z[1], w[0], w[1]);
    let (ei, oi) = (zi.sub(wi), wr.sub(zr));
    ([zr.add(wr), ei, ei.neg()], [zi.add(wi), oi, oi.neg()])
}

#[inline(always)]
fn unpack2(z: &C8, w: &C8) -> ([V8; 2], [V8; 2]) {
    let (zr, zi, wr, wi) = (z[0], z[1], w[0], w[1]);
    ([zr.add(wr), zi.sub(wi)], [zi.add(wi), wr.sub(zr)])
}

#[inline(always)]
fn cmac(ar: &mut V8, ai: &mut V8, x: &[V8; 3], y: &[V8; 2]) {
    *ar = x[0].fma(y[0], x[2].fma(y[1], *ar));
    *ai = x[0].fma(y[1], x[1].fma(y[0], *ai));
}

/// C_q = sum_(r + r' = q) X_r Y_r' for q = q0..=2t-2 at one frequency (series.rs's `conv`)
#[inline(always)]
fn conv(x: &[[V8; 3]], y: &[[V8; 2]], t: usize, q0: usize, c: &mut [V8]) {
    let qe = 2 * t - 2;
    let mut q = q0;
    while q < qe {
        let (lo, hi) = (q.saturating_sub(t - 1), q.min(t - 1));
        let (lo1, hi1) = ((q + 1).saturating_sub(t - 1), (q + 1).min(t - 1));
        let (mut ar, mut ai, mut br, mut bi) = (V8::zero(), V8::zero(), V8::zero(), V8::zero());
        if lo < lo1 {
            cmac(&mut ar, &mut ai, &x[lo], &y[q - lo]);
        }
        let mut p = y[q + 1 - lo1];
        for (xv, y0) in x[lo1..=hi].iter().zip(y[q - hi..=q - lo1].iter().rev()) {
            ar = xv[0].fma(y0[0], xv[2].fma(y0[1], ar));
            ai = xv[0].fma(y0[1], xv[1].fma(y0[0], ai));
            br = xv[0].fma(p[0], xv[2].fma(p[1], br));
            bi = xv[0].fma(p[1], xv[1].fma(p[0], bi));
            p = *y0;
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

/// a block's digits [i t + r] as t / 2 slabs of L rows (digit 2u in the real parts and 2u + 1 in the imaginary parts of
/// slab u), then each slab's forward FFT
fn load(dig: &[V8], len: usize, t: usize, l: usize, xs: &mut Vec<C8>, tb: &Tables) {
    xs.clear();
    xs.resize(t / 2 * l, c0());
    for i in 0..len {
        for u in 0..t / 2 {
            xs[u * l + i] = [dig[i * t + 2 * u], dig[i * t + 2 * u + 1]];
        }
    }
    for slab in xs.chunks_exact_mut(l) {
        fft_dif(slab, tb, len);
    }
}

pub struct Float {
    /// the digit width this engine is named for (the plan's b decides the run)
    pub b: i32,
    xs: Vec<C8>,
    ys: Vec<C8>,
    vs: Vec<C8>,
    xh: Vec<[V8; 3]>,
    yh: Vec<[V8; 2]>,
    cq: Vec<V8>,
}

impl Float {
    pub fn new(b: i32) -> Self {
        Float {
            b,
            xs: Vec::new(),
            ys: Vec::new(),
            vs: Vec::new(),
            xh: Vec::new(),
            yh: Vec::new(),
            cq: Vec::new(),
        }
    }
}

impl Engine for Float {
    fn name(&self) -> String {
        format!("float{}", self.b)
    }
    fn feasible(&self, _p: &Plan) -> bool {
        true
    }
    fn even(&self) -> bool {
        true
    }
    fn conv(&mut self, p: &Plan, a: &[V8], b: &[V8], out: &mut Vec<[i64; LN]>, st: &mut Stages) -> f64 {
        let (t, q0, l) = (p.t, p.q0, p.l);
        assert!(t % 2 == 0);
        let nqf = (2 * t - 1 - q0).div_ceil(2) * 2;
        let tb = tables(l.trailing_zeros() as usize);
        let t0 = cpu();
        load(a, p.la, t, l, &mut self.xs, tb);
        load(b, p.lb, t, l, &mut self.ys, tb);
        let t1 = cpu();
        self.vs.clear();
        self.vs.resize(nqf / 2 * l, c0());
        self.xh.resize(t, [V8::zero(); 3]);
        self.yh.resize(t, [V8::zero(); 2]);
        self.cq.resize(2 * nqf, V8::zero());
        for c in self.cq[2 * (2 * t - 1 - q0)..].iter_mut() {
            *c = V8::zero();
        }
        for f in 0..=l / 2 {
            let (pf, pg) = (tb.rev[f] as usize, tb.rev[(l - f) & (l - 1)] as usize);
            for u in 0..t / 2 {
                (self.xh[2 * u], self.xh[2 * u + 1]) = unpack3(&self.xs[u * l + pf], &self.xs[u * l + pg]);
                (self.yh[2 * u], self.yh[2 * u + 1]) = unpack2(&self.ys[u * l + pf], &self.ys[u * l + pg]);
            }
            conv(&self.xh, &self.yh, t, q0, &mut self.cq);
            for u in 0..nqf / 2 {
                let (er, ei, or, oi) = (
                    self.cq[4 * u],
                    self.cq[4 * u + 1],
                    self.cq[4 * u + 2],
                    self.cq[4 * u + 3],
                );
                let (rf, rg) = (u * l + pf, u * l + pg);
                if pf == pg {
                    self.vs[rf] = [er, or];
                } else {
                    self.vs[rf] = [er.sub(oi), ei.add(or)];
                    self.vs[rg] = [er.add(oi), or.sub(ei)];
                }
            }
        }
        let t2 = cpu();
        for slab in self.vs.chunks_exact_mut(l) {
            ifft_dit(slab, tb);
        }
        let t3 = cpu();
        // each unpacked spectrum was twice its value, so each product four times: the inverse is scaled by 1/(4L)
        let scv = V8::splat(0.25 / l as f64);
        let nq = p.nq;
        out.resize(p.lc * nq, [0; LN]);
        let mut frac = V8::zero();
        let mut bad = V8::zero().ne(V8::zero());
        for mi in 0..p.lc {
            for qi in 0..nq {
                let z = self.vs[qi / 2 * l + mi][qi % 2].mul(scv);
                let r = rnd(z);
                let e = z.sub(r).abs();
                bad = bad.or(e.ne(e));
                frac = frac.max(e);
                let ra = r.to_array();
                out[mi * nq + qi] = std::array::from_fn(|ln| ra[ln] as i64);
            }
        }
        let fr = if bad.bits() != 0 { f64::INFINITY } else { frac.hmax() };
        let t4 = cpu();
        st.fwd += t1 - t0;
        st.pw += t2 - t1;
        st.inv += t3 - t2;
        st.post += t4 - t3;
        fr
    }
}
