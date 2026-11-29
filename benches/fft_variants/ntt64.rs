//! NTT with the one 64-bit prime p = 2^64 - 2^32 + 1 (Goldilocks). Rows are 8 lanes of u64, one digit sequence per slab,
//! values canonical in [0, p). 2^64 = 2^32 - 1 and 2^96 = -1 mod p make the reduction of a 128-bit product two
//! subtractions and one 32 x 32 product. The weights' sums of products are accumulated as 128-bit sums of the products'
//! halves and reduced once per weight.
#![allow(dead_code)]

use crate::common::*;
use multidouble::native::V8;
use std::sync::OnceLock;

type R = [u64; 8];

pub const P: u64 = 0xFFFF_FFFF_0000_0001;
const EPS: u64 = 0xFFFF_FFFF;

#[inline(always)]
fn add1(a: u64, b: u64) -> u64 {
    let (s, c) = a.overflowing_add(b);
    let s = if c { s.wrapping_add(EPS) } else { s };
    if s >= P {
        s - P
    } else {
        s
    }
}

#[inline(always)]
fn sub1(a: u64, b: u64) -> u64 {
    let (d, c) = a.overflowing_sub(b);
    if c {
        d.wrapping_sub(EPS)
    } else {
        d
    }
}

/// hi 2^64 + lo mod p, canonical
#[inline(always)]
fn reduce128(lo: u64, hi: u64) -> u64 {
    let (hh, hl) = (hi >> 32, hi & EPS);
    let (t0, borrow) = lo.overflowing_sub(hh);
    let t0 = if borrow { t0.wrapping_sub(EPS) } else { t0 };
    let t1 = hl * EPS;
    let (r, carry) = t0.overflowing_add(t1);
    let r = if carry { r.wrapping_add(EPS) } else { r };
    if r >= P {
        r - P
    } else {
        r
    }
}

#[inline(always)]
fn mul1(a: u64, b: u64) -> u64 {
    let pd = a as u128 * b as u128;
    reduce128(pd as u64, (pd >> 64) as u64)
}

pub fn pow(mut a: u64, mut e: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            r = mul1(r, a);
        }
        a = mul1(a, a);
        e >>= 1;
    }
    r
}

/// 7 generates the group of units
const G: u64 = 7;

pub struct Tw {
    pub f: Vec<u64>,
    pub i: Vec<u64>,
}

fn twiddles(m: usize) -> &'static Tw {
    static T: [OnceLock<Tw>; 24] = [const { OnceLock::new() }; 24];
    T[m].get_or_init(|| {
        let l = 1u64 << m;
        let w = pow(G, (P - 1) / l);
        let wi = pow(w, l - 1);
        let table = |w: u64| -> Vec<u64> {
            let mut v = Vec::with_capacity(l as usize / 2);
            let mut x = 1u64;
            for _ in 0..l / 2 {
                v.push(x);
                x = mul1(x, w);
            }
            v
        };
        Tw {
            f: table(w),
            i: table(wi),
        }
    })
}

#[inline(always)]
fn mulw(a: &R, w: u64) -> R {
    std::array::from_fn(|l| mul1(a[l], w))
}

#[inline(always)]
fn add(a: &R, b: &R) -> R {
    std::array::from_fn(|l| add1(a[l], b[l]))
}

#[inline(always)]
fn sub(a: &R, b: &R) -> R {
    std::array::from_fn(|l| sub1(a[l], b[l]))
}

fn ntt_dif(x: &mut [R], tw: &[u64], nz: usize) {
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
                    *b = mulw(a, w);
                } else {
                    let (u, v) = (*a, *b);
                    *a = add(&u, &v);
                    *b = mulw(&sub(&u, &v), w);
                }
            }
        }
        first = false;
        h /= 2;
    }
}

fn ntt_dit(x: &mut [R], twi: &[u64]) {
    let l = x.len();
    let mut h = 1;
    while h < l {
        let step = l / (2 * h);
        for g in (0..l).step_by(2 * h) {
            let (lo, hi) = x[g..g + 2 * h].split_at_mut(h);
            for (k, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
                let t = mulw(b, twi[k * step]);
                let u = *a;
                *a = add(&u, &t);
                *b = sub(&u, &t);
            }
        }
        h *= 2;
    }
}

fn load(dig: &[V8], len: usize, t: usize, l: usize, xs: &mut Vec<R>, tw: &[u64]) {
    xs.clear();
    xs.resize(t * l, [0; 8]);
    for i in 0..len {
        for r in 0..t {
            let a = dig[i * t + r].to_array();
            xs[r * l + i] = std::array::from_fn(|ln| {
                let v = a[ln] as i64;
                if v < 0 {
                    P - (-v) as u64
                } else {
                    v as u64
                }
            });
        }
    }
    for slab in xs.chunks_exact_mut(l) {
        ntt_dif(slab, tw, len);
    }
}

fn pointwise(xs: &[R], ys: &[R], vs: &mut Vec<R>, p: &Plan) {
    let (t, q0, l) = (p.t, p.q0, p.l);
    vs.clear();
    vs.resize(p.nq * l, [0; 8]);
    let mut xt = [[0u64; 64]; 8];
    let mut yt = [[0u64; 64]; 8];
    for f in 0..l {
        for r in 0..t {
            let (x, y) = (xs[r * l + f], ys[r * l + f]);
            for ln in 0..8 {
                xt[ln][r] = x[ln];
                yt[ln][r] = y[ln];
            }
        }
        for q in q0..=2 * t - 2 {
            let (lo, hi) = (q.saturating_sub(t - 1), q.min(t - 1));
            let mut o = [0u64; 8];
            for ln in 0..8 {
                let (mut s0, mut s1) = (0u128, 0u128);
                for r in lo..=hi {
                    let pd = xt[ln][r] as u128 * yt[ln][q - r] as u128;
                    s0 += (pd as u64) as u128;
                    s1 += pd >> 64;
                }
                // s0 + s1 2^64, each sum under 2^70
                let a = reduce128(s0 as u64, (s0 >> 64) as u64);
                let b = reduce128(s1 as u64, (s1 >> 64) as u64);
                o[ln] = add1(a, mul1(b, EPS));
            }
            vs[(q - q0) * l + f] = o;
        }
    }
}

pub struct Ntt64 {
    xs: Vec<R>,
    ys: Vec<R>,
    vs: Vec<R>,
}

impl Ntt64 {
    pub fn new() -> Self {
        Ntt64 {
            xs: Vec::new(),
            ys: Vec::new(),
            vs: Vec::new(),
        }
    }
}

impl Engine for Ntt64 {
    fn name(&self) -> String {
        "ntt64".to_string()
    }
    fn feasible(&self, p: &Plan) -> bool {
        // the weights must lie in (-p/2, p/2)
        max_weight_log2(p) + 1.0 < 63.999
    }
    fn conv(&mut self, p: &Plan, a: &[V8], b: &[V8], out: &mut Vec<[i64; LN]>, st: &mut Stages) -> f64 {
        let (t, l, nq) = (p.t, p.l, p.nq);
        let tw = twiddles(l.trailing_zeros() as usize);
        let t0 = cpu();
        load(a, p.la, t, l, &mut self.xs, &tw.f);
        load(b, p.lb, t, l, &mut self.ys, &tw.f);
        let t1 = cpu();
        pointwise(&self.xs, &self.ys, &mut self.vs, p);
        let t2 = cpu();
        for slab in self.vs.chunks_exact_mut(l) {
            ntt_dit(slab, &tw.i);
        }
        let linv = pow(l as u64, P - 2);
        let t3 = cpu();
        out.resize(p.lc * nq, [0; LN]);
        for k in 0..p.lc {
            for qi in 0..nq {
                let row = mulw(&self.vs[qi * l + k], linv);
                out[k * nq + qi] = std::array::from_fn(|ln| {
                    let v = row[ln];
                    if v > P / 2 {
                        v.wrapping_sub(P) as i64
                    } else {
                        v as i64
                    }
                });
            }
        }
        let t4 = cpu();
        st.fwd += t1 - t0;
        st.pw += t2 - t1;
        st.inv += t3 - t2;
        st.post += t4 - t3;
        0.0
    }
}
