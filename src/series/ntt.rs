//! The 32-bit NTT behind the relaxed products of more than 2^13 terms.
//!
//! The convolution of two digit sequences is formed exactly modulo two primes (3 * 2^30 + 1 and 13 * 2^28 + 1) and
//! joined by Garner's CRT into the centered integer of the weight, which the plan keeps below 2^62 in magnitude. Rows
//! are 8 lanes of u32 (one digit sequence per slab: no pairing of two real sequences as in the FFT), the residues are
//! plain in [0, p), the twiddles are in Montgomery form, so a butterfly's product is one reduction of a 32 x 32 -> 64
//! bit multiply. The digit products are summed by weight in the frequency domain, lazily as the sums of the products'
//! high and low 16-bit halves, and reduced once per weight ([`crate::lane32`]).
//!
//! Every operation is integer, so every backend gives the same bits and none can be off by a rounding: there is no
//! check of the result and no fallback.
use crate::lane32::{Crt2, Dot, Mw, Prime, PRIMES, R};
use crate::simd::Simd;
use std::sync::OnceLock;

/// largest transform length: a pair of up to 2^LMAX_LOG2 terms, or an NTT tile pair
pub(super) const LMAX_LOG2: usize = 17;

/// the two primes
fn primes() -> &'static [Prime; 2] {
    static P: OnceLock<[Prime; 2]> = OnceLock::new();
    P.get_or_init(|| [Prime::new(PRIMES[0]), Prime::new(PRIMES[1])])
}

/// the twiddles w^k, k < L/2, in Montgomery form, of a primitive L-th root w, and of its inverse
pub(super) struct Tw {
    f: Vec<Mw>,
    i: Vec<Mw>,
}

fn twiddles(pi: usize, m: usize) -> &'static Tw {
    static T: [[OnceLock<Tw>; LMAX_LOG2 + 1]; 2] = [const { [const { OnceLock::new() }; LMAX_LOG2 + 1] }; 2];
    T[pi][m].get_or_init(|| {
        let pr = primes()[pi];
        let (p, l) = (pr.p as u64, 1u64 << m);
        let w = crate::lane32::pow_mod(pr.g as u64, (p - 1) / l, p);
        let wi = crate::lane32::pow_mod(w, l - 1, p);
        let table = |w: u64| -> Vec<Mw> {
            let mut v = Vec::with_capacity(l as usize / 2);
            let mut x = 1u64;
            for _ in 0..l / 2 {
                v.push(pr.mont(x));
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

/// the sizes of one convolution: digit sequences of la and lb rows (t digits each), weights q0..=2t-2 of the
/// la + lb - 1 output rows, transform length l (a power of two, at least la + lb - 1)
#[derive(Clone, Copy, Debug)]
pub(super) struct Shape {
    pub la: usize,
    pub lb: usize,
    pub t: usize,
    pub q0: usize,
    pub l: usize,
}

impl Shape {
    pub fn nq(&self) -> usize {
        2 * self.t - 1 - self.q0
    }
    pub fn lc(&self) -> usize {
        self.la + self.lb - 1
    }
}

/// The scratch of one convolution, which a thread keeps from one to the next.
#[derive(Default)]
pub(super) struct Scratch {
    xs: Vec<R>,
    ys: Vec<R>,
    vs: Vec<R>,
    res: Vec<R>,
    /// the digits of the two factors, t slabs of la and lb rows
    pub da: Vec<[i32; 8]>,
    pub db: Vec<[i32; 8]>,
    /// the weights of one output row
    wq: Vec<[i64; 8]>,
}

/// One forward butterfly stage of half-width h.
#[inline(always)]
fn dif_stage<S: Simd>(x: &mut [R], tw: &[Mw], p: u32, h: usize) {
    let step = x.len() / (2 * h);
    for g in x.chunks_exact_mut(2 * h) {
        let (lo, hi) = g.split_at_mut(h);
        for (k, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
            let (u, v) = (*a, *b);
            *a = S::ntt_add(&u, &v, p);
            *b = S::ntt_mulw(&S::ntt_sub(&u, &v, p), tw[k * step], p);
        }
    }
}

/// Forward DIF NTT of one slab of L rows (rows nz.. zero on input), output in bit-reversed order.
#[inline(always)]
fn ntt_dif<S: Simd>(x: &mut [R], tw: &[Mw], p: u32, nz: usize) {
    let l = x.len();
    // the first stage: b = a w where the partner row is zero, nothing where both are
    let h = l / 2;
    let (lo, hi) = x.split_at_mut(h);
    for (k, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
        if k + h >= nz {
            if k < nz {
                *b = S::ntt_mulw(a, tw[k], p);
            }
        } else {
            let (u, v) = (*a, *b);
            *a = S::ntt_add(&u, &v, p);
            *b = S::ntt_mulw(&S::ntt_sub(&u, &v, p), tw[k], p);
        }
    }
    let mut h = l / 4;
    while h >= 1 {
        dif_stage::<S>(x, tw, p, h);
        h /= 2;
    }
}

/// Inverse DIT NTT (unnormalized) of one slab, bit-reversed rows to natural rows.
#[inline(always)]
fn ntt_dit<S: Simd>(x: &mut [R], twi: &[Mw], p: u32) {
    let l = x.len();
    let mut h = 1;
    while h < l {
        let step = l / (2 * h);
        for g in x.chunks_exact_mut(2 * h) {
            let (lo, hi) = g.split_at_mut(h);
            for (k, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
                let t = S::ntt_mulw(b, twi[k * step], p);
                let u = *a;
                *a = S::ntt_add(&u, &t, p);
                *b = S::ntt_sub(&u, &t, p);
            }
        }
        h *= 2;
    }
}

/// The slabs' residues mod p (rows len.. zero), each transformed.
#[inline(always)]
fn load<S: Simd>(ds: &[[i32; 8]], len: usize, t: usize, l: usize, xs: &mut Vec<R>, p: u32, tw: &[Mw]) {
    xs.clear();
    xs.resize(t * l, [0; 8]);
    for (slab, d) in xs.chunks_exact_mut(l).zip(ds.chunks_exact(len)) {
        for (x, d) in slab.iter_mut().zip(d) {
            *x = std::array::from_fn(|ln| (d[ln] as u32).wrapping_add(((d[ln] >> 31) as u32) & p));
        }
        ntt_dif::<S>(slab, tw, p, len);
    }
}

/// The weights' spectra: vs[(q - q0) L + f] = sum_(r + r' = q) X_r\[f\] Y_r'\[f\] 2^-32, all frequencies.
#[inline(always)]
fn pointwise<S: Simd>(xs: &[R], ys: &[R], vs: &mut Vec<R>, sh: &Shape, k: &Dot) {
    let (t, q0, l) = (sh.t, sh.q0, sh.l);
    vs.clear();
    vs.resize(sh.nq() * l, [0; 8]);
    let mut xr = [[0u32; 8]; super::T_MAX];
    let mut yl = [[0u32; 8]; super::T_MAX];
    let mut yh = [[0u32; 8]; super::T_MAX];
    for f in 0..l {
        for r in 0..t {
            xr[r] = xs[r * l + f];
            let y = ys[r * l + f];
            yl[r] = std::array::from_fn(|ln| y[ln] & 0xffff);
            yh[r] = std::array::from_fn(|ln| y[ln] >> 16);
        }
        for q in q0..=2 * t - 2 {
            let (lo, hi) = (q.saturating_sub(t - 1), q.min(t - 1));
            vs[(q - q0) * l + f] = S::ntt_dot(&xr, &yl, &yh, lo, hi, q, k);
        }
    }
}

/// Test controls: a wrong twiddle (the forward table of the first prime) and Garner's second term dropped.
#[derive(Clone, Copy, Default, Debug)]
pub(super) struct Ctl {
    pub bad_twiddle: bool,
    pub no_garner: bool,
}

/// The weights C_q\[k\] = sum_(r + r' = q) sum_(i + j = k) a_r\[i\] b_r'\[j\] for q = q0..=2t-2 as centered integers, row
/// by row: `emit(k, w)` for k < rows, w\[q - q0\] the weights of output row k. The digits sc.da and sc.db are t slabs of
/// la and lb rows, the integers of at most 2^(b-1) in magnitude with t min(la, lb) 2^(2b-2) <= 2^62.
#[inline(always)]
pub(super) fn conv<S: Simd>(
    sc: &mut Scratch,
    sh: &Shape,
    ctl: Ctl,
    rows: usize,
    mut emit: impl FnMut(usize, &[[i64; 8]]),
) {
    let (t, l, nq) = (sh.t, sh.l, sh.nq());
    let m = l.trailing_zeros() as usize;
    assert!(l >= sh.lc() && l.is_power_of_two() && m <= LMAX_LOG2 && t <= super::T_MAX && rows <= sh.lc());
    let pr = primes();
    let Scratch {
        xs,
        ys,
        vs,
        res,
        da,
        db,
        wq,
    } = sc;
    for pi in 0..2 {
        let (p, tw) = (pr[pi].p, twiddles(pi, m));
        let bad;
        let fwd: &[Mw] = if ctl.bad_twiddle && pi == 0 && tw.f.len() > 1 {
            let mut v = tw.f.clone();
            v[1] = pr[pi].mont(5);
            bad = v;
            &bad
        } else {
            &tw.f
        };
        load::<S>(da, sh.la, t, l, xs, p, fwd);
        load::<S>(db, sh.lb, t, l, ys, p, fwd);
        pointwise::<S>(xs, ys, vs, sh, &Dot::new(&pr[pi]));
        for slab in vs.chunks_exact_mut(l) {
            ntt_dit::<S>(slab, &tw.i, p);
        }
        // the sums carry 2^-32 and the transform L: times 2^32 / L, one reduction by 2^64 / L
        let linv = crate::lane32::pow_mod(l as u64, p as u64 - 2, p as u64);
        let cs = pr[pi].mont((linv << 32) % p as u64);
        for row in vs.iter_mut() {
            *row = S::ntt_mulw(row, cs, p);
        }
        if pi == 0 {
            std::mem::swap(res, vs);
        }
    }
    let mut c = Crt2::new(&pr[0], &pr[1]);
    if ctl.no_garner {
        c.inv01 = [0, 0];
    }
    wq.clear();
    wq.resize(nq, [0; 8]);
    for k in 0..rows {
        for (qi, w) in wq.iter_mut().enumerate() {
            *w = S::ntt_crt2(&res[qi * l + k], &vs[qi * l + k], &c);
        }
        emit(k, wq);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simd::{for_each_available, Kernel};

    /// xorshift
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }

    /// the digits: random in [-2^(b-1), 2^(b-1)], or all at +2^(b-1) (the worst case)
    fn digits(rng: &mut Rng, len: usize, t: usize, b: u32, worst: bool) -> Vec<[i32; 8]> {
        let h = 1i64 << (b - 1);
        (0..t * len)
            .map(|_| {
                std::array::from_fn(|_| {
                    if worst {
                        h as i32
                    } else {
                        (rng.next() % (2 * h as u64 + 1)) as i64 as i32 - h as i32
                    }
                })
            })
            .collect()
    }

    /// the weights at output row k by their definition
    fn reference(da: &[[i32; 8]], db: &[[i32; 8]], sh: &Shape, k: usize) -> Vec<[i128; 8]> {
        let (t, nq) = (sh.t, sh.nq());
        let mut w = vec![[0i128; 8]; nq];
        for i in k.saturating_sub(sh.lb - 1)..=k.min(sh.la - 1) {
            let j = k - i;
            for r in 0..t {
                for r2 in 0..t {
                    let q = r + r2;
                    if q >= sh.q0 {
                        for ln in 0..8 {
                            w[q - sh.q0][ln] += da[r * sh.la + i][ln] as i128 * db[r2 * sh.lb + j][ln] as i128;
                        }
                    }
                }
            }
        }
        w
    }

    /// output rows to check: the ends, around the operands' lengths, and `extra` random ones
    fn sample(rng: &mut Rng, sh: &Shape, extra: usize) -> Vec<usize> {
        let lc = sh.lc();
        let mut v = vec![0, 1, sh.la - 1, sh.lb - 1, sh.la.min(sh.lb), lc / 2, lc - 2, lc - 1];
        v.extend((0..extra).map(|_| rng.next() as usize % lc));
        v.retain(|&k| k < lc);
        v
    }

    #[derive(Clone)]
    struct Mismatches {
        sh: Shape,
        b: u32,
        worst: bool,
        ctl: Ctl,
    }

    impl Kernel for Mismatches {
        type Output = usize;
        #[inline(always)]
        fn run<S: Simd>(self) -> usize {
            let sh = self.sh;
            let mut rng = Rng(0x9e37_79b9_7f4a_7c15 ^ (sh.l as u64) << 8 ^ sh.t as u64);
            let da = digits(&mut rng, sh.la, sh.t, self.b, self.worst);
            // worst case: the same sign everywhere, so the weights reach their bound
            let db = digits(&mut rng, sh.lb, sh.t, self.b, self.worst);
            let mut sc = Scratch {
                da,
                db,
                ..Scratch::default()
            };
            let nq = sh.nq();
            // a transform of many digits costs la t^2 per output by the definition: fewer random outputs
            let extra = if sh.t > 8 { 2 } else { 24 };
            let ks = sample(&mut rng, &sh, extra);
            // only the sampled rows are kept (all rows of 2^16 terms and 64 weights would take 512 MiB)
            let mut keep = ks.clone();
            keep.sort_unstable();
            keep.dedup();
            let mut rows = vec![[0i64; 8]; keep.len() * nq];
            conv::<S>(&mut sc, &sh, self.ctl, sh.lc(), |k, w| {
                if let Ok(i) = keep.binary_search(&k) {
                    rows[i * nq..(i + 1) * nq].copy_from_slice(w);
                }
            });
            let mut bad = 0;
            for k in ks {
                let i = keep.binary_search(&k).unwrap();
                let want = reference(&sc.da, &sc.db, &sh, k);
                for (qi, w) in want.iter().enumerate() {
                    for ln in 0..8 {
                        bad += (rows[i * nq + qi][ln] as i128 != w[ln]) as usize;
                    }
                }
            }
            bad
        }
    }

    /// the widest digits the weights allow: t min(la, lb) 2^(2b-2) < 2^62
    fn widest(t: usize, n: usize) -> u32 {
        (1..=30u32)
            .rev()
            .find(|&b| ((t * n) as f64).log2() + (2 * b - 2) as f64 + 1.0 < 63.0)
            .unwrap()
    }

    fn shape(la: usize, lb: usize, t: usize, q0: usize) -> Shape {
        Shape {
            la,
            lb,
            t,
            q0,
            l: (la + lb - 1).next_power_of_two(),
        }
    }

    fn all_backends(k: Mismatches) -> usize {
        for_each_available(k).into_iter().map(|(_, n)| n).sum()
    }

    #[test]
    fn exact_at_every_length() {
        for lg in 13..=17usize {
            let half = 1usize << (lg - 1);
            // la + lb - 1 from 2^(lg-1) + 1 to 2^lg - 1, and odd lengths
            for (la, lb, t, q0) in [
                (half, half, 4, 0),
                (half / 2 + 1, half / 2 + 1, 6, 3),
                (half - 1, half - 3, 5, 0),
                (half, 3, 4, 1),
            ] {
                let sh = shape(la, lb, t, q0);
                let b = widest(t, la.min(lb));
                for worst in [false, true] {
                    let bad = all_backends(Mismatches {
                        sh,
                        b,
                        worst,
                        ctl: Ctl::default(),
                    });
                    assert_eq!(bad, 0, "lg {lg} la {la} lb {lb} t {t} q0 {q0} b {b} worst {worst}");
                }
            }
        }
    }

    /// The digit counts of the planner's widest spread (16 times the default 32 bits, 512): t b <= 960 digits, which
    /// is 29 to 34 digits for double and quad-double lanes, 43 and 45 digits of 22 and 21 bits for octo-double at
    /// 2^13 and 2^16 terms, and 60 of 16 bits at the limit, with the weights at their bound
    const WIDE: [(usize, usize, usize, usize); 5] = [
        (8192, 8192, 29, 0),
        (8192, 8192, 34, 12),
        (8192, 8192, 43, 20),
        (8192, 8192, 60, 30),
        (65536, 65536, 45, 25),
    ];

    #[test]
    fn exact_at_the_widest_spread() {
        for (la, lb, t, q0) in WIDE {
            let sh = shape(la, lb, t, q0);
            let b = widest(t, la.min(lb));
            assert!((16..=24).contains(&b), "b {b} t {t}");
            for worst in [false, true] {
                let bad = all_backends(Mismatches {
                    sh,
                    b,
                    worst,
                    ctl: Ctl::default(),
                });
                assert_eq!(bad, 0, "la {la} lb {lb} t {t} q0 {q0} b {b} worst {worst}");
            }
        }
    }

    /// Controls: a wrong twiddle and a dropped Garner term must be caught by the same comparison.
    #[test]
    fn controls_are_caught() {
        let sh = shape(1 << 12, 1 << 12, 4, 0);
        let b = widest(sh.t, sh.la);
        for ctl in [
            Ctl {
                bad_twiddle: true,
                ..Ctl::default()
            },
            Ctl {
                no_garner: true,
                ..Ctl::default()
            },
        ] {
            for worst in [false, true] {
                let bad = all_backends(Mismatches { sh, b, worst, ctl });
                assert!(bad > 0, "control {ctl:?} worst {worst} not caught");
            }
        }
    }

    /// The same controls at the widest spread's digit counts.
    #[test]
    fn controls_are_caught_at_the_widest_spread() {
        for sh in [shape(8192, 8192, 43, 20), shape(8192, 8192, 60, 30)] {
            let b = widest(sh.t, sh.la);
            for ctl in [
                Ctl {
                    bad_twiddle: true,
                    ..Ctl::default()
                },
                Ctl {
                    no_garner: true,
                    ..Ctl::default()
                },
            ] {
                for worst in [false, true] {
                    let bad = all_backends(Mismatches { sh, b, worst, ctl });
                    assert!(bad > 0, "control {ctl:?} t {} worst {worst} not caught", sh.t);
                }
            }
        }
    }
}
