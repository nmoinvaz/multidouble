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
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock, PoisonError};

/// largest transform length: a pair of up to 2^LMAX_LOG2 terms, or an NTT tile pair (each square of a relaxed product to
/// order 2^21 in one transform)
pub(super) const LMAX_LOG2: usize = 20;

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

/// The scratch of the convolutions, one for the process: a convolution of 2^16 rows takes 300 MiB, and one of 2^20 rows
/// 16 times that, so the threads form the large ones one after the other, each on all of them (`par_for`), instead of
/// each keeping its own.
struct Scratch {
    /// 2 t slabs of l rows: the digits of the two factors, then their transforms; the second prime's weights replace them
    buf: Vec<R>,
    /// the first prime's weights, nq slabs
    res: Vec<R>,
}

static SCRATCH: Mutex<Scratch> = Mutex::new(Scratch {
    buf: Vec::new(),
    res: Vec::new(),
});

/// Where the digits of a convolution's two factors come from: t digits of each coefficient, formed again for each prime
/// rather than kept.
pub(super) trait Source: Sync {
    /// `put(i, d)` for the coefficients i0..i1 of factor `which` (0 the first, 1 the second): d[r] is digit r, the
    /// integer of at most 2^(b-1) in magnitude with t min(la, lb) 2^(2b-2) <= 2^62
    fn digits(&self, which: usize, i0: usize, i1: usize, put: &mut dyn FnMut(usize, &[[i32; 8]]));
}

/// Where the weights of the output rows go.
pub(super) trait Sink: Sync {
    /// the state of one thread's run of rows
    type Local;
    fn local(&self) -> Self::Local;
    /// the weights C_q\[k\] = sum_(r + r' = q) sum_(i + j = k) a_r\[i\] b_r'\[j\] for q = q0..=2t-2 as centered integers:
    /// w\[q - q0\] of output row k. Called once per row, rows of different threads at the same time.
    fn row(&self, local: &mut Self::Local, k: usize, w: &[[i64; 8]]);
}

/// A pointer to rows that the threads of one phase read and write at places of their own.
#[derive(Clone, Copy)]
struct Rows(*mut R);

// SAFETY: the phases of `conv` give each item its own slabs, columns or rows, and end before the next begins.
unsafe impl Send for Rows {}
unsafe impl Sync for Rows {}

impl Rows {
    /// the row i
    ///
    /// # Safety
    /// i is within the buffer, and no other thread uses the row at the same time.
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    unsafe fn at(self, i: usize) -> *mut R {
        unsafe { self.0.add(i) }
    }
}

/// the items i, i + 1, ... taken from the counter until n
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn drain(next: &AtomicUsize, n: usize, f: &impl Fn(usize)) {
    loop {
        let i = next.fetch_add(1, Ordering::Relaxed);
        if i >= n {
            break;
        }
        f(i);
    }
}

/// f(i) for every i < n, on up to `threads` threads, this one included, each taking the next item as it finishes one
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
fn par_for<S: Simd>(threads: usize, n: usize, f: impl Fn(usize) + Sync) {
    let next = AtomicUsize::new(0);
    let h = threads.min(n);
    if h <= 1 {
        return drain(&next, n, &f);
    }
    std::thread::scope(|sc| {
        for _ in 1..h {
            sc.spawn(|| {
                S::vectorize(
                    #[inline(always)]
                    || drain(&next, n, &f),
                )
            });
        }
        drain(&next, n, &f);
    });
}

/// coefficients per item of the digits' phase, frequencies per item of the pointwise phase, rows per item of the
/// output phase
const DIGITS_ITEM: usize = 1024;
const FREQ_ITEM: usize = 256;
const ROWS_ITEM: usize = 512;

/// One forward butterfly stage of half-width h.
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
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
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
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
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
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

/// Test controls: a wrong twiddle (the forward table of the first prime), Garner's second term dropped, and the last
/// frequency of every item of the pointwise phase left out (a wrong split of the work among threads).
#[derive(Clone, Copy, Default, Debug)]
pub(super) struct Ctl {
    pub bad_twiddle: bool,
    pub no_garner: bool,
    pub bad_split: bool,
}

/// The weights C_q\[k\] = sum_(r + r' = q) sum_(i + j = k) a_r\[i\] b_r'\[j\] for q = q0..=2t-2 as centered integers, row
/// by row: `sink.row(k, w)` for k < rows. The digits of `src` are t slabs of la and lb rows.
///
/// Per prime, the factors' digits are taken from the source as residues into the first t and the next t slabs, each
/// slab is transformed, the spectra of the weights replace them (frequency by frequency, after the inputs at that
/// frequency are read), and each is transformed back. The first prime's weights are kept in `res`. All of it on up to
/// `threads` threads, one convolution at a time.
#[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
#[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
pub(super) fn conv<S: Simd>(sh: &Shape, ctl: Ctl, rows: usize, threads: usize, src: &impl Source, sink: &impl Sink) {
    let (t, l, nq) = (sh.t, sh.l, sh.nq());
    let m = l.trailing_zeros() as usize;
    assert!(l >= sh.lc() && l.is_power_of_two() && m <= LMAX_LOG2 && t <= super::T_MAX && rows <= sh.lc());
    let mut guard = SCRATCH.lock().unwrap_or_else(PoisonError::into_inner);
    let Scratch { buf, res } = &mut *guard;
    // grown by a fresh allocation (the old contents are dead), so the old and new sizes are never held together
    for (v, n) in [(&mut *buf, 2 * t * l), (&mut *res, nq * l)] {
        if v.len() < n {
            drop(std::mem::take(v));
            *v = vec![[0; 8]; n];
        }
    }
    let (inp, first_p) = (Rows(buf.as_mut_ptr()), Rows(res.as_mut_ptr()));
    let lens = [sh.la, sh.lb];
    let pr = primes();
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
        // the digits of both factors: column ranges of the t slabs
        let chunks = [lens[0].div_ceil(DIGITS_ITEM), lens[1].div_ceil(DIGITS_ITEM)];
        par_for::<S>(
            threads,
            chunks[0] + chunks[1],
            #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
            #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
            |c| {
                let which = (c >= chunks[0]) as usize;
                let i0 = (c - which * chunks[0]) * DIGITS_ITEM;
                let i1 = (i0 + DIGITS_ITEM).min(lens[which]);
                src.digits(which, i0, i1, &mut |i: usize, d: &[[i32; 8]]| {
                    for (r, d) in d.iter().enumerate().take(t) {
                        // SAFETY: column i of factor `which`'s slabs belongs to this item
                        unsafe { *inp.at((which * t + r) * l + i) = d.map(|v| v as u32) };
                    }
                });
            },
        );
        // each slab: residues mod p, zero past the factor, transformed
        par_for::<S>(
            threads,
            2 * t,
            #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
            #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
            |s| {
                let len = lens[s / t];
                // SAFETY: slab s belongs to this item
                let slab = unsafe { std::slice::from_raw_parts_mut(inp.at(s * l), l) };
                let (head, tail) = slab.split_at_mut(len);
                for x in head.iter_mut() {
                    let d = *x;
                    *x = std::array::from_fn(|ln| d[ln].wrapping_add((((d[ln] as i32) >> 31) as u32) & p));
                }
                tail.fill([0; 8]);
                ntt_dif::<S>(slab, fwd, p, len);
            },
        );
        // the weights' spectra: vs[(q - q0) L + f] = sum_(r + r' = q) X_r\[f\] Y_r'\[f\] 2^-32, all frequencies
        let out = if pi == 0 { first_p } else { inp };
        let k = Dot::new(&pr[pi]);
        par_for::<S>(
            threads,
            l.div_ceil(FREQ_ITEM),
            #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
            #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
            |c| {
                let mut xr = [[0u32; 8]; super::T_MAX];
                let mut yl = [[0u32; 8]; super::T_MAX];
                let mut yh = [[0u32; 8]; super::T_MAX];
                let end = ((c + 1) * FREQ_ITEM - ctl.bad_split as usize).min(l);
                for f in c * FREQ_ITEM..end {
                    // SAFETY: frequency f of every slab belongs to this item; the inputs at f are read before
                    // the weights replace them
                    unsafe {
                        for r in 0..t {
                            xr[r] = *inp.at(r * l + f);
                            let y = *inp.at((t + r) * l + f);
                            yl[r] = std::array::from_fn(|ln| y[ln] & 0xffff);
                            yh[r] = std::array::from_fn(|ln| y[ln] >> 16);
                        }
                        for q in sh.q0..=2 * t - 2 {
                            let (lo, hi) = (q.saturating_sub(t - 1), q.min(t - 1));
                            *out.at((q - sh.q0) * l + f) = S::ntt_dot(&xr, &yl, &yh, lo, hi, q, &k);
                        }
                    }
                }
            },
        );
        // the sums carry 2^-32 and the transform L: times 2^32 / L, one reduction by 2^64 / L
        let linv = crate::lane32::pow_mod(l as u64, p as u64 - 2, p as u64);
        let cs = pr[pi].mont((linv << 32) % p as u64);
        par_for::<S>(
            threads,
            nq,
            #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
            #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
            |qi| {
                // SAFETY: slab qi of the weights belongs to this item
                let slab = unsafe { std::slice::from_raw_parts_mut(out.at(qi * l), l) };
                ntt_dit::<S>(slab, &tw.i, p);
                for row in slab.iter_mut() {
                    *row = S::ntt_mulw(row, cs, p);
                }
            },
        );
    }
    let mut c = Crt2::new(&pr[0], &pr[1]);
    if ctl.no_garner {
        c.inv01 = [0, 0];
    }
    let (first, second): (&[R], &[R]) = (&res[..nq * l], &buf[..nq * l]);
    par_for::<S>(
        threads,
        rows.div_ceil(ROWS_ITEM),
        #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
        #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
        |ch| {
            let mut local = sink.local();
            let mut wq = [[0i64; 8]; 2 * super::T_MAX];
            for k in ch * ROWS_ITEM..((ch + 1) * ROWS_ITEM).min(rows) {
                for (qi, w) in wq.iter_mut().enumerate().take(nq) {
                    *w = S::ntt_crt2(&first[qi * l + k], &second[qi * l + k], &c);
                }
                sink.row(&mut local, k, &wq[..nq]);
            }
        },
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simd::{for_each_available, Kernel};
    use std::sync::atomic::AtomicU64;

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

    /// digits held in memory: slab r of factor `which` at `r * len`
    struct Held<'a> {
        sh: &'a Shape,
        da: &'a [[i32; 8]],
        db: &'a [[i32; 8]],
    }

    impl Source for Held<'_> {
        fn digits(&self, which: usize, i0: usize, i1: usize, put: &mut dyn FnMut(usize, &[[i32; 8]])) {
            let (d, len) = if which == 0 {
                (self.da, self.sh.la)
            } else {
                (self.db, self.sh.lb)
            };
            let mut row = vec![[0i32; 8]; self.sh.t];
            for i in i0..i1 {
                for (r, x) in row.iter_mut().enumerate() {
                    *x = d[r * len + i];
                }
                put(i, &row);
            }
        }
    }

    /// the weights of the rows in `keep` (all of them when empty), each row's count, and a hash of every row
    struct Keep {
        nq: usize,
        keep: Vec<usize>,
        rows: Mutex<Vec<[i64; 8]>>,
        count: Vec<AtomicUsize>,
        hash: Vec<AtomicU64>,
    }

    impl Keep {
        fn new(sh: &Shape, rows: usize, keep: Vec<usize>) -> Keep {
            Keep {
                nq: sh.nq(),
                rows: Mutex::new(vec![[0; 8]; keep.len() * sh.nq()]),
                keep,
                count: (0..rows).map(|_| AtomicUsize::new(0)).collect(),
                hash: (0..rows).map(|_| AtomicU64::new(0)).collect(),
            }
        }
    }

    impl Sink for Keep {
        type Local = ();
        fn local(&self) {}
        fn row(&self, _: &mut (), k: usize, w: &[[i64; 8]]) {
            assert_eq!(w.len(), self.nq);
            self.count[k].fetch_add(1, Ordering::Relaxed);
            let h = w.iter().flatten().fold(0xcbf2_9ce4_8422_2325u64, |h, &v| {
                (h ^ v as u64).wrapping_mul(0x100_0000_01b3)
            });
            self.hash[k].store(h, Ordering::Relaxed);
            if let Ok(i) = self.keep.binary_search(&k) {
                self.rows.lock().unwrap()[i * self.nq..(i + 1) * self.nq].copy_from_slice(w);
            }
        }
    }

    /// The row hashes, which must not depend on the thread count.
    #[derive(Clone)]
    struct Mismatches {
        sh: Shape,
        b: u32,
        worst: bool,
        ctl: Ctl,
        threads: usize,
    }

    impl Kernel for Mismatches {
        type Output = (usize, Vec<u64>);
        #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
        #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
        fn run<S: Simd>(self) -> (usize, Vec<u64>) {
            let sh = self.sh;
            let mut rng = Rng(0x9e37_79b9_7f4a_7c15 ^ (sh.l as u64) << 8 ^ sh.t as u64);
            let da = digits(&mut rng, sh.la, sh.t, self.b, self.worst);
            // worst case: the same sign everywhere, so the weights reach their bound
            let db = digits(&mut rng, sh.lb, sh.t, self.b, self.worst);
            let nq = sh.nq();
            // a transform of many digits costs la t^2 per output by the definition: fewer random outputs
            let extra = if sh.t > 8 { 2 } else { 24 };
            let ks = sample(&mut rng, &sh, extra);
            // only the sampled rows are kept (all rows of 2^16 terms and 64 weights would take 512 MiB)
            let mut keep = ks.clone();
            keep.sort_unstable();
            keep.dedup();
            let rows = sh.lc();
            let out = Keep::new(&sh, rows, keep);
            conv::<S>(
                &sh,
                self.ctl,
                rows,
                self.threads,
                &Held {
                    sh: &sh,
                    da: &da,
                    db: &db,
                },
                &out,
            );
            let mut bad = 0;
            // every row once
            bad += out.count.iter().filter(|c| c.load(Ordering::Relaxed) != 1).count();
            let kept = out.rows.lock().unwrap();
            for k in ks {
                let i = out.keep.binary_search(&k).unwrap();
                let want = reference(&da, &db, &sh, k);
                for (qi, w) in want.iter().enumerate() {
                    for ln in 0..8 {
                        bad += (kept[i * nq + qi][ln] as i128 != w[ln]) as usize;
                    }
                }
            }
            (bad, out.hash.iter().map(|h| h.load(Ordering::Relaxed)).collect())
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

    /// the thread counts: one, and more than the items of the small phases
    const THREADS: [usize; 2] = [1, 5];

    /// the mismatches summed over the backends, at every thread count in `THREADS`; the row hashes of all
    /// of them must be equal
    fn all_backends(k: Mismatches) -> usize {
        let mut bad = 0;
        let mut first: Option<Vec<u64>> = None;
        for threads in THREADS {
            for (_, (n, h)) in for_each_available(Mismatches { threads, ..k.clone() }) {
                bad += n;
                match &first {
                    None => first = Some(h),
                    Some(f) => bad += (*f != h) as usize,
                }
            }
        }
        bad
    }

    /// whether QEMU (`MULTIDOUBLE_EMULATED`, set by CI), 32-bit targets and Windows take the smaller cases: software
    /// floating point runs the expansions about 300 times slower than native, the 64-bit modular products are several
    /// multiplies each on 32-bit targets, and the Windows runners are the slowest, so the largest cases alone outlast
    /// the CI job's limit
    fn small() -> bool {
        std::env::var_os("MULTIDOUBLE_EMULATED").is_some()
            || cfg!(any(target_pointer_width = "32", target_os = "windows"))
    }

    /// whether this is a debug build (the coverage job's), which takes the least cases that reach the same lines: the
    /// release builds check the rest
    const DEBUG: bool = cfg!(debug_assertions);

    #[test]
    fn exact_at_every_length() {
        let top = if DEBUG {
            14
        } else if small() {
            15
        } else {
            LMAX_LOG2
        };
        for lg in 13..=top {
            let half = 1usize << (lg - 1);
            // la + lb - 1 from 2^(lg-1) + 1 to 2^lg - 1, and odd lengths; past 2^17 rows the longest pair alone
            let cases = [
                (half, half, 4, 0),
                (half / 2 + 1, half / 2 + 1, 6, 3),
                (half - 1, half - 3, 5, 0),
                (half, 3, 4, 1),
            ];
            let n = if lg > 17 { 1 } else { cases.len() };
            for &(la, lb, t, q0) in &cases[..n] {
                let sh = shape(la, lb, t, q0);
                let b = widest(t, la.min(lb));
                for worst in [false, true] {
                    let bad = all_backends(Mismatches {
                        sh,
                        b,
                        worst,
                        ctl: Ctl::default(),
                        threads: 1,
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
        // the last case, of 2^16 x 2^16 terms, is left out where small, and the octo-double ones in a debug build
        let n = if DEBUG {
            2
        } else if small() {
            4
        } else {
            5
        };
        for (la, lb, t, q0) in WIDE[..n].iter().copied() {
            let sh = shape(la, lb, t, q0);
            let b = widest(t, la.min(lb));
            assert!((16..=24).contains(&b), "b {b} t {t}");
            for worst in [false, true] {
                let bad = all_backends(Mismatches {
                    sh,
                    b,
                    worst,
                    ctl: Ctl::default(),
                    threads: 1,
                });
                assert_eq!(bad, 0, "la {la} lb {lb} t {t} q0 {q0} b {b} worst {worst}");
            }
        }
    }

    /// Controls: a wrong twiddle, a dropped Garner term and a wrong split of the frequencies among threads must be caught
    /// by the same comparison.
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
            Ctl {
                bad_split: true,
                ..Ctl::default()
            },
        ] {
            for worst in [false, true] {
                let bad = all_backends(Mismatches {
                    sh,
                    b,
                    worst,
                    ctl,
                    threads: 1,
                });
                assert!(bad > 0, "control {ctl:?} worst {worst} not caught");
            }
        }
    }

    /// The same controls at the widest spread's digit counts.
    #[test]
    #[cfg_attr(
        debug_assertions,
        ignore = "release builds only: minutes in a debug build, and no line the others miss"
    )]
    fn controls_are_caught_at_the_widest_spread() {
        let shapes = [shape(8192, 8192, 43, 20), shape(8192, 8192, 60, 30)];
        // the second, at the digit limit, is left out where small
        for sh in &shapes[..if small() { 1 } else { 2 }] {
            let sh = *sh;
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
                Ctl {
                    bad_split: true,
                    ..Ctl::default()
                },
            ] {
                for worst in [false, true] {
                    let bad = all_backends(Mismatches {
                        sh,
                        b,
                        worst,
                        ctl,
                        threads: 1,
                    });
                    assert!(bad > 0, "control {ctl:?} t {} worst {worst} not caught", sh.t);
                }
            }
        }
    }
}
