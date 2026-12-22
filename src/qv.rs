//! 8 lanes of quad-double: four `V8` registers (structure of arrays, part k of the 8 lanes in `c[k]`), with the
//! algorithms of the scalar `qd::QD` and bitwise the same results lane by lane, on every `v8` backend (AVX-512,
//! 2 x AVX2, 4 x SSE2, 4 x NEON, portable).
//!
//! The QD library's algorithms branch on the data in two places, and both are run here on all lanes with masks:
//! - the renormalization's second pass skips zero error terms. Written with a per-lane slot index k (the part being
//!   filled), each step is: `(t, e) = quick_two_sum(s[k], c); s[k] = t; s[k+1] = e; k += (e != 0);` with the
//!   five-part version's last step at k = 3 keeping only t (QD's `s3 += c4`). k is held as threshold masks
//!   (k >= 1, k >= 2, k >= 3) and the slots updated by selects; the zero test is the same `!=` as QD's.
//! - the accurate add merges the eight parts by magnitude. Each lane keeps its own read positions i, j (as f64) and
//!   output position k; every step reads `a[i]`, `b[j]` by selects, and lanes that have finished are frozen. The loop
//!   runs at most seven steps and stops early once all eight lanes are done.
//!
//! `QDotAcc` accumulates a sum of quad-double products, in the spirit of `dv::DDotAcc`: each product is expanded to
//! its partial products by order (a0b0; a0b1, a1b0 and the error of a0b0; ...; the O(eps^3) products by FMA, the
//! O(eps^4) ones dropped, as in the sloppy multiply), and level l of the accumulator (l = 0..3) sums the order-l
//! terms with error-free two-sums whose errors go to level l + 1; level 4 sums in plain f64 (Ogita-Rump-Oishi SumK,
//! per order). `finish` adds the five levels with qd + f64. The two-sum errors of adding into a running level sum are
//! relative to that sum, not to the terms, so the levels grow (level 3 to about n^1.5 2^-159 sum |a_i b_i|): a first
//! design that summed level 3 in plain f64, with those errors mixed into the per-term ones, gave errors growing
//! like n (72 u at n = 512, u = 2^-209). Here every running-sum error enters the next level by its own two-sum,
//! level 4 is the only plain sum, and the error is that of the dropped O(eps^4) partial products and of `finish`.
//! It costs about a third of a sloppy multiply plus a sloppy add.
use crate::dd::DD;
use crate::dual::dd_param;
use crate::dv::{quick_two_sum, two_prod, two_sum, DV};
use crate::qd::{mutate, QD};
use crate::simd::{self, Kernel, Simd};
use crate::v8::{Divisor, M8, V8};
use std::ops::{Add, Div, Mul, Neg, Sub};

// Inlining: the hot operations (renormalizations, sloppy add and multiply, times and plus f64, the accumulator) run
// through `Simd::hot`, forced inline on AVX2 and AVX-512 and left to the compiler on the other backends, and the
// renormalizations through `Simd::hot_renorm`, forced inline on NEON as well. The other large operations are never
// forced, and run inside `Simd::vectorize`, so that a copy the compiler keeps out of line still runs with the
// backend's instructions.

#[derive(Clone, Copy, Debug)]
pub struct QV<S: Simd> {
    pub c: [V8<S>; 4],
}

#[inline(always)]
fn three_sum<S: Simd>(a: V8<S>, b: V8<S>, c: V8<S>) -> (V8<S>, V8<S>, V8<S>) {
    let (t1, t2) = two_sum(a, b);
    let (a, t3) = two_sum(c, t1);
    let (b, c) = two_sum(t2, t3);
    (a, b, c)
}

#[inline(always)]
fn three_sum2<S: Simd>(a: V8<S>, b: V8<S>, c: V8<S>) -> (V8<S>, V8<S>) {
    let (t1, t2) = two_sum(a, b);
    let (a, t3) = two_sum(c, t1);
    (a, t2.add(t3))
}

#[inline(always)]
fn is_inf<S: Simd>(x: V8<S>) -> M8<S> {
    x.abs().eq(V8::splat(f64::INFINITY))
}

/// QD's renormalization of four parts, all lanes (see the module doc)
#[inline(always)]
pub fn renorm4<S: Simd>(c0: V8<S>, c1: V8<S>, c2: V8<S>, c3: V8<S>) -> [V8<S>; 4] {
    S::hot_renorm(
        #[inline(always)]
        || {
            let z = V8::zero();
            let inf = is_inf(c0);
            let (o0, o1, o2, o3) = (c0, c1, c2, c3);
            let (s, c3) = quick_two_sum(c2, c3);
            let (s, c2) = quick_two_sum(c1, s);
            let (c0, c1) = if mutate::on(mutate::RENORM_P1) {
                (c0.add(s), z)
            } else {
                quick_two_sum(c0, s)
            };
            // second pass: slots s0..s3, k >= 1 where c1 != 0
            let (mut s0, mut s1, mut s2, mut s3) = (c0, c1, z, z);
            // k1 hidden from the optimizer (`Simd::opaque`), so that the masks built from it stay
            // bitwise operations on NEON
            let k1 = c1.ne(z).opaque();
            // step c2 (k in {0, 1})
            let (t, e) = quick_two_sum(k1.sel(s1, s0), c2);
            s0 = k1.sel(s0, t);
            s1 = k1.sel(t, e);
            s2 = k1.sel(e, s2);
            let ne = e.ne(z);
            let (ka, kb) = if mutate::on(mutate::QV_RENORM_MASK) {
                (k1, k1)
            } else {
                (k1.or(ne), k1.and(ne))
            };
            // step c3 (k in {0, 1, 2}): k >= 1 is ka, k >= 2 is kb
            let (t, e) = quick_two_sum(kb.sel(s2, ka.sel(s1, s0)), c3);
            s0 = ka.sel(s0, t);
            s1 = kb.sel(s1, ka.sel(t, e));
            s2 = kb.sel(t, ka.sel(e, s2));
            s3 = kb.sel(e, s3);
            [inf.sel(o0, s0), inf.sel(o1, s1), inf.sel(o2, s2), inf.sel(o3, s3)]
        },
    )
}

/// `qd::grow_expansion` on all lanes
#[inline(always)]
fn grow_expansion<S: Simd>(e: &mut [V8<S>; 8], m: usize, b: V8<S>) {
    let mut q = b;
    for x in e.iter_mut().take(m) {
        let (s, h) = two_sum(q, *x);
        *x = h;
        q = s;
    }
    e[m] = q;
}

/// `qd::renorm4_any` on all lanes, bitwise the same per lane: `renorm4` of the parts where that is exact and normalized
/// or the parts are not all finite, `renorm4` of their Grow-Expansion elsewhere
#[inline(always)]
pub fn renorm4_any<S: Simd>(c0: V8<S>, c1: V8<S>, c2: V8<S>, c3: V8<S>) -> [V8<S>; 4] {
    let z = V8::zero();
    let c = [c0, c1, c2, c3];
    // Grow-Expansion adds c0 + c1 first, which can overflow near f64::MAX where renorm4 does not
    let lead = V8::splat(f64::from_bits((1023 + 1000) << 52)).gt(c0.abs());
    // parts below 2^1000 that each absorb the next, the lower three nonzero: then |c_(k+1)| <= ulp(c_k) / 2 <= 2^-53
    // |c_k|, so they pass the ladder and normalization tests below, and every quick two-sum of renorm4's two passes
    // returns its operands, so renorm4 would return c bit for bit
    let fixed = (0..3).fold(lead, |m, k| m.and(c[k].add(c[k + 1]).eq(c[k])).and(c[k + 1].ne(z)));
    if !mutate::on(mutate::RENORM_P1) && fixed.bits() == 0xff {
        return c;
    }
    let r = renorm4(c0, c1, c2, c3);
    let h = V8::splat(0.5 * f64::EPSILON);
    let normal = (0..3).fold(z.eq(z), |m, k| m.and(h.mul(r[k].abs()).ge(r[k + 1].abs())));
    // |c_(k+1)| 2^53 <= |c_k|: exact, where 2^-53 |c_k| may round as a subnormal; NaN fails it
    let p53 = V8::splat(f64::from_bits((1023 + 53) << 52));
    let below = |a: V8<S>, b: V8<S>| a.abs().ge(b.abs().mul(p53));
    let ladder = lead.and(below(c0, c1)).and(below(c1, c2)).and(below(c2, c3));
    // on the ladder renorm4's quick two-sums are exact (any_order's module doc): no Grow-Expansion
    if ladder.and(normal).bits() == 0xff {
        return r;
    }
    let inf = V8::splat(f64::INFINITY);
    let finite = inf
        .gt(c0.abs())
        .and(inf.gt(c1.abs()))
        .and(inf.gt(c2.abs()))
        .and(inf.gt(c3.abs()));
    let mut e = [z; 8];
    e[0] = c0;
    for (m, c) in [c1, c2, c3].into_iter().enumerate() {
        grow_expansion(&mut e, m + 1, c);
    }
    let g = renorm4(e[3], e[2], e[1], e[0]);
    for (k, x) in r.into_iter().enumerate() {
        grow_expansion(&mut e, 4 + k, x.neg());
    }
    let exact = e.iter().fold(normal, |m, x| m.and(x.eq(z)));
    let keep = exact.or(finite.not());
    std::array::from_fn(|k| keep.sel(r[k], g[k]))
}

/// t added into level l of the lanes' levels s, as `qd`'s `dep`
#[inline(always)]
fn dep<S: Simd, const K: usize>(s: &mut [V8<S>; K], l: usize, t: V8<S>) {
    let mut e = t;
    for m in l..K - 1 {
        (s[m], e) = two_sum(s[m], e);
    }
    s[K - 1] = s[K - 1].add(e);
}

/// r - b q in M = 2 to 5 levels on every lane, renormalized, as `qd`'s `sub_mul_f`
#[inline(always)]
fn sub_mul_f<S: Simd, const M: usize>(r: &[V8<S>; 4], b: &[V8<S>; 4], q: V8<S>) -> [V8<S>; 4] {
    let k = if M == 5 { 4 } else { M - 1 };
    let mut s = [V8::zero(); M];
    let (mut t, mut e) = ([V8::zero(); 4], [V8::zero(); 4]);
    for i in 0..k {
        let (p, pe) = two_prod(b[i], q);
        (s[i], t[i]) = two_sum(r[i], p.neg());
        e[i] = pe.neg();
    }
    if M < 5 {
        s[k] = b[k].neg().fma(q, r[k]);
    }
    for l in 0..k {
        dep(&mut s, l + 1, t[l]);
        dep(&mut s, l + 1, e[l]);
    }
    let mut c = [V8::zero(); 5];
    c[..M].copy_from_slice(&s);
    if M == 5 {
        renorm5(c[0], c[1], c[2], c[3], c[4])
    } else {
        renorm4(c[0], c[1], c[2], c[3])
    }
}

/// the leading part of r - b q on every lane, as `qd`'s `sub_mul_f_lead`
#[inline(always)]
fn sub_mul_f_lead<S: Simd>(r: &[V8<S>; 4], b: &[V8<S>; 4], q: V8<S>) -> V8<S> {
    b[0].neg().fma(q, r[0]).add(b[1].neg().fma(q, r[1]))
}

/// QD's renormalization of five parts to four, all lanes (see the module doc)
#[inline(always)]
pub fn renorm5<S: Simd>(c0: V8<S>, c1: V8<S>, c2: V8<S>, c3: V8<S>, c4: V8<S>) -> [V8<S>; 4] {
    S::hot_renorm(
        #[inline(always)]
        || {
            let z = V8::zero();
            let inf = is_inf(c0);
            let (o0, o1, o2, o3) = (c0, c1, c2, c3);
            let (s, c4) = quick_two_sum(c3, c4);
            let (s, c3) = quick_two_sum(c2, s);
            let (s, c2) = quick_two_sum(c1, s);
            let (c0, c1) = if mutate::on(mutate::RENORM_P1) {
                (c0.add(s), z)
            } else {
                quick_two_sum(c0, s)
            };
            let (mut s0, mut s1, mut s2, mut s3) = (c0, c1, z, z);
            // k1 hidden from the optimizer (`Simd::opaque`), so that the masks built from it stay
            // bitwise operations on NEON
            let k1 = c1.ne(z).opaque();
            // step c2 (k in {0, 1})
            let (t, e) = quick_two_sum(k1.sel(s1, s0), c2);
            s0 = k1.sel(s0, t);
            s1 = k1.sel(t, e);
            s2 = k1.sel(e, s2);
            let ne = e.ne(z);
            let (ka, kb) = if mutate::on(mutate::QV_RENORM_MASK) {
                (k1, k1)
            } else {
                (k1.or(ne), k1.and(ne))
            };
            // step c3 (k in {0, 1, 2})
            let (t, e) = quick_two_sum(kb.sel(s2, ka.sel(s1, s0)), c3);
            s0 = ka.sel(s0, t);
            s1 = kb.sel(s1, ka.sel(t, e));
            s2 = kb.sel(t, ka.sel(e, s2));
            s3 = kb.sel(e, s3);
            let ne = e.ne(z);
            let (ka, kb, kc) = (ka.or(ne), kb.or(ka.and(ne)), kb.and(ne));
            // step c4 (k in {0..3}; at k = 3 only the sum is kept)
            let (t, e) = quick_two_sum(kc.sel(s3, kb.sel(s2, ka.sel(s1, s0))), c4);
            s0 = ka.sel(s0, t);
            s1 = kb.sel(s1, ka.sel(t, e));
            s2 = kc.sel(s2, kb.sel(t, ka.sel(e, s2)));
            s3 = kc.sel(t, kb.sel(e, s3));
            [inf.sel(o0, s0), inf.sel(o1, s1), inf.sel(o2, s2), inf.sel(o3, s3)]
        },
    )
}

/// a0 b3 + a1 b2 + a2 b1 + a3 b0 by FMA in QD's order (as qd::eps3)
#[inline(always)]
fn eps3<S: Simd>(a: &[V8<S>; 4], b: &[V8<S>; 4]) -> V8<S> {
    a[3].fma(b[0], a[2].fma(b[1], a[1].fma(b[2], a[0].mul(b[3]))))
}

/// a1 b3 + a2 b2 + a3 b1 by FMA in QD's order (as qd::eps4)
#[inline(always)]
fn eps4<S: Simd>(a: &[V8<S>; 4], b: &[V8<S>; 4]) -> V8<S> {
    a[3].fma(b[1], a[2].fma(b[2], a[1].mul(b[3])))
}

impl<S: Simd> QV<S> {
    #[inline(always)]
    pub fn zero() -> Self {
        QV { c: [V8::zero(); 4] }
    }
    #[inline(always)]
    pub fn splat(x: QD) -> Self {
        QV { c: x.x.map(V8::splat) }
    }
    #[inline(always)]
    pub fn splat_f(x: f64) -> Self {
        let z = V8::zero();
        QV {
            c: [V8::splat(x), z, z, z],
        }
    }
    #[inline(always)]
    pub fn splat_dd(x: DD) -> Self {
        let z = V8::zero();
        QV {
            c: [V8::splat(x.hi), V8::splat(x.lo), z, z],
        }
    }
    /// exact
    #[inline(always)]
    pub fn from_dv(x: DV<S>) -> Self {
        let z = V8::zero();
        QV { c: [x.hi, x.lo, z, z] }
    }
    /// double-double, to about 2^-106 relative (as QD::to_dd)
    #[inline(always)]
    pub fn to_dv(self) -> DV<S> {
        let (h, l) = quick_two_sum(self.c[0], self.c[1].add(self.c[2].add(self.c[3])));
        DV { hi: h, lo: l }
    }
    /// nearest f64 (as QD::to_f64: a zero tail leaves the leading part as it is, so a zero keeps its sign)
    #[inline(always)]
    pub fn to_v8(self) -> V8<S> {
        let t = self.c[1].add(self.c[2].add(self.c[3]));
        t.eq(V8::zero()).sel(self.c[0], self.c[0].add(t))
    }
    /// from the four parts' arrays (8 values each), the parts as they are: largest first, as the arithmetic returns
    /// them (`QD::new` takes them in any order)
    #[inline(always)]
    pub fn load(c: [&[f64]; 4]) -> Self {
        QV {
            c: [V8::load(c[0]), V8::load(c[1]), V8::load(c[2]), V8::load(c[3])],
        }
    }
    /// into the four parts' arrays (8 values each)
    #[inline(always)]
    pub fn store(self, c: [&mut [f64]; 4]) {
        let [c0, c1, c2, c3] = c;
        self.c[0].store(c0);
        self.c[1].store(c1);
        self.c[2].store(c2);
        self.c[3].store(c3);
    }
    #[inline(always)]
    pub fn from_lanes(x: &[QD; 8]) -> Self {
        let mut c = [[0.0f64; 8]; 4];
        for (j, q) in x.iter().enumerate() {
            for k in 0..4 {
                c[k][j] = q.x[k];
            }
        }
        QV {
            c: [
                V8::from_array(c[0]),
                V8::from_array(c[1]),
                V8::from_array(c[2]),
                V8::from_array(c[3]),
            ],
        }
    }
    #[inline(always)]
    pub fn lane(self, j: usize) -> QD {
        QD {
            x: [
                self.c[0].to_array()[j],
                self.c[1].to_array()[j],
                self.c[2].to_array()[j],
                self.c[3].to_array()[j],
            ],
        }
    }
    pub fn lanes(self) -> [QD; 8] {
        let a = [
            self.c[0].to_array(),
            self.c[1].to_array(),
            self.c[2].to_array(),
            self.c[3].to_array(),
        ];
        std::array::from_fn(|j| QD {
            x: [a[0][j], a[1][j], a[2][j], a[3][j]],
        })
    }
    /// all lanes = lane j
    #[inline(always)]
    pub fn bcast(self, j: usize) -> Self {
        QV {
            c: self.c.map(|v| v.bcast(j)),
        }
    }
    /// |leading part|
    #[inline(always)]
    pub fn abs_hi(self) -> V8<S> {
        self.c[0].abs()
    }
    #[inline]
    pub fn abs(self) -> Self {
        S::vectorize(
            #[inline(always)]
            || {
                let neg = V8::zero().gt(self.c[0]);
                let n = -self;
                QV {
                    c: [0, 1, 2, 3].map(|k| neg.sel(n.c[k], self.c[k])),
                }
            },
        )
    }
    /// times a power of two b (`dd::is_pwr2`): every part scaled, exact barring overflow and underflow
    #[inline(always)]
    pub fn mul_pwr2(self, b: f64) -> Self {
        debug_assert!(crate::dd::is_pwr2(b), "mul_pwr2: {b} is not a power of two");
        let b = V8::splat(b);
        QV {
            c: self.c.map(|v| v.mul(b)),
        }
    }

    // ---------------------------------------------------------------------------------------------------------
    // additions
    // ---------------------------------------------------------------------------------------------------------

    /// the sloppy add (the default `+`), as QD::sloppy_add
    #[inline(always)]
    pub fn sloppy_add(self, b: Self) -> Self {
        S::hot(
            #[inline(always)]
            || {
                let (a, b) = (self.c, b.c);
                let (s0, t0) = two_sum(a[0], b[0]);
                let t0 = if mutate::on(mutate::SLOPPY_ADD_T0) {
                    V8::zero()
                } else {
                    t0
                };
                let (s1, t1) = two_sum(a[1], b[1]);
                let (s2, t2) = two_sum(a[2], b[2]);
                let (s3, t3) = two_sum(a[3], b[3]);
                let (s1, t0) = two_sum(s1, t0);
                let (s2, t0, t1) = three_sum(s2, t0, t1);
                let (s3, t0) = three_sum2(s3, t0, t2);
                let t0 = t0.add(t1).add(t3);
                QV {
                    c: renorm5(s0, s1, s2, s3, t0),
                }
            },
        )
    }

    /// the accurate merge add, as QD::ieee_add (QD's algorithm with its last part u + v when all parts are read with
    /// three emitted, and its accumulator kept as a fifth term when four are emitted first; see QD::ieee_add)
    #[inline]
    pub fn ieee_add(self, b: Self) -> Self {
        S::vectorize(
            #[inline(always)]
            || {
                let (a, b) = (self.c, b.c);
                let z = V8::zero();
                let one = V8::splat(1.0);
                let four = V8::splat(4.0);
                let gt = |x: V8<S>, y: V8<S>| {
                    if mutate::on(mutate::IEEE_ADD_ORDER) {
                        y.abs().gt(x.abs())
                    } else {
                        x.abs().gt(y.abs())
                    }
                };
                // a's and b's parts not yet read, as queues: qa[0] is a[i], the next part of a, and qb[0] is b[j]. A
                // read shifts its queue and fills it with zeros.
                let shift =
                    |q: [V8<S>; 4], m: M8<S>| [m.sel(q[1], q[0]), m.sel(q[2], q[1]), m.sel(q[3], q[2]), m.sel(z, q[3])];
                // the first two parts
                let ta = gt(a[0], b[0]);
                let u = ta.sel(a[0], b[0]);
                let mut i = ta.sel(one, z);
                let mut j = ta.sel(z, one);
                let mut qa = shift(a, ta);
                let mut qb = shift(b, ta.not());
                let (ha, hb) = (qa[0], qb[0]);
                let ta = gt(ha, hb);
                let v = ta.sel(ha, hb);
                i = i.add_where(ta, one);
                j = j.add_where(ta.not(), one);
                qa = shift(qa, ta);
                qb = shift(qb, ta.not());
                let (mut u, mut v) = quick_two_sum(u, v);
                // the parts emitted, last in x[3]: an emission shifts x left, so a lane's k parts end in x[4 - k..]
                let mut x = [z; 4];
                let mut k = z;
                let mut done = z.ne(z); // all false
                for it in 0..7 {
                    let ea = i.ge(four);
                    let eb = j.ge(four);
                    // all parts read: the lane stops, and u, v are placed after its parts below
                    done = done.or(ea.and(eb));
                    let act = done.not();
                    // the next part by magnitude
                    let ha = if mutate::on(mutate::QV_IEEE_HEAD) { qa[1] } else { qa[0] };
                    let hb = qb[0];
                    let take_a = ea.not().and(eb.or(gt(ha, hb)));
                    let t = take_a.sel(ha, hb);
                    let (sa, sb) = (act.and(take_a), act.and(take_a.not()));
                    i = i.add_where(sa, one);
                    j = j.add_where(sb, one);
                    qa = shift(qa, sa);
                    qb = shift(qb, sb);
                    // quick_three_accum(u, v, t)
                    let (s, bb) = two_sum(v, t);
                    let (s, aa) = two_sum(u, s);
                    let za = aa.ne(z);
                    let zb = bb.ne(z);
                    let both = za.and(zb);
                    u = act.sel(both.sel(aa, s), u);
                    v = act.sel(zb.sel(bb, aa), v);
                    let ret = both.sel(s, z);
                    // a part that does not fit: x[k++] = ret
                    let w = act.and_ne(ret, z);
                    x = [
                        w.sel(x[1], x[0]),
                        w.sel(x[2], x[1]),
                        w.sel(x[3], x[2]),
                        w.sel(ret, x[3]),
                    ];
                    k = k.add_where(w, one);
                    done = done.or(k.ge(four));
                    // a lane stops after four emissions or eight reads, so not before the fourth step
                    if it >= 3 && done.bits() == 0xff {
                        break;
                    }
                }
                // every lane has stopped. A lane that read every part with k < 4 emitted has x[k] = u, x[k + 1] = v
                // (k < 3), or x[3] = u and v as a fifth term (k = 3), as QD::ieee_add.
                let (k0, k1, k2, k3) = (k.eq(z), k.eq(one), k.eq(V8::splat(2.0)), k.eq(V8::splat(3.0)));
                let full = k.ge(four);
                let x = [
                    k0.sel(u, k1.sel(x[3], k2.sel(x[2], k3.sel(x[1], x[0])))),
                    k0.sel(v, k1.sel(u, k2.sel(x[3], k3.sel(x[2], x[1])))),
                    k0.sel(z, k1.sel(v, k2.sel(u, k3.sel(x[3], x[2])))),
                    k0.sel(z, k1.sel(z, k2.sel(v, k3.sel(u, x[3])))),
                ];
                // lanes that emitted four parts: u, v and the parts not read, a's first, in order, form a fifth term
                // (QD::ieee_add); the others have read every part
                let mut e = v;
                for m in 0..4 {
                    e = e.add_where(V8::splat(4.0 - m as f64).gt(i), qa[m]);
                }
                for m in 0..4 {
                    e = e.add_where(V8::splat(4.0 - m as f64).gt(j), qb[m]);
                }
                let fifth = full.sel(u.add(e), k3.sel(v, z));
                let five = full.or(k3);
                let r4 = renorm4(x[0], x[1], x[2], x[3]);
                if five.bits() == 0 {
                    return QV { c: r4 };
                }
                let r5 = renorm5(x[0], x[1], x[2], x[3], fifth);
                QV {
                    c: [
                        five.sel(r5[0], r4[0]),
                        five.sel(r5[1], r4[1]),
                        five.sel(r5[2], r4[2]),
                        five.sel(r5[3], r4[3]),
                    ],
                }
            },
        )
    }

    #[inline]
    pub fn ieee_sub(self, b: Self) -> Self {
        self.ieee_add(-b)
    }

    /// qd + exact f64 vector, as QD::add_f
    #[inline(always)]
    pub fn add_v(self, b: V8<S>) -> Self {
        S::hot(
            #[inline(always)]
            || self.plus_v(b),
        )
    }
    /// self + b, the step of `add_v`, inlined where it is used (`QDotAcc::finish` runs its four as one step)
    #[inline(always)]
    fn plus_v(&self, b: V8<S>) -> Self {
        let a = self.c;
        let (c0, e) = two_sum(a[0], b);
        let e = if mutate::on(mutate::ADD_F_E) { V8::zero() } else { e };
        let (c1, e) = two_sum(a[1], e);
        let (c2, e) = two_sum(a[2], e);
        let (c3, e) = two_sum(a[3], e);
        QV {
            c: renorm5(c0, c1, c2, c3, e),
        }
    }
    #[inline(always)]
    pub fn add_f(self, b: f64) -> Self {
        self.add_v(V8::splat(b))
    }

    /// qd + dd, as QD::add_dd
    #[inline]
    pub fn add_dv(self, b: DV<S>) -> Self {
        S::vectorize(
            #[inline(always)]
            || {
                let a = self.c;
                let (s0, t0) = two_sum(a[0], b.hi);
                let (s1, t1) = two_sum(a[1], b.lo);
                let t1 = if mutate::on(mutate::ADD_DD_T1) { V8::zero() } else { t1 };
                let (s1, t0) = two_sum(s1, t0);
                let (s2, t0, t1) = three_sum(a[2], t0, t1);
                let (s3, t0) = two_sum(t0, a[3]);
                let t0 = t0.add(t1);
                QV {
                    c: renorm5(s0, s1, s2, s3, t0),
                }
            },
        )
    }

    // ---------------------------------------------------------------------------------------------------------
    // multiplications
    // ---------------------------------------------------------------------------------------------------------

    /// times an exact f64 vector, as QD::mul_f
    #[inline(always)]
    pub fn mul_v(self, b: V8<S>) -> Self {
        S::hot(
            #[inline(always)]
            || {
                let a = self.c;
                let (p0, q0) = two_prod(a[0], b);
                let (p1, q1) = two_prod(a[1], b);
                let q1 = if mutate::on(mutate::MUL_F_Q1) { V8::zero() } else { q1 };
                let (p2, q2) = two_prod(a[2], b);
                let p3 = a[3].mul(b);
                let s0 = p0;
                let (s1, s2) = two_sum(q0, p1);
                let (s2, q1, p2) = three_sum(s2, q1, p2);
                let (q1, q2) = three_sum2(q1, q2, p3);
                let s3 = q1;
                let s4 = q2.add(p2);
                QV {
                    c: renorm5(s0, s1, s2, s3, s4),
                }
            },
        )
    }
    #[inline(always)]
    pub fn mul_f(self, b: f64) -> Self {
        self.mul_v(V8::splat(b))
    }

    /// times double-double lanes, as QD::mul_dd
    #[inline]
    pub fn mul_dv(self, b: DV<S>) -> Self {
        S::vectorize(
            #[inline(always)]
            || {
                let a = self.c;
                let (p0, q0) = two_prod(a[0], b.hi);
                let (p1, q1) = two_prod(a[0], b.lo);
                let q1 = if mutate::on(mutate::MUL_DD_Q1) { V8::zero() } else { q1 };
                let (p2, q2) = two_prod(a[1], b.hi);
                let (p3, q3) = two_prod(a[1], b.lo);
                let (p4, q4) = two_prod(a[2], b.hi);
                let (p1, p2, q0) = three_sum(p1, p2, q0);
                let (p2, p3, p4) = three_sum(p2, p3, p4);
                let (q1, q2) = two_sum(q1, q2);
                let (s0, t0) = two_sum(p2, q1);
                let (s1, t1) = two_sum(p3, q2);
                let (s1, t0) = two_sum(s1, t0);
                let s2 = t0.add(t1).add(p4);
                let p2 = s0;
                let p3 = a[3].fma(b.hi, a[2].mul(b.lo)).add(q3).add(q4);
                let (p3, q0) = three_sum2(p3, q0, s1);
                let p4 = q0.add(s2);
                QV {
                    c: renorm5(p0, p1, p2, p3, p4),
                }
            },
        )
    }

    /// the sloppy multiply (the default `*`), as QD::sloppy_mul
    #[inline(always)]
    pub fn sloppy_mul(self, b: Self) -> Self {
        S::hot(
            #[inline(always)]
            || {
                let (a, b) = (self.c, b.c);
                let (p0, q0) = two_prod(a[0], b[0]);
                let q0 = if mutate::on(mutate::SLOPPY_MUL_Q0) {
                    V8::zero()
                } else {
                    q0
                };
                let (p1, q1) = two_prod(a[0], b[1]);
                let (p2, q2) = two_prod(a[1], b[0]);
                let (p3, q3) = two_prod(a[0], b[2]);
                let q3 = if mutate::on(mutate::SLOPPY_MUL_Q3) {
                    V8::zero()
                } else {
                    q3
                };
                let (p4, q4) = two_prod(a[1], b[1]);
                let (p5, q5) = two_prod(a[2], b[0]);
                let (p1, p2, q0) = three_sum(p1, p2, q0);
                let (p2, q1, q2) = three_sum(p2, q1, q2);
                let (p3, p4, p5) = three_sum(p3, p4, p5);
                let (s0, t0) = two_sum(p2, p3);
                let (s1, t1) = two_sum(q1, p4);
                let s2 = q2.add(p5);
                let (s1, t0) = two_sum(s1, t0);
                let s2 = s2.add(t0.add(t1));
                let r = eps3(&a, &b).add(q0).add(q3).add(q4).add(q5);
                let s1 = s1.add(r);
                QV {
                    c: renorm5(p0, p1, s0, s1, s2),
                }
            },
        )
    }

    /// the accurate multiply, as QD::accurate_mul
    #[inline]
    pub fn accurate_mul(self, b: Self) -> Self {
        S::vectorize(
            #[inline(always)]
            || {
                let (a, b) = (self.c, b.c);
                let (p0, q0) = two_prod(a[0], b[0]);
                let (p1, q1) = two_prod(a[0], b[1]);
                let q1 = if mutate::on(mutate::ACCURATE_MUL_Q1) {
                    V8::zero()
                } else {
                    q1
                };
                let (p2, q2) = two_prod(a[1], b[0]);
                let (p3, q3) = two_prod(a[0], b[2]);
                let (p4, q4) = two_prod(a[1], b[1]);
                let (p5, q5) = two_prod(a[2], b[0]);
                let (p1, p2, q0) = three_sum(p1, p2, q0);
                let (p2, q1, q2) = three_sum(p2, q1, q2);
                let (p3, p4, p5) = three_sum(p3, p4, p5);
                let (s0, t0) = two_sum(p2, p3);
                let (s1, t1) = two_sum(q1, p4);
                let s2 = q2.add(p5);
                let (s1, t0) = two_sum(s1, t0);
                let s2 = s2.add(t0.add(t1));
                let (p6, q6) = two_prod(a[0], b[3]);
                let (p7, q7) = two_prod(a[1], b[2]);
                let (p8, q8) = two_prod(a[2], b[1]);
                let (p9, q9) = two_prod(a[3], b[0]);
                let (q0, q3) = two_sum(q0, q3);
                let (q4, q5) = two_sum(q4, q5);
                let (p6, p7) = two_sum(p6, p7);
                let (p8, p9) = two_sum(p8, p9);
                let (t0, t1) = two_sum(q0, q4);
                let t1 = t1.add(q3.add(q5));
                let (r0, r1) = two_sum(p6, p8);
                let r1 = r1.add(p7.add(p9));
                let (q3, q4) = two_sum(t0, r0);
                let q4 = q4.add(t1.add(r1));
                let (t0, t1) = two_sum(q3, s1);
                let t1 = t1.add(q4);
                let r = eps4(&a, &b).add(q6).add(q7).add(q8).add(q9).add(s2);
                let t1 = t1.add(r);
                QV {
                    c: renorm5(p0, p1, s0, t0, t1),
                }
            },
        )
    }

    /// the square, as QD::sqr
    #[inline]
    pub fn sqr(self) -> Self {
        S::vectorize(
            #[inline(always)]
            || {
                let a = self.c;
                let two = V8::splat(2.0);
                let a0x2 = two.mul(a[0]);
                let (p0, q0) = two_prod(a[0], a[0]);
                let (p1, q1) = two_prod(a0x2, a[1]);
                let (p2, q2) = two_prod(a0x2, a[2]);
                let (p3, q3) = two_prod(a[1], a[1]);
                let (p1, q0) = two_sum(q0, p1);
                let (q0, q1) = two_sum(q0, q1);
                let (p2, p3) = two_sum(p2, p3);
                let (s0, t0) = two_sum(q0, p2);
                let (s1, t1) = two_sum(q1, p3);
                let (s1, t0) = two_sum(s1, t0);
                let t0 = t0.add(t1);
                let (s1, t0) = quick_two_sum(s1, t0);
                let (p2, t1) = quick_two_sum(s0, s1);
                let (p3, q0) = quick_two_sum(t1, t0);
                let p4 = a0x2.mul(a[3]);
                let p5 = two.mul(a[1]).mul(a[2]);
                let (p4, p5) = two_sum(p4, p5);
                let (q2, q3) = two_sum(q2, q3);
                let (t0, t1) = two_sum(p4, q2);
                let t1 = t1.add(p5).add(q3);
                let (p3, p4) = two_sum(p3, t0);
                let p4 = p4.add(q0).add(t1);
                QV {
                    c: renorm5(p0, p1, p2, p3, p4),
                }
            },
        )
    }

    // ---------------------------------------------------------------------------------------------------------
    // division, square root
    // ---------------------------------------------------------------------------------------------------------

    /// QD's sloppy divide, as QD::sloppy_div
    #[inline]
    pub fn sloppy_div(self, b: Self) -> Self {
        S::vectorize(
            #[inline(always)]
            || {
                let q0 = self.c[0].div(b.c[0]);
                let r = self - b.mul_v(q0);
                let q1 = r.c[0].div(b.c[0]);
                let r = r - b.mul_v(q1);
                let q2 = r.c[0].div(b.c[0]);
                let r = if mutate::on(mutate::DIV_R3) { r } else { r - b.mul_v(q2) };
                let q3 = r.c[0].div(b.c[0]);
                QV {
                    c: renorm4(q0, q1, q2, q3),
                }
            },
        )
    }

    /// self / b for r = b.c\[0\].divisor(), bitwise the same as `/`. Its five quotients by b.c\[0\] go through r, so
    /// several divisions by one b share it (on AVX-512 its reciprocal).
    #[inline]
    pub fn div_by(self, b: Self, r: Divisor<S>) -> Self {
        S::vectorize(
            #[inline(always)]
            || self.div_with(b, |x| x.div_by(r)),
        )
    }

    /// `QD`'s `/` on every lane, bitwise the same per lane, with q(x) = x / b.c\[0\]
    #[inline(always)]
    fn div_with(self, b: Self, q: impl Fn(V8<S>) -> V8<S>) -> Self {
        let (a, b) = (self.c, b.c);
        let short = mutate::on(mutate::DIV_SHORT);
        let q0 = q(a[0]);
        let r = if short {
            sub_mul_f::<S, 4>(&a, &b, q0)
        } else {
            sub_mul_f::<S, 5>(&a, &b, q0)
        };
        let q1 = q(r[0]);
        let r = if short {
            sub_mul_f::<S, 3>(&r, &b, q1)
        } else {
            sub_mul_f::<S, 4>(&r, &b, q1)
        };
        let q2 = q(r[0]);
        let r = if mutate::on(mutate::DIV_R3) {
            r
        } else if short {
            sub_mul_f::<S, 2>(&r, &b, q2)
        } else {
            sub_mul_f::<S, 3>(&r, &b, q2)
        };
        let q3 = q(r[0]);
        let q4 = q(sub_mul_f_lead(&r, &b, q3));
        QV {
            c: renorm5(q0, q1, q2, q3, q4),
        }
    }

    /// the accurate divide, as QD::accurate_div
    #[inline]
    pub fn accurate_div(self, b: Self) -> Self {
        S::vectorize(
            #[inline(always)]
            || {
                let q0 = self.c[0].div(b.c[0]);
                let r = self - b.mul_v(q0);
                let q1 = r.c[0].div(b.c[0]);
                let r = r - b.mul_v(q1);
                let q2 = r.c[0].div(b.c[0]);
                let r = if mutate::on(mutate::DIV_R3) { r } else { r - b.mul_v(q2) };
                let q3 = r.c[0].div(b.c[0]);
                let r = r - b.mul_v(q3);
                let q4 = r.c[0].div(b.c[0]);
                QV {
                    c: renorm5(q0, q1, q2, q3, q4),
                }
            },
        )
    }

    #[inline]
    pub fn recip(self) -> Self {
        QV::splat_f(1.0) / self
    }

    /// the square root, as QD::sqrt (scaled by a power of four into [1, 4); zero lanes give zero)
    #[inline]
    pub fn sqrt(self) -> Self {
        S::vectorize(
            #[inline(always)]
            || {
                let z = V8::zero();
                let one = V8::splat(1.0);
                let zero = self.c[0].eq(z);
                let s = self.c[0].sqrt().pow2_floor();
                let inv = one.div(s);
                let a = QV {
                    c: self.c.map(|v| v.mul(inv).mul(inv)),
                };
                // `DD::sqrt` of a's two leading parts, a0 in [1, 4), as QD::sqrt
                let sh = a.c[0].sqrt();
                let rho = a.c[1].add(sh.neg().fma(sh, a.c[0]));
                let (h, l) = quick_two_sum(sh, rho.div(sh.add(sh)));
                let y = DV { hi: h, lo: l };
                let yq = QV::from_dv(y);
                let r = if mutate::on(mutate::SQRT_ITER) {
                    yq
                } else {
                    // one Newton step with its second-order term (QD::sqrt)
                    let r = a.sloppy_add(-yq.sqr());
                    let t = r.to_dv() / y.mul_pwr2(2.0);
                    let t2 = t.hi.mul(t.hi).div(y.hi.add(y.hi));
                    yq.add_dv(t).add_v(t2.neg())
                };
                QV {
                    c: r.c.map(|v| zero.sel(z, v.mul(s))),
                }
            },
        )
    }
}

impl<S: Simd> Neg for QV<S> {
    type Output = Self;
    #[inline(always)]
    /// as QD's: the leading part's sign bit flipped, the lower three as -x + 0 (a zero lower part is +0)
    fn neg(self) -> Self {
        let z = V8::zero();
        let c = self.c;
        QV {
            c: [c[0].neg(), c[1].neg().add(z), c[2].neg().add(z), c[3].neg().add(z)],
        }
    }
}

impl<S: Simd> Add for QV<S> {
    type Output = Self;
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        self.sloppy_add(b)
    }
}

impl<S: Simd> Sub for QV<S> {
    type Output = Self;
    #[inline(always)]
    fn sub(self, b: Self) -> Self {
        self.sloppy_add(-b)
    }
}

impl<S: Simd> Mul for QV<S> {
    type Output = Self;
    #[inline(always)]
    fn mul(self, b: Self) -> Self {
        self.sloppy_mul(b)
    }
}

impl<S: Simd> Div for QV<S> {
    type Output = Self;
    #[inline]
    fn div(self, b: Self) -> Self {
        S::vectorize(
            #[inline(always)]
            || self.div_with(b, |x| x.div(b.c[0])),
        )
    }
}

/// Accumulator for sums of quad-double products (see the module doc); the 8-lane twin of `qd::QdAcc`.
#[derive(Clone, Copy, Debug)]
pub struct QDotAcc<S: Simd> {
    pub s: [V8<S>; 5],
}

impl<S: Simd> QDotAcc<S> {
    #[inline(always)]
    pub fn zero() -> Self {
        QDotAcc { s: [V8::zero(); 5] }
    }
    /// self + a b
    #[inline(always)]
    pub fn add_prod(self, a: QV<S>, b: QV<S>) -> Self {
        S::hot(
            #[inline(always)]
            || self.plus_prod(&a, &b),
        )
    }
    /// self + a b into self, with a and b borrowed: bitwise `add_prod`. The step runs through `Simd::hot` with only
    /// the three references captured, so that where the compiler keeps it out of line (NEON, SSE2, portable) the call
    /// copies nothing. Around an out-of-line `add_prod` the accumulator is copied in and the result out, 640 bytes per
    /// product (NEON).
    #[inline(always)]
    pub fn add_prod_mut(&mut self, a: &QV<S>, b: &QV<S>) {
        S::hot(
            #[inline(always)]
            || *self = self.plus_prod(a, b),
        )
    }
    /// self + a b, the step of `add_prod` and `add_prod_mut`, inlined where it is used (`crate::jet::QJet`'s
    /// accumulation runs its convolution as one `Simd::hot` step around it)
    #[inline(always)]
    pub(crate) fn plus_prod(&self, a: &QV<S>, b: &QV<S>) -> Self {
        let (a, b) = (a.c, b.c);
        let (p00, e00) = two_prod(a[0], b[0]);
        let (p01, e01) = two_prod(a[0], b[1]);
        let (p10, e10) = two_prod(a[1], b[0]);
        let (p02, e02) = two_prod(a[0], b[2]);
        let (p11, e11) = two_prod(a[1], b[1]);
        let (p20, e20) = two_prod(a[2], b[0]);
        let r3 = eps3(&a, &b);
        let (s0, t0) = two_sum(self.s[0], p00);
        let (x1, y1) = two_sum(p01, p10);
        let (x2, y2) = two_sum(e00, t0);
        let (x3, y3) = two_sum(x1, x2);
        let (s1, y4) = two_sum(self.s[1], x3);
        let (z1, w1) = two_sum(p02, p20);
        let (z2, w2) = two_sum(p11, e01);
        let (z3, w3) = two_sum(e10, y1);
        let (z4, w4) = two_sum(y2, y3);
        let (z5, w5) = two_sum(z1, z2);
        let (z6, w6) = two_sum(z3, z4);
        let (z7, w7) = two_sum(z5, z6);
        let (z8, w8) = two_sum(z7, y4);
        let (s2, w9) = two_sum(self.s[2], z8);
        let (w, w9) = if mutate::on(mutate::ACC_L3) {
            (V8::zero(), V8::zero())
        } else {
            (w1.add(w2).add(w3.add(w4)).add(w5.add(w6).add(w7.add(w8))), w9)
        };
        let r = w.add(r3).add(e02.add(e11)).add(e20);
        let (s3, x9) = two_sum(self.s[3], w9);
        let (s3, x10) = two_sum(s3, r);
        QDotAcc {
            s: [s0, s1, s2, s3, self.s[4].add(x9.add(x10))],
        }
    }
    /// self + a
    #[inline(always)]
    pub fn add(self, a: QV<S>) -> Self {
        S::hot(
            #[inline(always)]
            || {
                let a = a.c;
                let (s0, t0) = two_sum(self.s[0], a[0]);
                let (x1, y1) = two_sum(a[1], t0);
                let (s1, y2) = two_sum(self.s[1], x1);
                let (z1, w1) = two_sum(a[2], y1);
                let (z2, w2) = two_sum(z1, y2);
                let (s2, w3) = two_sum(self.s[2], z2);
                let r = w1.add(w2).add(a[3]);
                let (s3, x3) = two_sum(self.s[3], w3);
                let (s3, x4) = two_sum(s3, r);
                QDotAcc {
                    s: [s0, s1, s2, s3, self.s[4].add(x3.add(x4))],
                }
            },
        )
    }
    #[inline(always)]
    pub fn finish(self) -> QV<S> {
        S::hot(
            #[inline(always)]
            || {
                let z = V8::zero();
                // the four additions inlined in this one step: out of line, each call moves the four parts both ways
                QV {
                    c: [self.s[0], z, z, z],
                }
                .plus_v(self.s[1])
                .plus_v(self.s[2])
                .plus_v(self.s[3])
                .plus_v(self.s[4])
            },
        )
    }
}

// ---------------------------------------------------------------------------------------------------------------
// quad-double lanes as a `Lane`
// ---------------------------------------------------------------------------------------------------------------

/// Quad-double values as a `Lane`, so that code generic over `Lane` compiles and runs with quad-double lanes. The
/// trait passes constants and inputs as double-double (`DV`): they enter exactly (`from_dv`) but carry only
/// double-double accuracy, and `val` rounds back to double-double. So this instantiation computes in quad-double with
/// double-double data.
impl<S: Simd> crate::dual::Lane for QV<S> {
    #[inline(always)]
    fn sqrt(self) -> Self {
        QV::sqrt(self)
    }
    fn exp(self) -> Self {
        QV::exp(self)
    }
    fn ln(self) -> Self {
        QV::ln(self)
    }
    fn powr(self, p: i32, q: u32) -> Self {
        QV::powr(self, p, q)
    }
    const BLOCK_MIN: usize = 64;
    fn block_mul(x: &[Self], y: &[Self], acc: &mut [Self::Acc]) {
        crate::series::block_mul_expansion(x, y, acc)
    }
    fn block_mul_kept(
        x: &[Self],
        y: &[Self],
        acc: &mut [Self::Acc],
        kept: &mut crate::series::Kept,
        fixed: crate::series::Fixed,
    ) {
        crate::series::block_mul_expansion_kept(x, y, acc, kept, fixed)
    }
    type S = S;
    type Acc = QDotAcc<S>;
    dd_param!();
    const TANGENT: bool = false;
    const VAL_QD: bool = true;
    #[inline(always)]
    fn zero() -> Self {
        QV::zero()
    }
    #[inline(always)]
    fn cst(c: DV<S>) -> Self {
        QV::from_dv(c)
    }
    #[inline(always)]
    fn mulc(self, c: DV<S>) -> Self {
        self * QV::from_dv(c)
    }
    #[inline(always)]
    fn mulf(self, s: f64) -> Self {
        self.mul_f(s)
    }
    #[inline(always)]
    fn mul_pwr2(self, s: f64) -> Self {
        QV::mul_pwr2(self, s)
    }
    #[inline(always)]
    fn addc(self, c: DV<S>) -> Self {
        self + QV::from_dv(c)
    }
    #[inline(always)]
    fn bcast(self, j: usize) -> Self {
        QV::bcast(self, j)
    }
    #[inline(always)]
    fn val(self) -> DV<S> {
        self.to_dv()
    }
    #[inline(always)]
    fn tan(self) -> DV<S> {
        DV::zero()
    }
    #[inline(always)]
    fn from_vt(v: DV<S>, _t: DV<S>) -> Self {
        QV::from_dv(v)
    }
    #[inline(always)]
    fn acc0() -> QDotAcc<S> {
        QDotAcc::zero()
    }
    #[inline(always)]
    fn acc(a: QDotAcc<S>, x: Self, y: Self) -> QDotAcc<S> {
        a.add_prod(x, y)
    }
    /// `acc` in place (`QDotAcc::add_prod_mut`)
    #[inline(always)]
    fn acc_mut(a: &mut QDotAcc<S>, x: &Self, y: &Self) {
        a.add_prod_mut(x, y);
    }
    #[inline(always)]
    fn accc(a: QDotAcc<S>, x: Self, c: DV<S>) -> QDotAcc<S> {
        a.add_prod(x, QV::from_dv(c))
    }
    /// `accc` in place (`QDotAcc::add_prod_mut`)
    #[inline(always)]
    fn accc_mut(a: &mut QDotAcc<S>, x: &Self, c: &DV<S>) {
        a.add_prod_mut(x, &QV::from_dv(*c));
    }
    const SUM_STEP: bool = true;
    /// `acc_terms` as one `Simd::hot` step (`Lane::acc_terms`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn acc_terms<'a>(a: &mut QDotAcc<S>, lo: usize, hi: usize, xy: impl Fn(usize) -> (&'a Self, &'a Self))
    where
        Self: 'a,
    {
        S::hot(
            #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
            #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
            || {
                let mut s = *a;
                for j in lo..=hi {
                    let (x, y) = xy(j);
                    s = s.plus_prod(x, y);
                }
                *a = s;
            },
        )
    }
    /// `accc_terms` as one `Simd::hot` step (`Lane::acc_terms`)
    #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
    #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
    fn accc_terms<'a>(a: &mut QDotAcc<S>, n: usize, xc: impl Fn(usize) -> (Self, &'a DV<S>))
    where
        S: 'a,
    {
        S::hot(
            #[cfg_attr(any(target_arch = "aarch64", target_feature = "avx2"), inline)]
            #[cfg_attr(not(any(target_arch = "aarch64", target_feature = "avx2")), inline(always))]
            || {
                let mut s = *a;
                for j in 0..n {
                    let (x, c) = xc(j);
                    s = s.plus_prod(&x, &QV::from_dv(*c));
                }
                *a = s;
            },
        )
    }
    #[inline(always)]
    fn acc1(a: QDotAcc<S>, x: Self) -> QDotAcc<S> {
        a.add(x)
    }
    #[inline(always)]
    fn fin(a: QDotAcc<S>) -> Self {
        a.finish()
    }
    /// the quad-double value (k = 0), zero past it
    #[inline(always)]
    fn coef_qd(self, k: usize) -> QV<S> {
        if k == 0 {
            self
        } else {
            QV::zero()
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// quad-double vectors as four part arrays
// ---------------------------------------------------------------------------------------------------------------

/// y + a x on four-part arrays: 8 elements at a time on the backend S, the rest in scalar quad-double (bitwise the
/// same per element)
struct AxpyParts<'a> {
    a: f64,
    x: [&'a [f64]; 4],
    y: [&'a [f64]; 4],
    out: [&'a mut [f64]; 4],
}

impl Kernel for AxpyParts<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let n = self.y[0].len();
        let full = n / 8 * 8;
        let (a, x, y) = (self.a, self.x, self.y);
        let [o0, o1, o2, o3] = self.out;
        for i in (0..full).step_by(8) {
            let xv = QV::<S>::load([&x[0][i..i + 8], &x[1][i..i + 8], &x[2][i..i + 8], &x[3][i..i + 8]]);
            let yv = QV::<S>::load([&y[0][i..i + 8], &y[1][i..i + 8], &y[2][i..i + 8], &y[3][i..i + 8]]);
            (yv + xv.mul_f(a)).store([
                &mut o0[i..i + 8],
                &mut o1[i..i + 8],
                &mut o2[i..i + 8],
                &mut o3[i..i + 8],
            ]);
        }
        for i in full..n {
            let xi = QD {
                x: [x[0][i], x[1][i], x[2][i], x[3][i]],
            };
            let yi = QD {
                x: [y[0][i], y[1][i], y[2][i], y[3][i]],
            };
            let s = yi + xi.mul_f(a);
            o0[i] = s.x[0];
            o1[i] = s.x[1];
            o2[i] = s.x[2];
            o3[i] = s.x[3];
        }
    }
}

/// y + a x for quad-double vectors given as four part arrays (part q of element i at `x[q][i]`, as `QD::x`, the
/// parts normalized as `QD` keeps them), a an f64: each element `QD::mul_f` then `+`, 8 at a time on the best
/// backend the CPU has and the rest in scalar quad-double, bitwise the same per element. Returns the four parts of
/// the result. Panics unless the eight arrays have one length.
pub fn axpy_parts(a: f64, x: [&[f64]; 4], y: [&[f64]; 4]) -> [Vec<f64>; 4] {
    let n = y[0].len();
    assert!(
        x.iter().chain(y.iter()).all(|p| p.len() == n),
        "axpy_parts: the eight arrays must have one length"
    );
    let mut out: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0; n]);
    let [o0, o1, o2, o3] = &mut out;
    simd::dispatch(AxpyParts {
        a,
        x,
        y,
        out: [&mut o0[..], &mut o1[..], &mut o2[..], &mut o3[..]],
    });
    out
}
