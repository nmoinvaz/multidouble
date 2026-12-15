//! D x for a circulant or skew-circulant D of order M = 8 B by FFTs of length M on the f64 lanes (`DMat::use_fft`).
//!
//! A skew-circulant D, `D[i][j] = t(i - j)` with `t(k - M) = -t(k)`, is `Psi^-1 C Psi` with `Psi = diag(psi^n)`,
//! `psi = exp(i pi / M)`, and C circulant with first column `c_n = psi^n t(n)`; a circulant D is C itself, Psi = I. C
//! is diagonal in the Fourier basis, `C = F^-1 diag(F c) F` (Davis, Circulant Matrices, Wiley 1979), so
//! `D x = Psi^-1 G (lambda F Psi x)` with F the DFT of length M, G its conjugate, unscaled, and `lambda = F c / M`.
//! D is real, so a pair of real fields goes through as one complex field, `x = x_a + i x_b`.
//!
//! The DFT of length 8 B on a field's lane vectors (entry n = 8 b + l on lane l of vector b) splits as
//! `n = 8 b + l`, `k = B k1 + k2` (Cooley and Tukey, Math. Comp. 19 (1965) 297, doi:10.1090/S0025-5718-1965-0178586-1):
//! B-point DFTs along the lane vectors, all 8 lanes at once, by self-sorting stages of radix 4, 2, 3 and 5 (Stockham,
//! AFIPS Spring Joint Computer Conference 28 (1966) 229); a twiddle `exp(-2 pi i l k2 / M)` on lane l of entry k2;
//! then 8-point DFTs across the lanes, on groups of 8 entries transposed so that they too run on whole lane vectors.
//! Each group goes through its 8-point DFT, the product by lambda and the inverse 8-point DFT before the next. Every
//! twiddle and constant is its value rounded once from quad-double (`QD::sin_cos`), with no libm call, and the
//! operations run in a fixed order, so the bits are the same on every platform.
use super::{dmat_mutated, Fl};
use crate::dd::DD;
use crate::dual::{mutate, Fun, Lane};
use crate::qd::QD;
use crate::simd::Simd;
use crate::v8::V8;

/// a lane vector of complex numbers: the 8 lanes' real parts, then their imaginary parts
type C8<S> = [V8<S>; 2];

#[inline(always)]
fn add<S: Simd>(a: C8<S>, b: C8<S>) -> C8<S> {
    [a[0].add(b[0]), a[1].add(b[1])]
}

#[inline(always)]
fn sub<S: Simd>(a: C8<S>, b: C8<S>) -> C8<S> {
    [a[0].sub(b[0]), a[1].sub(b[1])]
}

/// a w: (a_r w_r - a_i w_i, a_r w_i + a_i w_r), each part's second product rounded first and the first fused
#[inline(always)]
fn mul<S: Simd>(a: C8<S>, w: C8<S>) -> C8<S> {
    [a[0].fms(w[0], a[1].mul(w[1])), a[0].fma(w[1], a[1].mul(w[0]))]
}

/// a times the conjugate of w, as `mul`
#[inline(always)]
fn mulc<S: Simd>(a: C8<S>, w: C8<S>) -> C8<S> {
    [a[0].fma(w[0], a[1].mul(w[1])), a[1].fms(w[0], a[0].mul(w[1]))]
}

/// a times sg i (sg = -1 or 1), exact
#[inline(always)]
fn rot<S: Simd>(a: C8<S>, sg: f64) -> C8<S> {
    if sg < 0.0 {
        [a[1], a[0].neg()]
    } else {
        [a[1].neg(), a[0]]
    }
}

/// a times the real c
#[inline(always)]
fn scale<S: Simd>(a: C8<S>, c: V8<S>) -> C8<S> {
    [a[0].mul(c), a[1].mul(c)]
}

/// The radices of the B-point DFT's stages: 4 while it divides, then 2, 3 and 5; None where B has a prime factor above 5
pub(crate) fn radices(b: usize) -> Option<Vec<usize>> {
    let (mut out, mut n) = (Vec::new(), b);
    for p in [4, 2, 3, 5] {
        while n % p == 0 {
            out.push(p);
            n /= p;
        }
    }
    (n == 1).then_some(out)
}

/// exp(2 pi i k / n) for k < n, n a multiple of 8, in quad-double: the first octant's cosines and sines from
/// `QD::sin_cos` and the rest by the circle's symmetries, so that every multiple of pi / 2 is exact
fn circle(n: usize) -> Vec<(QD, QD)> {
    let oct: Vec<(QD, QD)> = (0..=n / 8)
        .map(|r| {
            let (s, c) = (QD::TWO_PI.mul_f(r as f64) / QD::from_f64(n as f64)).sin_cos();
            (c, s)
        })
        .collect();
    (0..n)
        .map(|k| {
            let (q, r) = (k / (n / 4), k % (n / 4));
            // past pi / 4 the cosine is the sine of pi / 2 less the angle and the reverse
            let (c, s) = if r <= n / 8 {
                oct[r]
            } else {
                let (c, s) = oct[n / 4 - r];
                (s, c)
            };
            match q {
                0 => (c, s),
                1 => (-s, c),
                2 => (-c, -s),
                _ => (s, -c),
            }
        })
        .collect()
}

/// (cos, sin) of 2 pi / den, rounded once from quad-double
fn turn(den: f64) -> (f64, f64) {
    let (s, c) = (QD::TWO_PI / QD::from_f64(den)).sin_cos();
    (c.to_f64(), s.to_f64())
}

/// one radix-r stage of the B-point DFT: radix r on blocks of ns
#[derive(Clone)]
struct Stage<S: Simd> {
    r: usize,
    ns: usize,
    /// exp(sg 2 pi i q p / (ns r)) at p (r - 1) + q - 1, for p < ns and 0 < q < r
    tw: Vec<C8<S>>,
}

/// the tables of one direction: sg = -1 the forward DFT, 1 the inverse
#[derive(Clone)]
struct Dir<S: Simd> {
    sg: f64,
    stages: Vec<Stage<S>>,
    /// exp(sg 2 pi i l k / M) on lane l, for k < B
    tw: Vec<C8<S>>,
}

/// The tables of D's FFT form (`DMat::use_fft`)
#[derive(Clone)]
pub(crate) struct Fft<S: Simd, const B: usize> {
    /// psi^n on lane l of vector b, n = 8 b + l, for a skew-circulant D; None for a circulant one
    psi: Option<Vec<C8<S>>>,
    /// lambda in the 8-point stage's order: at [g][k1], lane j holds lambda_k, k = B k1 + 8 g + j, and 0 past B
    lam: Vec<[C8<S>; 8]>,
    dir: [Dir<S>; 2],
    /// sin(2 pi / 3); cos(2 pi / 5), cos(4 pi / 5), sin(2 pi / 5), sin(4 pi / 5); cos(pi / 4)
    k3: V8<S>,
    k5: [V8<S>; 4],
    h: V8<S>,
}

impl<S: Simd, const B: usize> Fft<S, B> {
    /// The tables for D with first column t (`t[k] = D[k][0]`, k < M), circulant for s = 1 and skew-circulant for
    /// s = -1; lambda formed in double-double from t and rounded once. B must pass `radices`.
    pub(crate) fn new(s: f64, t: &[DD]) -> Self {
        let m = 8 * B;
        debug_assert_eq!(t.len(), m);
        // exp(i pi k / M) for k < 2 M
        let e: Vec<(DD, DD)> = circle(2 * m).into_iter().map(|(c, s)| (c.to_dd(), s.to_dd())).collect();
        // exp(sg 2 pi i j / M), rounded to f64
        let w = |sg: f64, j: usize| {
            let k = (2 * j) % (2 * m);
            let (c, s) = e[if sg < 0.0 { (2 * m - k) % (2 * m) } else { k }];
            (c.to_f64(), s.to_f64())
        };
        let splat = |(c, s): (f64, f64)| [V8::splat(c), V8::splat(s)];
        let dir = [-1.0, 1.0].map(|sg| {
            let (mut stages, mut ns) = (Vec::new(), 1);
            for r in radices(B).expect("B's prime factors are 2, 3 and 5") {
                let mut tw = Vec::with_capacity(ns * (r - 1));
                for p in 0..ns {
                    for q in 1..r {
                        tw.push(splat(w(sg, q * p * (m / (ns * r)))));
                    }
                }
                stages.push(Stage { r, ns, tw });
                ns *= r;
            }
            let tw = (0..B)
                .map(|k| {
                    let v: [(f64, f64); 8] = std::array::from_fn(|l| w(sg, l * k));
                    [V8::from_array(v.map(|x| x.0)), V8::from_array(v.map(|x| x.1))]
                })
                .collect();
            Dir { sg, stages, tw }
        });
        let psi = (s < 0.0).then(|| {
            (0..B)
                .map(|b| {
                    let v: [(f64, f64); 8] =
                        std::array::from_fn(|l| (e[8 * b + l].0.to_f64(), e[8 * b + l].1.to_f64()));
                    [V8::from_array(v.map(|x| x.0)), V8::from_array(v.map(|x| x.1))]
                })
                .collect()
        });
        // lambda_k = sum_n t_n exp(i pi n (skew - 2 k) / M) / M
        let inv_m = DD::from_f64(1.0) / DD::from_f64(m as f64);
        let lam_k = |k: usize| {
            let (mut re, mut im) = (DD::ZERO, DD::ZERO);
            for (n, &tn) in t.iter().enumerate() {
                let a = (if s < 0.0 { n } else { 0 } + 2 * m - (2 * n * k) % (2 * m)) % (2 * m);
                re = re + tn * e[a].0;
                im = im + tn * e[a].1;
            }
            ((re * inv_m).to_f64(), (im * inv_m).to_f64())
        };
        let lam = (0..B.div_ceil(8))
            .map(|g| {
                std::array::from_fn(|k1| {
                    let v: [(f64, f64); 8] = std::array::from_fn(|j| {
                        if 8 * g + j < B {
                            lam_k(B * k1 + 8 * g + j)
                        } else {
                            (0.0, 0.0)
                        }
                    });
                    [V8::from_array(v.map(|x| x.0)), V8::from_array(v.map(|x| x.1))]
                })
            })
            .collect();
        let (c5a, s5a) = turn(5.0);
        let (c5b, s5b) = turn(2.5);
        Self {
            psi,
            lam,
            dir,
            k3: V8::splat(turn(3.0).1),
            k5: [c5a, c5b, s5a, s5b].map(V8::splat),
            h: V8::splat(turn(8.0).0),
        }
    }

    /// D z in place for one complex field z (two real fields as its real and imaginary parts), with scratch b
    pub(crate) fn product(&self, a: &mut [C8<S>; B], b: &mut [C8<S>; B]) {
        let [fw, iv] = &self.dir;
        if let Some(psi) = &self.psi {
            for (x, p) in a.iter_mut().zip(psi) {
                *x = mul(*x, *p);
            }
        }
        self.stages(fw, a, b);
        let bad = mutate::on(mutate::DMAT_FFT);
        for (g, lam) in self.lam.iter().enumerate() {
            let (k0, n) = (8 * g, (B - 8 * g).min(8));
            // lane j of row l: lane l of entry k0 + j after its twiddle
            let (mut re, mut im) = ([[0.0; 8]; 8], [[0.0; 8]; 8]);
            for j in 0..n {
                let y = mul(a[k0 + j], fw.tw[k0 + j]);
                let (yr, yi) = (y[0].to_array(), y[1].to_array());
                for l in 0..8 {
                    re[l][j] = yr[l];
                    im[l][j] = yi[l];
                }
            }
            let t = std::array::from_fn(|l| [V8::from_array(re[l]), V8::from_array(im[l])]);
            let x = self.dft8(t, -1.0, bad);
            let u = self.dft8(std::array::from_fn(|k| mul(x[k], lam[k])), 1.0, false);
            for l in 0..8 {
                re[l] = u[l][0].to_array();
                im[l] = u[l][1].to_array();
            }
            for j in 0..n {
                let y = [
                    V8::from_array(std::array::from_fn(|l| re[l][j])),
                    V8::from_array(std::array::from_fn(|l| im[l][j])),
                ];
                a[k0 + j] = mul(y, iv.tw[k0 + j]);
            }
        }
        self.stages(iv, a, b);
        if let Some(psi) = &self.psi {
            for (x, p) in a.iter_mut().zip(psi) {
                *x = mulc(*x, *p);
            }
        }
    }

    /// the B-point DFTs along the lane vectors by the stages of dir, natural order in and out, in place in a: the
    /// stages alternate between a and the scratch b
    fn stages(&self, dir: &Dir<S>, a: &mut [C8<S>; B], b: &mut [C8<S>; B]) {
        let mut in_b = false;
        for st in &dir.stages {
            let (src, dst) = if in_b { (&*b, &mut *a) } else { (&*a, &mut *b) };
            match st.r {
                2 => Self::radix2(st, src, dst),
                3 => self.radix3(st, dir.sg, src, dst),
                4 => Self::radix4(st, dir.sg, src, dst),
                _ => self.radix5(st, dir.sg, src, dst),
            }
            in_b = !in_b;
        }
        if in_b {
            *a = *b;
        }
    }

    /// input q of butterfly j (vector j + q B / r) times its twiddle, none at p = 0
    #[inline(always)]
    fn input(st: &Stage<S>, a: &[C8<S>; B], j: usize, q: usize) -> C8<S> {
        let p = j % st.ns;
        let x = a[j + q * (B / st.r)];
        if p == 0 {
            x
        } else {
            mul(x, st.tw[p * (st.r - 1) + q - 1])
        }
    }

    /// where butterfly j's output 0 goes; output k goes ns after output k - 1
    #[inline(always)]
    fn dest(st: &Stage<S>, j: usize) -> usize {
        (j / st.ns) * st.ns * st.r + j % st.ns
    }

    fn radix2(st: &Stage<S>, a: &[C8<S>; B], out: &mut [C8<S>; B]) {
        for j in 0..B / 2 {
            let (v0, v1) = (a[j], Self::input(st, a, j, 1));
            let d = Self::dest(st, j);
            out[d] = add(v0, v1);
            out[d + st.ns] = sub(v0, v1);
        }
    }

    fn radix4(st: &Stage<S>, sg: f64, a: &[C8<S>; B], out: &mut [C8<S>; B]) {
        for j in 0..B / 4 {
            let v = [
                a[j],
                Self::input(st, a, j, 1),
                Self::input(st, a, j, 2),
                Self::input(st, a, j, 3),
            ];
            let d = Self::dest(st, j);
            let y = dft4(v, sg);
            for (k, y) in y.into_iter().enumerate() {
                out[d + k * st.ns] = y;
            }
        }
    }

    fn radix3(&self, st: &Stage<S>, sg: f64, a: &[C8<S>; B], out: &mut [C8<S>; B]) {
        let half = V8::splat(-0.5);
        for j in 0..B / 3 {
            let (v0, v1, v2) = (a[j], Self::input(st, a, j, 1), Self::input(st, a, j, 2));
            let (s, df) = (add(v1, v2), sub(v1, v2));
            // v0 - s / 2, and sg i sin(2 pi / 3) (v1 - v2)
            let mid = [s[0].fma(half, v0[0]), s[1].fma(half, v0[1])];
            let r = rot(scale(df, self.k3), sg);
            let d = Self::dest(st, j);
            out[d] = add(v0, s);
            out[d + st.ns] = add(mid, r);
            out[d + 2 * st.ns] = sub(mid, r);
        }
    }

    fn radix5(&self, st: &Stage<S>, sg: f64, a: &[C8<S>; B], out: &mut [C8<S>; B]) {
        let [c1, c2, s1, s2] = self.k5;
        for j in 0..B / 5 {
            let v = std::array::from_fn::<_, 5, _>(|q| if q == 0 { a[j] } else { Self::input(st, a, j, q) });
            let (a1, b1, a2, b2) = (add(v[1], v[4]), sub(v[1], v[4]), add(v[2], v[3]), sub(v[2], v[3]));
            // v0 + c1 a1 + c2 a2, v0 + c2 a1 + c1 a2; s1 b1 + s2 b2, s2 b1 - s1 b2
            let t1: C8<S> = std::array::from_fn(|i| a2[i].fma(c2, a1[i].fma(c1, v[0][i])));
            let t2: C8<S> = std::array::from_fn(|i| a2[i].fma(c1, a1[i].fma(c2, v[0][i])));
            let u1: C8<S> = std::array::from_fn(|i| b1[i].fma(s1, b2[i].mul(s2)));
            let u2: C8<S> = std::array::from_fn(|i| b1[i].fms(s2, b2[i].mul(s1)));
            let (r1, r2) = (rot(u1, sg), rot(u2, sg));
            let d = Self::dest(st, j);
            out[d] = add(add(v[0], a1), a2);
            out[d + st.ns] = add(t1, r1);
            out[d + 2 * st.ns] = add(t2, r2);
            out[d + 3 * st.ns] = sub(t2, r2);
            out[d + 4 * st.ns] = sub(t1, r1);
        }
    }

    /// the 8-point DFT of t, exp(sg 2 pi i l k / 8), on whole lane vectors: the 4-point DFTs of the even and odd
    /// entries and their twiddles; `bad` (`mutate::DMAT_FFT`) takes the odd twiddles 1 and 3 of the other direction
    fn dft8(&self, t: [C8<S>; 8], sg: f64, bad: bool) -> [C8<S>; 8] {
        let e = dft4([t[0], t[2], t[4], t[6]], sg);
        let o = dft4([t[1], t[3], t[5], t[7]], sg);
        let tw = if bad { -sg } else { sg };
        // exp(sg 2 pi i / 8) = h (1 + sg i) and exp(sg 6 pi i / 8) = h (-1 + sg i) on x: with p = x_r + x_i and
        // q = x_i - x_r, (h p, h q) and (h q, -h p) for sg = -1, (-h q, h p) and (-h p, -h q) for sg = 1
        let pq = |x: C8<S>| (x[0].add(x[1]).mul(self.h), x[1].sub(x[0]).mul(self.h));
        let ((p1, q1), (p3, q3)) = (pq(o[1]), pq(o[3]));
        let (o1, o3) = if tw < 0.0 {
            ([p1, q1], [q3, p3.neg()])
        } else {
            ([q1.neg(), p1], [p3.neg(), q3.neg()])
        };
        let o2 = rot(o[2], sg);
        [
            add(e[0], o[0]),
            add(e[1], o1),
            add(e[2], o2),
            add(e[3], o3),
            sub(e[0], o[0]),
            sub(e[1], o1),
            sub(e[2], o2),
            sub(e[3], o3),
        ]
    }
}

/// the 4-point DFT of v, exp(sg 2 pi i q k / 4)
#[inline(always)]
fn dft4<S: Simd>(v: [C8<S>; 4], sg: f64) -> [C8<S>; 4] {
    let (s0, d0, s1) = (add(v[0], v[2]), sub(v[0], v[2]), add(v[1], v[3]));
    let d1 = rot(sub(v[1], v[3]), sg);
    [add(s0, s1), add(d0, d1), sub(s0, s1), sub(d0, d1)]
}

impl<S: Simd, const N: usize> Fun<S, N> {
    /// `MatLane::dmat_apply` by D's FFT form (`DMat::use_fft`): the value and the tangents in pairs, each pair one
    /// complex field, the last part alone where N + 1 is odd
    pub(crate) fn dmat_apply_fft<const B: usize>(ft: &Fft<S, B>, f: &Fl<Self, B>) -> Fl<Self, B> {
        let part = |c: usize, b: usize| if c == 0 { f.0[b].v } else { f.0[b].d[c - 1] };
        let mut out = [Self::zero(); B];
        let (mut a, mut scratch) = ([[V8::zero(); 2]; B], [[V8::zero(); 2]; B]);
        for c in (0..=N).step_by(2) {
            for (b, x) in a.iter_mut().enumerate() {
                *x = [part(c, b), if c < N { part(c + 1, b) } else { V8::zero() }];
            }
            ft.product(&mut a, &mut scratch);
            for (o, y) in out.iter_mut().zip(a) {
                if c == 0 {
                    o.v = y[0];
                } else {
                    o.d[c - 1] = y[0];
                }
                if c < N {
                    o.d[c] = y[1];
                }
            }
        }
        if let Some(o) = out.last_mut() {
            o.v = dmat_mutated(o.v);
        }
        Fl(out)
    }
}
