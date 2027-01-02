//! The products of [`crate::dot`] a second time, from the definitions in `paper/lean/ExpansionBounds` that their error
//! bounds are proved for, and compared with the code bit for bit on every backend.
//!
//! Nothing here is shared with the code: each operation is formed exactly and rounded once, which is the proofs' `RN`,
//! and the steps of Ozaki scheme II that are exact run on integers. A name in backquotes is the Lean definition or
//! theorem.
use super::*;
use crate::exact::{BigU, Dy};
use crate::ozaki::{Dd as Oz, Params};
use crate::simd::for_each_available;

type Pair = (f64, f64);
/// the hi and the lo parts
type Parts = (Vec<f64>, Vec<f64>);
/// a backend's name and the entries it returns, row-major
type Entries = (&'static str, Vec<Pair>);

/// A deliberate error in the model: each must change a result
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Wrong {
    Nothing,
    /// runs of one step less
    ShortRun,
    /// the 8 lanes added from the last to the first
    LanesReversed,
    /// the third float of a lane's total left out
    NoThirdLevel,
    /// a sum of residue products not reduced after 32 terms, but after 31
    ReducedEarly,
    /// the lowest slot of the CRT sum left out
    SlotLeftOut,
    /// the flagged entries kept
    NoGuard,
    /// the row's entry as the first factor of a step
    FactorsSwapped,
}

fn ex(x: f64) -> Dy {
    Dy::from_f64(x)
}

/// RN(a + b)
fn add(a: f64, b: f64) -> f64 {
    ex(a).add(&ex(b)).to_f64()
}

/// RN(a b)
fn mul(a: f64, b: f64) -> f64 {
    ex(a).mul(&ex(b)).to_f64()
}

/// RN(a b + c)
fn fma(a: f64, b: f64, c: f64) -> f64 {
    ex(a).mul(&ex(b)).add(&ex(c)).to_f64()
}

/// RN(a + b) and the exact rest
fn two_sum(a: f64, b: f64) -> Pair {
    let (s, z) = (add(a, b), ex(a).add(&ex(b)));
    (s, z.sub(&ex(s)).to_f64())
}

/// RN(a b) and the exact rest
fn two_prod(a: f64, b: f64) -> Pair {
    let (p, z) = (mul(a, b), ex(a).mul(&ex(b)));
    (p, z.sub(&ex(p)).to_f64())
}

/// the float nearest t and the one nearest the rest, ties to even: what `nearestDD_spec` proves of `nearest_dd`
fn nearest(t: &[f64]) -> Pair {
    let z = t.iter().fold(Dy::zero(), |s, &v| s.add(&ex(v)));
    let h = z.to_f64();
    (h, z.sub(&ex(h)).to_f64())
}

// ---- the fast sums, FastDot.lean

/// `dotStep`
fn fast_step((s, e): Pair, x: Pair, y: Pair) -> Pair {
    let (q, e1) = two_prod(x.0, y.0);
    let c = fma(x.1, y.0, fma(x.0, y.1, e1));
    let (s, t) = two_sum(s, q);
    (s, add(e, add(t, c)))
}

/// `accDWPlusDW`
fn dd_add(x: Pair, y: Pair) -> Pair {
    let (s, t) = (two_sum(x.0, y.0), two_sum(x.1, y.1));
    let v = two_sum(s.0, add(s.1, t.0));
    two_sum(v.0, add(t.1, v.1))
}

/// `dotLane`: runs of 8 steps, each folded into the total by `dotFold`, and `dotFinish`
fn fast_lane(terms: &[(Pair, Pair)], wrong: Wrong) -> Pair {
    let run = if wrong == Wrong::ShortRun { 7 } else { 8 };
    let (mut s, mut eh, mut el) = (0.0, 0.0, 0.0);
    for r in terms.chunks(run) {
        let a = r.iter().fold((0.0, 0.0), |a, &(x, y)| fast_step(a, x, y));
        let v = two_sum(a.0, a.1);
        let (s1, t) = two_sum(s, v.0);
        let (e1, a) = two_sum(eh, t);
        let (e2, b) = two_sum(e1, v.1);
        (s, eh, el) = (s1, e2, add(el, add(a, b)));
    }
    let (h, l) = two_sum(s, eh);
    two_sum(h, if wrong == Wrong::NoThirdLevel { l } else { add(l, el) })
}

/// the terms of lane j, padded with zeros to whole steps (`dotPad`)
fn lane(x: &[Pair], y: &[Pair], j: usize) -> Vec<(Pair, Pair)> {
    let at = |v: &[Pair], i: usize| v.get(i).copied().unwrap_or((0.0, 0.0));
    (0..x.len().div_ceil(8))
        .map(|k| (at(x, 8 * k + j), at(y, 8 * k + j)))
        .collect()
}

/// `fastDot`
fn fast_dot(x: &[Pair], y: &[Pair], wrong: Wrong) -> Pair {
    let mut lanes: Vec<Pair> = (0..8).map(|j| fast_lane(&lane(x, y, j), wrong)).collect();
    if wrong == Wrong::LanesReversed {
        lanes.reverse();
    }
    lanes.into_iter().fold((0.0, 0.0), dd_add)
}

// ---- the default sums, ExactDot.lean

/// `exStep`
fn exact_step([s, m, l]: [f64; 3], x: Pair, y: Pair) -> [f64; 3] {
    let (q1, q2, q3) = (two_prod(x.0, y.0), two_prod(x.0, y.1), two_prod(x.1, y.0));
    let r = fma(x.1, y.1, add(q2.1, q3.1));
    let s = two_sum(s, q1.0);
    let m1 = two_sum(m, s.1);
    let m2 = two_sum(m1.0, q1.1);
    let m3 = two_sum(m2.0, q2.0);
    let m4 = two_sum(m3.0, q3.0);
    let u = add(add(add(m1.1, m2.1), add(m3.1, m4.1)), r);
    [s.0, m4.0, add(l, u)]
}

/// `exAdd`: a total plus a lane's total, or plus a run with zero for its last float (`exFold`)
fn exact_add(t: [f64; 4], v: [f64; 4]) -> [f64; 4] {
    let a = two_sum(t[0], v[0]);
    let b = two_sum(t[1], a.1);
    let c = two_sum(b.0, v[1]);
    let d = two_sum(t[2], b.1);
    let e = two_sum(d.0, c.1);
    let f = two_sum(e.0, v[2]);
    [a.0, c.0, f.0, add(t[3], add(add(add(d.1, e.1), f.1), v[3]))]
}

/// `exLane`: runs of 32 steps folded into a total
fn exact_lane(terms: &[(Pair, Pair)], wrong: Wrong) -> [f64; 4] {
    let run = if wrong == Wrong::ShortRun { 31 } else { 32 };
    let mut t = [0.0; 4];
    for r in terms.chunks(run) {
        let [s, m, l] = r.iter().fold([0.0; 3], |a, &(x, y)| exact_step(a, x, y));
        t = exact_add(t, [s, m, l, 0.0]);
    }
    if wrong == Wrong::NoThirdLevel {
        t[2] = 0.0;
    }
    t
}

/// `exactDot`
fn exact_dot(x: &[Pair], y: &[Pair], wrong: Wrong) -> Pair {
    let lanes = (0..8).map(|j| exact_lane(&lane(x, y, j), wrong));
    let lanes: Vec<_> = if wrong == Wrong::LanesReversed {
        lanes.rev().collect()
    } else {
        lanes.collect()
    };
    nearest(&lanes.into_iter().fold([0.0; 4], exact_add))
}

/// `exactRow`, an entry of a matrix product by the ordered sums, with the column's entry as the first factor of a
/// step, as the code has it: the order shows where a sum cancels
fn exact_row(row: &[Pair], col: &[Pair], wrong: Wrong) -> Pair {
    let (x, y) = if wrong == Wrong::FactorsSwapped {
        (row, col)
    } else {
        (col, row)
    };
    let terms: Vec<_> = x.iter().copied().zip(y.iter().copied()).collect();
    nearest(&exact_lane(&terms, wrong))
}

// ---- Ozaki scheme II, OzakiDD.lean and OzakiDDRound.lean

const B: i32 = 186;
const MODULI: usize = 18;

/// The moduli and what follows from them, formed by big integers
struct Tables {
    m: Vec<i64>,
    /// the inverse of M / m_k modulo m_k
    c: Vec<i64>,
    /// M and the M / m_k in limbs of 23 bits
    whole: Vec<i64>,
    parts: Vec<Vec<i64>>,
}

fn limbs(mut v: BigU) -> Vec<i64> {
    let mut l = Vec::new();
    while !v.is_zero() {
        let (q, r) = v.divrem_small(1 << 23);
        l.push(r as i64);
        v = q;
    }
    l.resize(20, 0);
    l
}

fn tables() -> Tables {
    let prime = |x: &i64| (2..).take_while(|d| d * d <= *x).all(|d| x % d != 0);
    let m: Vec<i64> = (0..=(1i64 << 25) - 17).rev().filter(prime).take(MODULI).collect();
    let product = |skip: usize| {
        let of = |p: BigU, (j, &v): (usize, &i64)| if j == skip { p } else { p.mul_small(v as u64) };
        m.iter().enumerate().fold(BigU::from_u64(1), of)
    };
    // the inverse by Euclid's algorithm
    let inverse = |a: i64, m: i64| {
        let (mut r, mut s) = ((a, m), (1, 0));
        while r.1 != 0 {
            let q = r.0 / r.1;
            (r, s) = ((r.1, r.0 - q * r.1), (s.1, s.0 - q * s.1));
        }
        s.0.rem_euclid(m)
    };
    let c = (0..MODULI).map(|k| inverse(product(k).divrem_small(m[k] as u64).1 as i64, m[k]));
    Tables {
        c: c.collect(),
        whole: limbs(product(MODULI)),
        parts: (0..MODULI).map(|k| limbs(product(k))).collect(),
        m,
    }
}

/// 1.5 2^52: a float below 2^51 plus this is rounded to the nearest integer, ties to even
const MAGIC: f64 = 6_755_399_441_055_744.0;

/// RN(RN(x + magic) - magic)
fn round(x: f64) -> f64 {
    add(add(x, MAGIC), -MAGIC)
}

/// the integer nearest x / 2^w, ties to even, and x less 2^w times it
fn split(x: &Dy, w: i32) -> (i64, Dy) {
    let r = x.ldexp(-w as i64).add(&ex(MAGIC)).to_f64() - MAGIC;
    (r as i64, x.sub(&ex(r).ldexp(w as i64)))
}

/// `ozReduceC`: x modulo m, at most (m + 3) / 2 in magnitude
fn reduce(x: i64, m: i64) -> i64 {
    let q = round(mul(x as f64, 1.0 / m as f64));
    add(x as f64, -mul(q, m as f64)) as i64
}

/// A row or column scaled so that its largest hi part lies in [2^185, 2^186), as the integers of its digits
struct Scaled {
    /// the exponent e of the scale 2^(185 - e)
    e: i32,
    digits: Vec<[i64; 8]>,
    /// the residues of entry h modulo m_k, at [k][h]
    residues: Vec<Vec<i64>>,
}

/// `ozRes_operand_dd` on each entry of v, its digits weighted by 2^(24 d) and by w_k
fn scaled(v: &[Pair], t: &Tables, w: &[i64]) -> Scaled {
    let max = v.iter().fold(0.0f64, |m, x| m.max(x.0.abs()));
    let e = ex(max).approx().expect("a row that is not zero").1 as i32;
    let digits = v.iter().map(|x| {
        let mut d = [0i64; 8];
        for part in [x.0, x.1] {
            let mut y = ex(part).ldexp((B - 1 - e) as i64);
            for j in (0..8).rev() {
                let (r, rest) = split(&y, 24 * j as i32);
                d[j] += r;
                y = rest;
            }
        }
        d
    });
    let digits: Vec<[i64; 8]> = digits.collect();
    let residues = (0..MODULI).map(|k| {
        let m = t.m[k] as i128;
        let weight = |j: usize| {
            let p = (0..24 * j).fold(w[k] as i128 % m, |p, _| 2 * p % m);
            (if p > m / 2 { p - m } else { p }) as i64
        };
        let p: [i64; 8] = std::array::from_fn(weight);
        let sum = |d: &[i64; 8]| reduce(d.iter().zip(&p).map(|(a, b)| a * b).sum(), t.m[k]);
        digits.iter().map(sum).collect()
    });
    Scaled {
        residues: residues.collect(),
        digits,
        e,
    }
}

impl Scaled {
    /// the integer L_h of entry h
    fn integer(&self, h: usize) -> Dy {
        let term = |(j, &d): (usize, &i64)| ex(d as f64).ldexp(24 * j as i64);
        self.digits[h]
            .iter()
            .enumerate()
            .map(term)
            .fold(Dy::zero(), |s, v| s.add(&v))
    }
}

/// `qdRenorm5`, by exact TwoSums, as `qdRenorm5_sum` allows
fn renorm5(c: [f64; 5]) -> Vec<f64> {
    let mut a = c;
    for i in (0..4).rev() {
        (a[i], a[i + 1]) = two_sum(a[i], a[i + 1]);
    }
    let (mut out, mut acc) = (Vec::new(), a[0]);
    for &v in &a[1..] {
        if out.len() == 3 {
            acc = add(acc, v);
            continue;
        }
        let (s, e) = two_sum(acc, v);
        if e != 0.0 {
            out.push(s);
            acc = e;
        } else {
            acc = s;
        }
    }
    out.push(acc);
    out
}

/// The exact sum X of the products L_h U_h, each integer within 1 of its scaled entry and at most 2^186 + 2^136
fn integer_product(l: &[Pair], a: &Scaled, u: &[Pair], b: &Scaled) -> Dy {
    let limit = ex(1.0).ldexp(186).add(&ex(1.0).ldexp(136));
    let integer = |x: Pair, s: &Scaled, h: usize| {
        let n = s.integer(h);
        let miss = ex(x.0).add(&ex(x.1)).ldexp((B - 1 - s.e) as i64).sub(&n);
        assert!(
            miss.cmp_abs(&ex(1.0)).is_le(),
            "an integer is not within 1 of its entry"
        );
        assert!(n.cmp_abs(&limit).is_le(), "an integer is too large");
        n
    };
    let term = |h: usize| integer(l[h], a, h).mul(&integer(u[h], b, h));
    (0..l.len()).map(term).fold(Dy::zero(), |x, t| x.add(&t))
}

/// `ozRes_long`: the residues y_k of c_k X, from those of the entries, a sum reduced after every `period` terms
fn residues(a: &Scaled, b: &Scaled, t: &Tables, period: usize) -> Vec<i64> {
    let of = |k: usize| {
        let mut s = 0i64;
        for (h, (x, y)) in a.residues[k].iter().zip(&b.residues[k]).enumerate() {
            if h % period == 0 && h > 0 {
                s = reduce(s, t.m[k]);
            }
            s += x * y;
            assert!(s.unsigned_abs() < 1 << 53, "a sum of residues is not exact");
        }
        reduce(s, t.m[k])
    };
    (0..MODULI).map(of).collect()
}

/// `ozJoinDD` before the scale back: the quotient, the slots from `first` up carried into balanced digits of 23 bits,
/// and five pairs of them rounded
fn join(y: &[i64], t: &Tables, first: usize) -> Pair {
    let part = |q: f64, k: usize| add(mul(y[k] as f64, 1.0 / t.m[k] as f64), q);
    let q = round((0..MODULI).fold(0.0, part)) as i64;
    let (mut digits, mut carry) = ([0i64; 20], 0i64);
    for (j, d) in digits.iter_mut().enumerate().skip(first) {
        let slot: i64 = (0..MODULI).map(|k| y[k] * t.parts[k][j]).sum();
        let (c, rest) = split(&ex((slot - q * t.whole[j] + carry) as f64), 23);
        (carry, *d) = (c, rest.to_f64() as i64);
    }
    let pair = |i: usize| {
        let j = 8 + 2 * (4 - i);
        let v = ex(((digits[j + 1] << 23) + digits[j]) as f64);
        v.ldexp(23 * j as i64 - 2 * (B as i64 - 1)).to_f64()
    };
    nearest(&renorm5(std::array::from_fn(pair)))
}

/// whether the guard keeps an entry by the sizes of its terms, in float64 and in the order of the code
fn kept(l: &[Pair], u: &[Pair], value: f64) -> bool {
    let sum = |v: &[Pair]| v.iter().fold(0.0, |s, x| add(s, x.0.abs()));
    let max = |v: &[Pair]| v.iter().fold(0.0f64, |m, x| m.max(x.0.abs()));
    let terms = l.iter().zip(u).map(|(x, y)| mul(x.0.abs(), y.0.abs()));
    let size = terms.fold(0.0, add);
    let spread = add(mul(max(l), sum(u)), mul(sum(l), max(u)));
    spread <= mul(size, 1024.0) && (value != 0.0 || size == 0.0)
}

/// An entry by Ozaki scheme II from its row l and column u, and whether the guard kept it. Every hypothesis of
/// `ozaki_dd`, which bounds the error of a kept entry, is asserted on the way.
fn ozaki_entry(l: &[Pair], u: &[Pair], t: &Tables, wrong: Wrong) -> (Pair, bool) {
    let (a, b) = (scaled(l, t, &t.c), scaled(u, t, &[1; MODULI]));
    let y = residues(&a, &b, t, if wrong == Wrong::ReducedEarly { 31 } else { 32 });
    let x = integer_product(l, &a, u, &b);
    for (k, &y) in y.iter().enumerate() {
        let rest = x.mul(&ex(t.c[k] as f64)).sub(&ex(y as f64));
        assert!(whole_multiple(&rest, t.m[k]), "a residue is not that of c_k X");
        assert!(2 * y.abs() <= t.m[k] + 3, "a residue is too large");
    }
    let r = join(&y, t, if wrong == Wrong::SlotLeftOut { 7 } else { 6 });
    let kept = kept(l, u, r.0);
    if kept || wrong == Wrong::NoGuard {
        let back = |v: f64| ex(v).ldexp((a.e + b.e) as i64).to_f64();
        ((back(r.0), back(r.1)), kept)
    } else {
        (exact_row(l, u, wrong), kept)
    }
}

/// whether z is an integer and a multiple of m
fn whole_multiple(z: &Dy, m: i64) -> bool {
    let n = z.e.unsigned_abs();
    let (whole, v) = if z.e < 0 {
        (!z.m.any_below(n), z.m.shr(n))
    } else {
        (true, z.m.shl(n))
    };
    whole && v.divrem_small(m as u64).1 == 0
}

// ---- the comparisons

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let x = self.0.wrapping_mul(6364136223846793005);
        self.0 = x.wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    /// in [-1, 1)
    fn unit(&mut self) -> f64 {
        self.next() as f64 / (1u64 << 52) as f64 - 1.0
    }
    /// -x (1 + d) for a random |d| <= 2^-95, so that the sum of x y and its y is far below both
    fn against(&mut self, x: Pair) -> Pair {
        two_sum(-x.0, add(-x.1, x.0 * self.unit() * dd::pow2i(-95)))
    }
    /// a pair whose hi part spans 2^+-spread, its lo part up to half an ulp, and often zero or at that edge
    fn pair(&mut self, spread: u64) -> Pair {
        let h = self.unit() * dd::pow2i((self.next() % (2 * spread + 1)) as i32 - spread as i32);
        let edge = (h.abs() - h.abs().next_down()) / 2.0;
        let l = match self.next() % 8 {
            0 => 0.0,
            1 => edge,
            2 => -edge,
            _ => edge * self.unit(),
        };
        (h, l)
    }
}

/// vectors of n pairs: of sizes within 2^+-spread, in one case of three with sums that cancel, in one with a few large
/// terms among some near 2^-53 of them, where the roundings of a lane line up
fn vectors(r: &mut Rng, n: usize, case: usize) -> (Vec<Pair>, Vec<Pair>) {
    let spread = [0, 3, 40][case / 3 % 3];
    let mut x: Vec<Pair> = (0..n).map(|_| r.pair(spread)).collect();
    let mut y: Vec<Pair> = (0..n).map(|_| r.pair(spread)).collect();
    match case % 3 {
        1 => {
            for i in n / 2..n / 2 * 2 {
                (x[i], y[i]) = (r.against(x[i - n / 2]), y[i - n / 2]);
            }
        }
        2 => {
            for i in 8..n {
                (x[i], y[i]) = ((dd::pow2i(-53) * (1.0 - r.unit().abs() / 4.0), 0.0), (1.0, 0.0));
            }
        }
        _ => {}
    }
    (x, y)
}

/// both parts' bits, which tell -0 from 0: the proofs leave a zero's sign open, and the code returns 0
fn bits(x: Pair) -> [u64; 2] {
    [x.0.to_bits(), x.1.to_bits()]
}

fn parts(v: &[Pair]) -> Parts {
    v.iter().copied().unzip()
}

/// the results of `dd_dot` on every backend
fn dots(x: &[Pair], y: &[Pair], fast: bool) -> Vec<Pair> {
    let ((xh, xl), (yh, yl)) = (parts(x), parts(y));
    let of = DotOf {
        x: (&xh, &xl),
        y: (&yh, &yl),
        fast,
    };
    for_each_available(of).into_iter().map(|(_, d)| (d.hi, d.lo)).collect()
}

/// How often the model with each error differs from the code, over `dd_dot` at many lengths. Without an error it must
/// not, on any backend.
fn compare_dots(model: impl Fn(&[Pair], &[Pair], Wrong) -> Pair, fast: bool, wrongs: &[Wrong]) -> Vec<usize> {
    let mut r = Rng(if fast { 5 } else { 6 });
    let mut changed = vec![0; wrongs.len()];
    let lengths = (0..=20).chain([63, 64, 65, 127, 256, 257, 300, 513, 800]);
    for (i, n) in lengths.flat_map(|n| [n; 9]).enumerate() {
        let (x, y) = vectors(&mut r, n, i);
        let want = model(&x, &y, Wrong::Nothing);
        for got in dots(&x, &y, fast) {
            assert_eq!(bits(got), bits(want), "{n} terms, case {}", i % 9);
        }
        for (w, c) in wrongs.iter().zip(&mut changed) {
            *c += usize::from(bits(model(&x, &y, *w)) != bits(want));
        }
    }
    changed
}

/// Pass: `dd_dot` with fast has the bits of `fastDot` at 30 lengths up to 800, on every backend. Controls: runs of 7
/// steps, the lanes in reverse, and a total without its third float each change some results.
#[test]
fn the_fast_sums_are_the_proved_ones() {
    let wrongs = [Wrong::ShortRun, Wrong::LanesReversed, Wrong::NoThirdLevel];
    let changed = compare_dots(fast_dot, true, &wrongs);
    println!("of 270 sums the errors change {changed:?}");
    assert!(changed.iter().all(|&c| c > 0), "{changed:?}");
}

/// Pass: `dd_dot` by default has the bits of `exactDot` on sums of the same kinds. Controls: the third float left out,
/// runs of 31 steps and the lanes in reverse each change some results, the last two where a sum cancels.
#[test]
fn the_default_sums_are_the_proved_ones() {
    assert_ne!(bits((0.0, -0.0)), bits(exact_dot(&[], &[], Wrong::Nothing)));
    let wrongs = [Wrong::NoThirdLevel, Wrong::ShortRun, Wrong::LanesReversed];
    let changed = compare_dots(exact_dot, false, &wrongs);
    println!("of 270 sums the errors change {changed:?}");
    assert!(changed.iter().all(|&c| c > 0), "{changed:?}");
}

/// The matrices A (n, m) and B (m, k), row-major
struct Matrices {
    n: usize,
    m: usize,
    k: usize,
    a: Vec<Pair>,
    b: Vec<Pair>,
}

impl Matrices {
    fn random(r: &mut Rng, [n, m, k]: [usize; 3], spread: u64) -> Self {
        let mut of = |len: usize| (0..len).map(|_| r.pair(spread)).collect();
        let (a, b) = (of(n * m), of(m * k));
        Matrices { n, m, k, a, b }
    }
    fn row(&self, i: usize) -> &[Pair] {
        &self.a[i * self.m..][..self.m]
    }
    fn col(&self, j: usize) -> Vec<Pair> {
        (0..self.m).map(|h| self.b[h * self.k + j]).collect()
    }
    /// x and y for row and column i
    fn put(&mut self, i: usize, x: &[Pair], y: &[Pair]) {
        self.a[i * self.m..][..self.m].copy_from_slice(x);
        for (h, &v) in y.iter().enumerate() {
            self.b[h * self.k + i] = v;
        }
    }
    /// the entries of A B, row-major, on every backend
    fn product(&self, fast: bool) -> Vec<Entries> {
        let ((ah, al), (bh, bl)) = (parts(&self.a), parts(&self.b));
        let of = MatMulOf {
            n: self.n,
            m: self.m,
            k: self.k,
            a: (&ah, &al),
            b: (&bh, &bl),
            way: if fast { Way::Fast } else { Way::Auto },
        };
        pairs(for_each_available(of))
    }
    /// A times column j of B by `dd_matvec`, on every backend
    fn by_column(&self, j: usize, fast: bool) -> Vec<Entries> {
        let ((ah, al), (vh, vl)) = (parts(&self.a), parts(&self.col(j)));
        pairs(for_each_available(MatVecOf {
            n: self.n,
            m: self.m,
            a: (&ah, &al),
            v: (&vh, &vl),
            fast,
        }))
    }
}

fn pairs(v: Vec<(&'static str, Parts)>) -> Vec<Entries> {
    let zip = |(isa, (h, l)): (_, Parts)| (isa, h.into_iter().zip(l).collect());
    v.into_iter().map(zip).collect()
}

/// Pass: each entry of `dd_matvec` and of a small `dd_matmul` has the bits of `fastDot` with fast and of `exactRow` by
/// default, on every backend, where sums cancel too. Control: the factors of a step in the other order change some of
/// the default's.
#[test]
fn small_products_are_the_proved_ones() {
    let (mut r, mut changed) = (Rng(7), 0);
    for (case, size) in [[3, 1, 2], [9, 40, 3], [2, 71, 9], [5, 300, 4]].into_iter().enumerate() {
        let mut ab = Matrices::random(&mut r, size, 3);
        for i in 0..ab.n.min(ab.k) {
            let (x, y) = vectors(&mut r, ab.m, 3 * case + 1);
            ab.put(i, &x, &y);
        }
        for fast in [true, false] {
            let model = if fast { fast_dot } else { exact_row };
            let (products, columns) = (ab.product(fast), ab.by_column(0, fast));
            for (i, j) in (0..ab.n).flat_map(|i| (0..ab.k).map(move |j| (i, j))) {
                let (row, col) = (ab.row(i), ab.col(j));
                let want = model(row, &col, Wrong::Nothing);
                for (isa, got) in &products {
                    assert_eq!(
                        bits(got[i * ab.k + j]),
                        bits(want),
                        "{isa}, entry ({i}, {j}) of {size:?}"
                    );
                }
                for (isa, got) in columns.iter().filter(|_| j == 0) {
                    assert_eq!(bits(got[i]), bits(want), "{isa}, row {i} of {size:?} by a vector");
                }
                changed += usize::from(!fast && bits(exact_row(row, &col, Wrong::FactorsSwapped)) != bits(want));
            }
        }
    }
    println!("the other order changes {changed} entries");
    assert!(changed > 0);
}

/// Pass: entries of 128 x 133 x 128 products by Ozaki scheme II have the model's bits on every backend, the hypotheses
/// of `ozaki_dd` hold on each (asserted in `ozaki_entry`), and the guard flags some and keeps most. Controls: a slot
/// left out of the CRT sum and the flagged entries kept change some results. Sums reduced after 31 terms change none,
/// since every sum is an exact integer.
#[test]
fn large_products_are_the_proved_ones() {
    let (t, mut r) = (tables(), Rng(8));
    let wrongs = [Wrong::SlotLeftOut, Wrong::NoGuard, Wrong::ReducedEarly];
    let (mut changed, mut flagged, mut entries) = ([0; 3], 0, 0);
    for spread in [0, 6] {
        let mut ab = Matrices::random(&mut r, [OZAKI_MIN, 133, OZAKI_MIN], spread);
        assert!(by_ozaki(ab.n, ab.m, ab.k));
        // row 0 spans 200 binades, and column 77 is zero where it is large
        for (h, x) in ab.a[..133].iter_mut().enumerate() {
            let scale = dd::pow2i(if h == 0 { 100 } else { -100 });
            *x = (x.0 * scale, x.1 * scale);
        }
        ab.b[77] = (0.0, 0.0);
        // rows 1 to 9 by columns 1 to 9 cancel far below their terms, and a last entry of the row, which meets a zero,
        // takes the guard's ratio from below 2^10 to near 2^11
        for i in 1..10 {
            let (mut x, mut y) = vectors(&mut r, 133, 1);
            let largest = x.iter().fold(0.0f64, |s, x| s.max(x.0.abs()));
            x[132] = ((0..i).fold(64.0 * largest, |v, _| 1.35 * v), 0.0);
            y[132] = (0.0, 0.0);
            ab.put(i, &x, &y);
        }
        let products = ab.product(false);
        let others = [(0, 0), (0, 77), (5, 127), (64, 3), (100, 50), (127, 0), (127, 127)];
        for (i, j) in others.into_iter().chain((1..10).map(|i| (i, i))) {
            let (row, col) = (ab.row(i), ab.col(j));
            let (want, kept) = ozaki_entry(row, &col, &t, Wrong::Nothing);
            for (isa, got) in &products {
                assert_eq!(bits(got[i * ab.k + j]), bits(want), "{isa}, entry ({i}, {j})");
            }
            flagged += usize::from(!kept);
            entries += 1;
            for (w, c) in wrongs.iter().zip(&mut changed) {
                *c += usize::from(bits(ozaki_entry(row, &col, &t, *w).0) != bits(want));
            }
        }
    }
    println!("{flagged} of {entries} entries flagged; the errors change {changed:?}");
    assert!(flagged > 0 && flagged < entries / 2);
    assert!(changed[0] > 0 && changed[1] > 0 && changed[2] == 0, "{changed:?}");
}

/// Pass: every table in the code is the model's, each 1 / m_k the nearest float, M is above 2^392, and c_k M / m_k = 1
/// modulo m_k, which `ozaki_dd` asks for. Controls: the next inverse is none, and the next floats are farther off.
#[test]
fn the_tables_of_ozaki_scheme_ii_are_right() {
    let (t, c) = (tables(), Oz::crt());
    let whole = t.m.iter().fold(BigU::from_u64(1), |p, &v| p.mul_small(v as u64));
    assert!(whole.bits() > 392 && <Oz as Params<2, 18, 8, 20, 5>>::B == B);
    for k in 0..MODULI {
        assert!((0..k).all(|j| t.m[j] != t.m[k]));
        let rest = whole.divrem_small(t.m[k] as u64).0;
        let one = |c: i64| rest.mul_small(c as u64).divrem_small(t.m[k] as u64).1 == 1;
        assert!(one(t.c[k]) && !one(t.c[k] + 1));
        let ([m, inv], [pa, pb, lim, plim, weights]) = c.row(k);
        assert_eq!(m, t.m[k] as f64);
        let miss = |v: f64| ex(m).mul(&ex(v)).sub(&ex(1.0));
        let nearer = |w: f64| miss(inv).cmp_abs(&miss(w)).is_lt();
        assert!(nearer(inv.next_up()) && nearer(inv.next_down()));
        let weight = |u: usize| ex(1.0).ldexp(23 * (8 + 2 * u as i64) - 2 * (B as i64 - 1)).to_f64();
        assert!(weights.iter().copied().eq((0..5).map(weight)));
        let same = |x: &[f64], y: &[i64]| x.iter().map(|&v| v as i64).eq(y.iter().copied());
        assert!(same(lim, &t.parts[k]) && same(plim, &t.whole));
        for d in 0..8 {
            let power = (0..24 * d).fold(1i128, |p, _| 2 * p % t.m[k] as i128);
            let off = |w: f64, by: i64| (w as i128 - power * by as i128) % t.m[k] as i128;
            assert!(off(pa[d], t.c[k]) == 0 && off(pb[d], 1) == 0);
            assert!(2 * pa[d].abs() as i64 <= t.m[k] && 2 * pb[d].abs() as i64 <= t.m[k]);
        }
    }
}
