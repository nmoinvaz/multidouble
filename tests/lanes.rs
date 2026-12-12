//! The 8-lane types against the scalar ones, bit for bit, on every backend this CPU runs (`simd::available()`:
//! avx512, avx2, sse2, neon, portable), so one run checks that they all agree: `V8`, `DV`, `QV`, `OV` (its
//! renormalization `OV::new` and `ov::axpy_parts` among them), the octo-double jet `OJet` against its scalar series
//! `OSeries`, and the octo-double dual `Ou` against its formulas in scalar octo-double.
#![allow(clippy::needless_range_loop)]
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::dual::{Lane, Ou, Param};
use multidouble::dv::{DDotAcc, DV};
use multidouble::jet::{OJet, OSeries};
use multidouble::od::{OdAcc, OD};
use multidouble::ov::{self, ODotAcc, OV};
use multidouble::qd::QD;
use multidouble::qv::{axpy_parts, QV};
use multidouble::simd::{self, Kernel, Simd};
use multidouble::v8::V8;

const ROUNDS: usize = 4000;

fn same(a: f64, b: f64) -> bool {
    a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
}

fn dd8<S: Simd>(r: &mut Rng) -> ([DD; 8], DV<S>) {
    let x: [DD; 8] = std::array::from_fn(|_| r.dd(20));
    let hi: Vec<f64> = x.iter().map(|d| d.hi).collect();
    let lo: Vec<f64> = x.iter().map(|d| d.lo).collect();
    (x, DV::load(&hi, &lo))
}

/// k, a check that panics on a mismatch, run on every backend this CPU has
fn on_every_backend<K: Kernel<Output = ()> + Clone>(k: K) {
    let ran: Vec<&str> = simd::for_each_available(k).into_iter().map(|r| r.0).collect();
    assert_eq!(ran, simd::available());
    println!("checked on {ran:?}");
}

#[test]
fn backends_are_reported() {
    let all = simd::available();
    assert!(
        all.iter()
            .all(|n| ["avx512", "avx2", "sse2", "neon", "portable"].contains(n)),
        "{all:?}"
    );
    assert!(all.contains(&simd::isa()) && all.last() == Some(&"portable"));
    println!("backends {all:?}, dispatch picks {}", simd::isa());
}

/// a lane operation's result and the scalar result per lane
type Op<'a, S> = (V8<S>, &'a dyn Fn(usize) -> f64);

#[derive(Clone)]
struct V8MatchesF64;

impl Kernel for V8MatchesF64 {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let mut r = Rng(11);
        for _ in 0..ROUNDS {
            let a: [f64; 8] = std::array::from_fn(|_| r.dd(40).hi);
            let b: [f64; 8] = std::array::from_fn(|_| r.dd(40).hi);
            let c: [f64; 8] = std::array::from_fn(|_| r.dd(40).hi);
            let (va, vb, vc) = (V8::<S>::from_array(a), V8::from_array(b), V8::from_array(c));
            let ops: [Op<S>; 8] = [
                (va.add(vb), &|j| a[j] + b[j]),
                (va.sub(vb), &|j| a[j] - b[j]),
                (va.mul(vb), &|j| a[j] * b[j]),
                (va.div(vb), &|j| a[j] / b[j]),
                (va.fma(vb, vc), &|j| a[j].mul_add(b[j], c[j])),
                (va.fms(vb, vc), &|j| a[j].mul_add(b[j], -c[j])),
                (va.abs().sqrt(), &|j| a[j].abs().sqrt()),
                (va.max(vb), &|j| a[j].max(b[j])),
            ];
            for (k, (v, f)) in ops.iter().enumerate() {
                let got = v.to_array();
                for j in 0..8 {
                    assert!(
                        same(got[j], f(j)),
                        "{}: op {k} lane {j}: {} vs {}",
                        S::NAME,
                        got[j],
                        f(j)
                    );
                }
            }
            let bc = va.bcast(3).to_array();
            assert!(bc.iter().all(|&x| same(x, a[3])), "{}: bcast", S::NAME);
            assert!(
                same(va.hmax(), a.iter().cloned().fold(f64::NEG_INFINITY, f64::max)),
                "{}: hmax",
                S::NAME
            );
        }
    }
}

#[test]
fn v8_matches_f64() {
    on_every_backend(V8MatchesF64);
}

/// Divisions that a quotient off by a fraction of an ulp gets wrong: a / b within t / B ulps of a midpoint between two
/// doubles (b = B 2^k, A 2^54 = B M - t for an odd M of 54 bits and a small t), divisors with a significand of all
/// ones, every pair of significands within 64 ulps of all ones (where `div_by`'s single correction has the least
/// margin), exact quotients, and every pair of special values (zeros, subnormals, the edges of `div_by`'s reciprocal
/// range, infinities, NaN).
fn div_cases() -> Vec<(f64, f64)> {
    let mut r = Rng(14);
    let mut v = Vec::new();
    let m54 = (1u64 << 54) - 1;
    let sign = |r: &mut Rng, x: f64| if r.next_u64() & 1 == 0 { x } else { -x };
    while v.len() < 40_000 {
        let m = (r.next_u64() & m54) | 1 << 53 | 1;
        // the inverse of m mod 2^64 by Newton's iteration, each step doubling the correct low bits
        let mut inv = m;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(m.wrapping_mul(inv)));
        }
        let t = (r.next_u64() % 64) as i64 - 32;
        let b = (t as u64).wrapping_mul(inv) & m54;
        if t == 0 || !(1u64 << 52..1u64 << 53).contains(&b) {
            continue;
        }
        let a = ((b as u128 * m as u128) as i128 - t as i128) >> 54;
        let (ea, eb) = ((r.next_u64() % 200) as i32 - 100, (r.next_u64() % 200) as i32 - 100);
        v.push((
            sign(&mut r, a as f64 * 2f64.powi(ea)),
            sign(&mut r, b as f64 * 2f64.powi(eb)),
        ));
    }
    for _ in 0..4000 {
        let e = (r.next_u64() % 1000) as i32 - 500;
        let ones = sign(&mut r, (2.0 - 2f64.powi(-52)) * 2f64.powi(e));
        v.push((r.dd(400).hi, ones));
        let (p, q) = ((r.next_u64() >> 38) as f64, (r.next_u64() >> 38) as f64 + 1.0);
        v.push((sign(&mut r, p * q * 2f64.powi(e / 2)), q));
    }
    let u = 2f64.powi(-52);
    for i in 1..=64 {
        for j in 1..=64 {
            let (a, b) = (2.0 - i as f64 * u, 2.0 - j as f64 * u);
            v.push((a, b));
            v.push((sign(&mut r, a * 2f64.powi(300)), sign(&mut r, b * 2f64.powi(-170))));
        }
    }
    let lo = 2f64.powi(-500);
    let hi = 2f64.powi(500);
    let special = [
        0.0,
        f64::MIN_POSITIVE,
        f64::MIN_POSITIVE / 3.0,
        5e-324,
        lo,
        lo * (1.0 - 2f64.powi(-53)),
        lo * (1.0 + 2f64.powi(-52)),
        hi,
        hi * (1.0 - 2f64.powi(-53)),
        hi * (1.0 + 2f64.powi(-52)),
        1.0,
        3.0,
        2.0 - 2f64.powi(-52),
        1e300,
        f64::MAX,
        f64::INFINITY,
        f64::NAN,
    ];
    for &a in &special {
        for &b in &special {
            for (x, y) in [(a, b), (-a, b), (a, -b), (-a, -b)] {
                v.push((x, y));
            }
        }
    }
    v
}

/// the lanes of `div_cases` where div differs from `/`, bit for bit
#[inline(always)]
fn div_mismatches(cases: &[(f64, f64)], div: impl Fn([f64; 8], [f64; 8]) -> [f64; 8]) -> usize {
    let mut bad = 0;
    for c in cases.chunks(8) {
        let a: [f64; 8] = std::array::from_fn(|j| c.get(j).map_or(1.0, |p| p.0));
        let b: [f64; 8] = std::array::from_fn(|j| c.get(j).map_or(1.0, |p| p.1));
        let q = div(a, b);
        bad += (0..8).filter(|&j| !same(q[j], a[j] / b[j])).count();
    }
    bad
}

#[derive(Clone)]
struct DivByMatchesDiv;

impl Kernel for DivByMatchesDiv {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let cases = div_cases();
        let bad = div_mismatches(
            &cases,
            #[inline(always)]
            |a, b| V8::<S>::from_array(a).div_by(V8::from_array(b).divisor()).to_array(),
        );
        assert_eq!(
            bad,
            0,
            "{}: div_by differs from div in {bad} of {} lanes",
            S::NAME,
            cases.len()
        );
    }
}

#[test]
fn div_by_matches_div() {
    on_every_backend(DivByMatchesDiv);
}

/// `div_by`'s algorithm in scalar f64 with the reciprocal y given: RN(a y) and one correction, `/` where |a| or |b|
/// is out of [2^-500, 2^500] or a is zero
fn div_model(a: f64, b: f64, y: f64) -> f64 {
    let range = 2f64.powi(-500)..=2f64.powi(500);
    if a == 0.0 || !range.contains(&a.abs()) || !range.contains(&b.abs()) {
        return a / b;
    }
    let q = a * y;
    (-b).mul_add(q, a).mul_add(y, q)
}

/// The model with y = RN(1/b) matches `/` on every case, on every target. Control: the same cases catch it with a
/// reciprocal one ulp off, and with the power of two below 1/b for a significand of all ones (`div_by` without the
/// last bit it sets there).
#[test]
fn div_model_matches_div_and_controls_are_caught() {
    let cases = div_cases();
    let model =
        |y: fn(f64) -> f64| div_mismatches(&cases, |a, b| std::array::from_fn(|j| div_model(a[j], b[j], y(b[j]))));
    let exact = model(|b| 1.0 / b);
    let off = model(|b| f64::from_bits((1.0 / b).to_bits() + 1));
    let ones = model(|b| {
        let sig = (1u64 << 52) - 1;
        if b.to_bits() & sig == sig {
            f64::from_bits((1.0 / b).to_bits() & !sig)
        } else {
            1.0 / b
        }
    });
    println!(
        "mismatches of {}: model {exact}, reciprocal one ulp off {off}, all ones unfixed {ones}",
        cases.len()
    );
    assert_eq!(exact, 0);
    assert!(off > 0 && ones > 0);
}

#[derive(Clone)]
struct DvMatchesDd;

impl Kernel for DvMatchesDd {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let mut r = Rng(12);
        for _ in 0..ROUNDS {
            let (x, vx) = dd8::<S>(&mut r);
            let (y, vy) = dd8::<S>(&mut r);
            let s = r.dd(5).hi;
            let lanes = [
                vx + vy,
                vx - vy,
                vx * vy,
                vx / vy,
                -vx,
                vx.mul_f(s),
                vx.div_by(vy, vy.hi.divisor()),
                vx.fast_div(vy),
            ];
            for j in 0..8 {
                let want = [
                    x[j] + y[j],
                    x[j] - y[j],
                    x[j] * y[j],
                    x[j] / y[j],
                    -x[j],
                    x[j].mul_f(s),
                    x[j] / y[j],
                    x[j].fast_div(y[j]),
                ];
                for (k, w) in want.iter().enumerate() {
                    let g = lanes[k].lane(j);
                    assert!(
                        same(g.hi, w.hi) && same(g.lo, w.lo),
                        "{}: op {k} lane {j}: {g:?} vs {w:?}",
                        S::NAME
                    );
                }
            }
            // the accumulator: a sum of products, against the same sum in scalar double-double to its own accuracy
            let acc = DDotAcc::zero().add_prod(vx, vy).add_prod(vy, vy).add(vx).finish();
            for j in 0..8 {
                let w = x[j] * y[j] + y[j] * y[j] + x[j];
                let g = acc.lane(j);
                let scale = (x[j] * y[j]).hi.abs() + (y[j] * y[j]).hi.abs() + x[j].hi.abs();
                assert!(
                    ((g - w).to_f64()).abs() <= 1e-30 * scale,
                    "{}: acc lane {j}: {g:?} vs {w:?}",
                    S::NAME
                );
            }
        }
    }
}

#[test]
fn dv_matches_dd() {
    on_every_backend(DvMatchesDd);
}

#[derive(Clone)]
struct QvMatchesQd;

impl Kernel for QvMatchesQd {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let mut r = Rng(13);
        let qd = |r: &mut Rng| {
            let a = r.dd(15);
            let b = r.dd(15);
            QD::from_dd(a).add_dd(DD::new(b.hi * 2f64.powi(-106), b.lo * 2f64.powi(-106)))
        };
        for _ in 0..ROUNDS / 4 {
            let x: [QD; 8] = std::array::from_fn(|_| qd(&mut r));
            let y: [QD; 8] = std::array::from_fn(|_| qd(&mut r));
            let (vx, vy) = (QV::<S>::from_lanes(&x), QV::from_lanes(&y));
            let lanes = [
                vx + vy,
                vx - vy,
                vx * vy,
                vx / vy,
                vx.ieee_add(vy),
                vx.accurate_mul(vy),
                vx.accurate_div(vy),
                vx.abs().sqrt(),
                vx.sqr(),
                vx.div_by(vy, vy.c[0].divisor()),
            ];
            for j in 0..8 {
                let want = [
                    x[j] + y[j],
                    x[j] - y[j],
                    x[j] * y[j],
                    x[j] / y[j],
                    x[j].ieee_add(y[j]),
                    x[j].accurate_mul(y[j]),
                    x[j].accurate_div(y[j]),
                    x[j].abs().sqrt(),
                    x[j].sqr(),
                    x[j] / y[j],
                ];
                for (k, w) in want.iter().enumerate() {
                    let g = lanes[k].lane(j);
                    assert!(
                        g.x.iter().zip(w.x.iter()).all(|(a, b)| same(*a, *b)),
                        "{}: op {k} lane {j}: {g:?} vs {w:?}",
                        S::NAME
                    );
                }
            }
        }
    }
}

#[test]
fn qv_matches_qd() {
    on_every_backend(QvMatchesQd);
}

/// Values with signed zeros in every part: the lanes must give the same zero signs as the scalar types. Negation
/// is the case that differed (the lanes formed 0 - x, which turns -(+0) into +0); the other operations run here too.
#[derive(Clone)]
struct SignedZerosMatchScalar;

/// double-doubles with a zero or signed-zero part: hi in {+0, -0, 1, -1, 2^-60}, lo in {+0, -0}
fn zero_dds() -> Vec<DD> {
    let mut v = Vec::new();
    for hi in [0.0, -0.0, 1.0, -1.0, 2f64.powi(-60)] {
        for lo in [0.0, -0.0] {
            v.push(DD { hi, lo });
        }
    }
    v
}

impl Kernel for SignedZerosMatchScalar {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let zs = zero_dds();
        let qs: Vec<QD> = zs
            .iter()
            .flat_map(|d| {
                [
                    QD {
                        x: [d.hi, d.lo, 0.0, -0.0],
                    },
                    QD {
                        x: [d.hi, d.lo, -0.0, 0.0],
                    },
                ]
            })
            .collect();
        let dd_same = |g: DD, w: DD| same(g.hi, w.hi) && same(g.lo, w.lo);
        let qd_same = |g: QD, w: QD| g.x.iter().zip(w.x.iter()).all(|(a, b)| same(*a, *b));
        for &a in &zs {
            let x = V8::<S>::splat(a.hi);
            assert!(same(x.neg().to_array()[0], -a.hi), "{}: V8 neg {:e}", S::NAME, a.hi);
            for &b in &zs {
                let (va, vb) = (DV::<S>::splat(a), DV::<S>::splat(b));
                let mut ops = vec![("neg", -va, -a), ("add", va + vb, a + b), ("sub", va - vb, a - b)];
                ops.push(("mul", va * vb, a * b));
                if b.hi != 0.0 {
                    ops.push(("div", va / vb, a / b));
                }
                for (name, g, w) in ops {
                    for j in 0..8 {
                        assert!(
                            dd_same(g.lane(j), w),
                            "{}: DV {name} {a:?} {b:?}: {:?} vs {w:?}",
                            S::NAME,
                            g.lane(j)
                        );
                    }
                }
            }
        }
        for &a in &qs {
            for &b in &qs {
                let (va, vb) = (QV::<S>::from_lanes(&[a; 8]), QV::<S>::from_lanes(&[b; 8]));
                let mut ops = vec![("neg", -va, -a), ("add", va + vb, a + b), ("sub", va - vb, a - b)];
                ops.push(("ieee_add", va.ieee_add(vb), a.ieee_add(b)));
                ops.push(("mul", va * vb, a * b));
                for (name, g, w) in ops {
                    for j in 0..8 {
                        assert!(
                            qd_same(g.lane(j), w),
                            "{}: QV {name} {a:?} {b:?}: {:?} vs {w:?}",
                            S::NAME,
                            g.lane(j)
                        );
                    }
                }
            }
        }
        // control: negation as 0 - x, which the lanes used, misses the sign of -(+0)
        let z = DD::ZERO;
        let old = DV::<S> {
            hi: V8::zero().sub(V8::splat(z.hi)),
            lo: V8::zero().sub(V8::splat(z.lo)),
        };
        assert!(
            !dd_same(old.lane(0), -z),
            "{}: control: 0 - x matches -x on +0",
            S::NAME
        );
    }
}

#[test]
fn signed_zeros_match_the_scalar_types() {
    on_every_backend(SignedZerosMatchScalar);
}

/// Negation leaves no negative zero in a lower part: -(hi, +-0) has lo = +0 in DD and on DV's lanes, and every zero
/// lower part of a negated QD or QV is +0; the leading part's sign is flipped as for f64. to_f64 then keeps a zero's
/// sign (the leading part's). The control is the plain sign flip of every part, which leaves -0 in a lower part.
#[derive(Clone)]
struct NegationLowerZerosArePositive;

impl Kernel for NegationLowerZerosArePositive {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let pos = |x: f64| same(x, 0.0);
        for a in zero_dds() {
            let n = -a;
            assert!(same(n.hi, -a.hi), "DD neg {a:?}: hi {:e}", n.hi);
            assert!(pos(n.lo), "DD neg {a:?}: lo {:e}", n.lo);
            assert!(same(n.to_f64(), -a.hi), "DD neg {a:?}: to_f64 {:e}", n.to_f64());
            let v = -DV::<S>::splat(a);
            for j in 0..8 {
                let l = v.lane(j);
                assert!(same(l.hi, n.hi) && same(l.lo, n.lo), "{}: DV neg {a:?}: {l:?}", S::NAME);
            }
            let q = QD {
                x: [a.hi, a.lo, 0.0, -0.0],
            };
            let nq = -q;
            assert!(same(nq.x[0], -a.hi), "QD neg {q:?}: {nq:?}");
            assert!(nq.x[1..].iter().all(|&x| pos(x)), "QD neg {q:?}: {nq:?}");
            assert!(same(nq.to_f64(), -a.hi), "QD neg {q:?}: to_f64 {:e}", nq.to_f64());
            let vq = -QV::<S>::from_lanes(&[q; 8]);
            let (f, nf) = (QV::<S>::from_lanes(&[q; 8]).to_v8().to_array(), vq.to_v8().to_array());
            for j in 0..8 {
                assert!(same(f[j], q.to_f64()), "{}: QV to_v8 {q:?}: {:e}", S::NAME, f[j]);
                assert!(same(nf[j], nq.to_f64()), "{}: QV to_v8 of -{q:?}: {:e}", S::NAME, nf[j]);
                let l = vq.lane(j);
                assert!(
                    l.x.iter().zip(nq.x.iter()).all(|(x, y)| same(*x, *y)),
                    "{}: QV neg {q:?}: {l:?}",
                    S::NAME
                );
            }
            // control: flipping every part's sign leaves -0 in the lower part of -(x, +0)
            if same(a.lo, 0.0) {
                let flip = DV::<S> {
                    hi: V8::splat(a.hi).neg(),
                    lo: V8::splat(a.lo).neg(),
                };
                assert!(
                    !pos(flip.lane(0).lo),
                    "{}: control: a plain sign flip gives lo +0 for {a:?}",
                    S::NAME
                );
            }
        }
    }
}

#[test]
fn negation_lower_zeros_are_positive() {
    on_every_backend(NegationLowerZerosArePositive);
}

/// four-part arrays of n normalized quad-doubles
fn qd_parts(r: &mut Rng, n: usize) -> [Vec<f64>; 4] {
    let mut p: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0; n]);
    for i in 0..n {
        let v = r.dd(10).hi;
        let q = QD::new([
            v,
            v * 2f64.powi(-53) * r.sym(),
            v * 2f64.powi(-106) * r.sym(),
            v * 2f64.powi(-159) * r.sym(),
        ]);
        for k in 0..4 {
            p[k][i] = q.x[k];
        }
    }
    p
}

/// `axpy_parts` is element by element the scalar y + x.mul_f(a), bit for bit, on a length that is not a multiple of 8
/// (lanes and the scalar tail); controls: x's second part dropped must change some element, and unequal lengths panic
#[test]
fn axpy_parts_matches_qd() {
    let mut r = Rng(41);
    let n = 21;
    let (x, y) = (qd_parts(&mut r, n), qd_parts(&mut r, n));
    let a = -0.37;
    fn view(p: &[Vec<f64>; 4]) -> [&[f64]; 4] {
        [&p[0][..], &p[1][..], &p[2][..], &p[3][..]]
    }
    let out = axpy_parts(a, view(&x), view(&y));
    for i in 0..n {
        let s = QD {
            x: [y[0][i], y[1][i], y[2][i], y[3][i]],
        } + QD {
            x: [x[0][i], x[1][i], x[2][i], x[3][i]],
        }
        .mul_f(a);
        assert!(
            (0..4).all(|k| same(out[k][i], s.x[k])),
            "element {i}: {:?} vs {s:?}",
            (0..4).map(|k| out[k][i]).collect::<Vec<_>>()
        );
    }
    let mut xw = x.clone();
    xw[1].iter_mut().for_each(|v| *v = 0.0);
    let wrong = axpy_parts(a, view(&xw), view(&y));
    assert!((0..n).any(|i| (0..4).any(|k| !same(wrong[k][i], out[k][i]))), "control");
    assert!(
        std::panic::catch_unwind(|| axpy_parts(a, view(&x), [&y[0][..n - 1], &y[1][..], &y[2][..], &y[3][..]]))
            .is_err()
    );
}

/// eight parts of one value that overlap and come in no order: each part up to 2^-20 of the one before, a random
/// sign, some zero, and the order shuffled, so that a renormalization moves them
fn raw_parts(r: &mut Rng) -> [f64; 8] {
    let mut x = [0.0; 8];
    x[0] = r.dd(10).hi;
    for i in 1..8 {
        x[i] = if r.next_u64().is_multiple_of(5) {
            0.0
        } else {
            x[i - 1].abs().max(x[0].abs() * 2f64.powi(-20 * i as i32)) * 2f64.powi(-20) * r.sym()
        };
    }
    for i in (1..8).rev() {
        x.swap(i, (r.next_u64() % (i as u64 + 1)) as usize);
    }
    x
}

/// `OV::new` against `OD::new` lane by lane on one backend: the number of lanes whose parts differ in any bit
#[derive(Clone)]
struct OvNewMatchesOdNew;

impl Kernel for OvNewMatchesOdNew {
    type Output = usize;
    /// the renormalization of raw parts on the lanes against the scalar one
    #[inline(always)]
    fn run<S: Simd>(self) -> usize {
        let mut r = Rng(43);
        let mut bad = 0;
        for _ in 0..ROUNDS / 8 {
            let x: [[f64; 8]; 8] = std::array::from_fn(|_| raw_parts(&mut r));
            let v = OV::<S>::new(std::array::from_fn(|k| {
                V8::from_array(std::array::from_fn(|j| x[j][k]))
            }));
            for j in 0..8 {
                let (g, w) = (v.lane(j), OD::new(x[j]));
                bad += !g.x.iter().zip(w.x.iter()).all(|(a, b)| same(*a, *b)) as usize;
            }
        }
        bad
    }
}

/// `OV::new` renormalizes eight parts on the lanes bitwise as `OD::new` does each lane, on every backend, for parts
/// that overlap, include zeros and come in any order. Control: the renormalization moves those parts.
#[test]
fn ov_new_matches_od_new() {
    let ran = simd::for_each_available(OvNewMatchesOdNew);
    assert_eq!(ran.iter().map(|r| r.0).collect::<Vec<_>>(), simd::available());
    assert!(ran.iter().all(|r| r.1 == 0), "lanes that differ: {ran:?}");
    let mut r = Rng(43);
    let x = raw_parts(&mut r);
    assert!(
        !OD::new(x).x.iter().zip(x.iter()).all(|(a, b)| same(*a, *b)),
        "control: the parts are already normalized"
    );
    println!("checked on {:?}", simd::available());
}

/// eight-part arrays of n normalized octo-doubles with all parts in use
fn od_parts(r: &mut Rng, n: usize) -> [Vec<f64>; 8] {
    let mut p: [Vec<f64>; 8] = std::array::from_fn(|_| vec![0.0; n]);
    for i in 0..n {
        let v = r.dd(10).hi;
        let q = OD::new(std::array::from_fn(|k| {
            v * 2f64.powi(-53 * k as i32) * if k == 0 { 1.0 } else { r.sym() }
        }));
        for k in 0..8 {
            p[k][i] = q.x[k];
        }
    }
    p
}

/// `ov::axpy_parts` is element by element the scalar y + x.mul_f(a), bit for bit, on a length that is not a multiple
/// of 8 (lanes and the scalar tail); controls: x's second part dropped must change some element, and unequal lengths
/// panic
#[test]
fn ov_axpy_parts_matches_od() {
    let mut r = Rng(44);
    let n = 21;
    let (x, y) = (od_parts(&mut r, n), od_parts(&mut r, n));
    let a = -0.37;
    fn view(p: &[Vec<f64>; 8]) -> [&[f64]; 8] {
        std::array::from_fn(|k| &p[k][..])
    }
    let out = ov::axpy_parts(a, view(&x), view(&y));
    for i in 0..n {
        let s = OD {
            x: std::array::from_fn(|k| y[k][i]),
        } + OD {
            x: std::array::from_fn(|k| x[k][i]),
        }
        .mul_f(a);
        assert!(
            (0..8).all(|k| same(out[k][i], s.x[k])),
            "element {i}: {:?} vs {s:?}",
            (0..8).map(|k| out[k][i]).collect::<Vec<_>>()
        );
    }
    let mut xw = x.clone();
    xw[1].iter_mut().for_each(|v| *v = 0.0);
    let wrong = ov::axpy_parts(a, view(&xw), view(&y));
    assert!((0..n).any(|i| (0..8).any(|k| !same(wrong[k][i], out[k][i]))), "control");
    let mut short = view(&y);
    short[7] = &y[7][..n - 1];
    assert!(std::panic::catch_unwind(|| ov::axpy_parts(a, view(&x), short)).is_err());
}

/// an octo-double with all eight parts in use, or (one in four) with exact zeros among its parts, so that the
/// renormalization's zero test is taken both ways
fn od8(r: &mut Rng) -> OD {
    let v = r.dd(10).hi;
    let mut x = [0.0; 8];
    x[0] = v;
    let sparse = r.next_u64().is_multiple_of(4);
    for i in 1..8 {
        x[i] = if sparse && r.next_u64().is_multiple_of(2) {
            0.0
        } else {
            x[i - 1].abs().max(v.abs() * 2f64.powi(-53 * i as i32)) * 2f64.powi(-53) * r.sym()
        };
    }
    OD::new(x)
}

/// the lanes of `OV` against `OD` on one backend: the number of lane results that differ in any bit
#[derive(Clone)]
struct OvMatchesOd;

impl Kernel for OvMatchesOd {
    type Output = usize;
    /// every operation of the lanes against the scalar type, counting the lane results that differ
    #[inline(always)]
    fn run<S: Simd>(self) -> usize {
        let mut bad = 0;
        let mut r = Rng(17);
        for _ in 0..ROUNDS / 16 {
            let x: [OD; 8] = std::array::from_fn(|_| od8(&mut r));
            let y: [OD; 8] = std::array::from_fn(|_| od8(&mut r));
            let f: [f64; 8] = std::array::from_fn(|_| r.dd(5).hi);
            let (vx, vy, vf) = (OV::<S>::from_lanes(&x), OV::<S>::from_lanes(&y), V8::<S>::from_array(f));
            let acc = ODotAcc::<S>::zero().add_prod(vx, vy).add(vy).add_prod(vy, vy).finish();
            let lanes = [
                vx + vy,
                vx - vy,
                vx * vy,
                vx / vy,
                vx.div_by(vy, vy.c[0].divisor()),
                vx.abs().sqrt(),
                vx.add_v(vf),
                vx.mul_v(vf),
                -vx,
                vx.abs(),
                acc,
                OV::from_qv(vx.to_qv()),
                OV::from_dv(vx.to_dv()),
                OV::from_v8(vx.to_v8()),
            ];
            for j in 0..8 {
                let want = [
                    x[j] + y[j],
                    x[j] - y[j],
                    x[j] * y[j],
                    x[j] / y[j],
                    x[j] / y[j],
                    x[j].abs().sqrt(),
                    x[j].add_f(f[j]),
                    x[j].mul_f(f[j]),
                    -x[j],
                    x[j].abs(),
                    OdAcc::zero()
                        .add_prod(x[j], y[j])
                        .add(y[j])
                        .add_prod(y[j], y[j])
                        .finish(),
                    OD::from_qd(x[j].to_qd()),
                    OD::from_dd(x[j].to_dd()),
                    OD::from_f64(x[j].to_f64()),
                ];
                for (k, w) in want.iter().enumerate() {
                    let g = lanes[k].lane(j);
                    if !g.x.iter().zip(w.x.iter()).all(|(a, b)| same(*a, *b)) {
                        if bad == 0 {
                            println!("{}: op {k} lane {j}: {g:?} vs {w:?}", S::NAME);
                        }
                        bad += 1;
                    }
                }
            }
            let m = [vx.lt(vy), vx.le(vy), vx.gt(vy), vx.ge(vy), vx.eq(vx)].map(|m| m.bits());
            for j in 0..8 {
                let want = [x[j] < y[j], x[j] <= y[j], x[j] > y[j], x[j] >= y[j], true];
                for (k, w) in want.iter().enumerate() {
                    if (m[k] >> j & 1 == 1) != *w {
                        println!("{}: comparison {k} lane {j}", S::NAME);
                        bad += 1;
                    }
                }
            }
        }
        bad
    }
}

/// `OV` matches `OD` bit for bit on every backend: the arithmetic, the accumulator, the conversions and the
/// comparisons, on values with all parts in use and with zero parts
#[test]
fn ov_matches_od() {
    let ran = simd::for_each_available(OvMatchesOd);
    assert_eq!(ran.iter().map(|r| r.0).collect::<Vec<_>>(), simd::available());
    assert!(ran.iter().all(|r| r.1 == 0), "lanes that differ: {ran:?}");
    println!("checked on {:?}", simd::available());
}

/// Control (feature `mutate`): with two-product's fused multiply-subtract replaced by a plain product on the compile-time
/// backend only (`od::mutate::OV_FMA_PLAIN`), the same check fails on that backend and passes on the others.
#[cfg(feature = "mutate")]
#[test]
fn ov_matches_od_control_fma_on_one_backend() {
    use multidouble::od::mutate;
    mutate::set(mutate::OV_FMA_PLAIN);
    let ran = simd::for_each_available(OvMatchesOd);
    mutate::set(0);
    for (name, bad) in &ran {
        let native = *name == <multidouble::simd::Native as Simd>::NAME;
        println!("{name}: {bad} lane results differ (native {native})");
        assert_eq!(*bad > 0, native, "{name}: {bad}");
    }
}

/// Signed zeros in the parts of octo-doubles: the lanes give the scalar type's zero signs, and negation leaves every
/// zero lower part +0
#[derive(Clone)]
struct OvSignedZeros;

impl Kernel for OvSignedZeros {
    type Output = ();
    /// every operation on signed-zero parts against the scalar type
    #[inline(always)]
    fn run<S: Simd>(self) {
        let mut vals = Vec::new();
        for d in zero_dds() {
            for tail in [0.0, -0.0] {
                let mut x = [tail; 8];
                x[0] = d.hi;
                x[1] = d.lo;
                vals.push(OD { x });
            }
        }
        let same_od = |g: OD, w: OD| g.x.iter().zip(w.x.iter()).all(|(a, b)| same(*a, *b));
        for &a in &vals {
            let n = -a;
            assert!(
                same(n.x[0], -a.x[0]) && n.x[1..].iter().all(|v| same(*v, 0.0)),
                "OD neg {a:?}: {n:?}"
            );
            for &b in &vals {
                let (va, vb) = (OV::<S>::splat(a), OV::<S>::splat(b));
                let mut ops = vec![("neg", -va, -a), ("add", va + vb, a + b), ("sub", va - vb, a - b)];
                ops.push(("mul", va * vb, a * b));
                if b.x[0] != 0.0 {
                    ops.push(("div", va / vb, a / b));
                }
                for (name, g, w) in ops {
                    for j in 0..8 {
                        assert!(
                            same_od(g.lane(j), w),
                            "{}: OV {name} {a:?} {b:?}: {:?} vs {w:?}",
                            S::NAME,
                            g.lane(j)
                        );
                    }
                }
            }
        }
    }
}

/// signed zeros on every backend
#[test]
fn ov_signed_zeros_match_od() {
    on_every_backend(OvSignedZeros);
}

/// the lanes of `OJet<6>` against `OSeries<6>` on one backend, lane j of the jets being the series x_j, y_j: the
/// number of lane coefficients that differ in any bit
#[derive(Clone)]
struct OjetMatchesOseries;

impl Kernel for OjetMatchesOseries {
    type Output = usize;
    /// every jet operation against the scalar series, counting the lane coefficients that differ
    #[inline(always)]
    fn run<S: Simd>(self) -> usize {
        const N: usize = 6;
        let mut bad = 0;
        let mut r = Rng(19);
        let series = |r: &mut Rng, divisor: bool| -> [OSeries<N>; 8] {
            std::array::from_fn(|_| {
                let mut c: [OD; N] = std::array::from_fn(|_| od8(r));
                if divisor {
                    c[0] = OD::from_f64(1.5) + od8(r).mul_pwr2(2f64.powi(-12));
                }
                OSeries { c }
            })
        };
        let jet = |s: &[OSeries<N>; 8]| -> OJet<S, N> {
            OJet::from_coeffs(std::array::from_fn(|k| {
                OV::from_lanes(&std::array::from_fn(|j| s[j].c[k]))
            }))
        };
        for _ in 0..ROUNDS / 200 {
            let (xs, ys) = (series(&mut r, false), series(&mut r, true));
            let p = series(&mut r, false)[0];
            let f = r.dd(5).hi;
            let (x, y) = (jet(&xs), jet(&ys));
            let acc = OJet::<S, N>::fin(OJet::<S, N>::acc1(OJet::<S, N>::acc(OJet::<S, N>::acc0(), x, y), y));
            let mut acc_mut = OJet::<S, N>::acc0();
            OJet::<S, N>::acc_mut(&mut acc_mut, &x, &y);
            let lanes = [
                x + y,
                x - y,
                -x,
                x * y,
                x / y,
                x.mulp(p),
                x.addp(p),
                x.mulf(f),
                x.mul_pwr2(0.125),
                acc,
                OJet::<S, N>::fin(acc_mut),
            ];
            for j in 0..8 {
                let (a, b) = (xs[j], ys[j]);
                let want = [
                    a + b,
                    a - b,
                    -a,
                    a * b,
                    a / b,
                    a * p,
                    a + p,
                    a.mul_f(f),
                    OSeries {
                        c: a.c.map(|v| v.mul_pwr2(0.125)),
                    },
                    OSeries {
                        c: std::array::from_fn(|k| {
                            let mut s = OdAcc::zero();
                            for i in 0..=k {
                                s = s.add_prod(a.c[i], b.c[k - i]);
                            }
                            s.add(b.c[k]).finish()
                        }),
                    },
                    a * b,
                ];
                for (n, w) in want.iter().enumerate() {
                    for k in 0..N {
                        let g = lanes[n].c[k].lane(j);
                        if !g.x.iter().zip(w.c[k].x.iter()).all(|(u, v)| same(*u, *v)) {
                            if bad == 0 {
                                println!("{}: op {n} lane {j} order {k}: {g:?} vs {:?}", S::NAME, w.c[k]);
                            }
                            bad += 1;
                        }
                    }
                }
                for k in 0..N {
                    let c = a.c[k];
                    let rounded = [
                        (x.coef_qd(k).lane(j).x, c.to_qd().x),
                        (QV::from_dv(x.coef(k)).lane(j).x, QD::from_dd(c.to_dd()).x),
                    ];
                    bad += rounded
                        .iter()
                        .filter(|(g, w)| !g.iter().zip(w.iter()).all(|(u, v)| same(*u, *v)))
                        .count();
                }
            }
        }
        bad
    }
}

/// `OJet` matches `OSeries` bit for bit lane by lane on every backend: the arithmetic, `mulp` and `addp` with a series,
/// the accumulator by value and in place, and the coefficients rounded to quad-double and double-double
#[test]
fn ojet_matches_oseries() {
    let ran = simd::for_each_available(OjetMatchesOseries);
    assert_eq!(ran.iter().map(|r| r.0).collect::<Vec<_>>(), simd::available());
    assert!(ran.iter().all(|r| r.1 == 0), "lane coefficients that differ: {ran:?}");
    println!("checked on {:?}", simd::available());
}

/// Control (feature `mutate`): with two-product's fused multiply-subtract replaced by a plain product on the
/// compile-time backend only (`od::mutate::OV_FMA_PLAIN`), the jet check fails on that backend and passes on the others
#[cfg(feature = "mutate")]
#[test]
fn ojet_matches_oseries_control_fma_on_one_backend() {
    use multidouble::od::mutate;
    mutate::set(mutate::OV_FMA_PLAIN);
    let ran = simd::for_each_available(OjetMatchesOseries);
    mutate::set(0);
    for (name, bad) in &ran {
        let native = *name == <multidouble::simd::Native as Simd>::NAME;
        println!("{name}: {bad} lane coefficients differ (native {native})");
        assert_eq!(*bad > 0, native, "{name}: {bad}");
    }
}

/// the lanes of `Ou` against its formulas in scalar octo-double on one backend: the number of lane values and tangents
/// that differ in any bit
#[derive(Clone)]
struct OuMatchesOd;

impl Kernel for OuMatchesOd {
    type Output = usize;
    /// every dual operation against the scalar formulas, counting the lane parts that differ
    #[inline(always)]
    fn run<S: Simd>(self) -> usize {
        let mut bad = 0;
        let mut r = Rng(23);
        for _ in 0..ROUNDS / 40 {
            let (xv, xd, yd): ([OD; 8], [OD; 8], [OD; 8]) = (
                std::array::from_fn(|_| od8(&mut r)),
                std::array::from_fn(|_| od8(&mut r)),
                std::array::from_fn(|_| od8(&mut r)),
            );
            let yv: [OD; 8] = std::array::from_fn(|_| OD::from_f64(1.5) + od8(&mut r).mul_pwr2(2f64.powi(-12)));
            let cd: [DD; 8] = std::array::from_fn(|_| r.dd(3));
            let f = r.dd(5).hi;
            let x = Ou::<S> {
                v: OV::from_lanes(&xv),
                d: OV::from_lanes(&xd),
            };
            let y = Ou::<S> {
                v: OV::from_lanes(&yv),
                d: OV::from_lanes(&yd),
            };
            let c = DV::<S>::load(&cd.map(|d| d.hi), &cd.map(|d| d.lo));
            let acc = Ou::<S>::fin(Ou::<S>::acc1(
                Ou::<S>::accc(Ou::<S>::acc(Ou::<S>::acc0(), x, y), y, c),
                x,
            ));
            let lanes = [x + y, x - y, -x, x * y, x / y, x.mulc(c), x.mulf(f), x.addc(c), acc];
            for j in 0..8 {
                let (a, ad, b, bd, cj) = (xv[j], xd[j], yv[j], yd[j], OD::from_dd(cd[j]));
                let prod = OdAcc::zero().add_prod(a, bd).add_prod(ad, b).finish();
                let q = a / b;
                let want = [
                    (a + b, ad + bd),
                    (a - b, ad - bd),
                    (-a, -ad),
                    (a * b, prod),
                    (q, (ad - q * bd) / b),
                    (a * cj, ad * cj),
                    (a.mul_f(f), ad.mul_f(f)),
                    (a + cj, ad),
                    (
                        OdAcc::zero().add_prod(a, b).add_prod(b, cj).add(a).finish(),
                        OdAcc::zero()
                            .add_prod(a, bd)
                            .add_prod(ad, b)
                            .add_prod(bd, cj)
                            .add(ad)
                            .finish(),
                    ),
                ];
                for (n, (wv, wd)) in want.iter().enumerate() {
                    for (g, w) in [(lanes[n].v.lane(j), wv), (lanes[n].d.lane(j), wd)] {
                        if !g.x.iter().zip(w.x.iter()).all(|(u, v)| same(*u, *v)) {
                            if bad == 0 {
                                println!("{}: op {n} lane {j}: {g:?} vs {w:?}", S::NAME);
                            }
                            bad += 1;
                        }
                    }
                }
            }
        }
        bad
    }
}

/// `Ou` matches its scalar octo-double formulas bit for bit lane by lane on every backend: the arithmetic, the
/// constants and the accumulator, value and tangent
#[test]
fn ou_matches_od() {
    let ran = simd::for_each_available(OuMatchesOd);
    assert_eq!(ran.iter().map(|r| r.0).collect::<Vec<_>>(), simd::available());
    assert!(ran.iter().all(|r| r.1 == 0), "lane parts that differ: {ran:?}");
    println!("checked on {:?}", simd::available());
}

/// Control (feature `mutate`): with two-product's fused multiply-subtract replaced by a plain product on the
/// compile-time backend only (`od::mutate::OV_FMA_PLAIN`), the dual check fails on that backend and passes on the
/// others
#[cfg(feature = "mutate")]
#[test]
fn ou_matches_od_control_fma_on_one_backend() {
    use multidouble::od::mutate;
    mutate::set(mutate::OV_FMA_PLAIN);
    let ran = simd::for_each_available(OuMatchesOd);
    mutate::set(0);
    for (name, bad) in &ran {
        let native = *name == <multidouble::simd::Native as Simd>::NAME;
        println!("{name}: {bad} lane parts differ (native {native})");
        assert_eq!(*bad > 0, native, "{name}: {bad}");
    }
}

/// The accumulator's former name `DotAcc` stays a working alias of `DDotAcc`, in both the generic and the `native` forms,
/// struct literal included, so code written for it keeps compiling.
#[test]
#[allow(deprecated)]
fn ddotacc_old_name_still_works() {
    use multidouble::native::{DotAcc as NativeDotAcc, V8};
    let z = V8::splat(0.0);
    let a: NativeDotAcc = NativeDotAcc { s: z, e: z };
    let b = multidouble::native::DDotAcc::zero();
    let c: multidouble::dv::DotAcc<multidouble::simd::Native> = multidouble::dv::DDotAcc::zero();
    assert_eq!(a.finish().hi.to_array(), b.finish().hi.to_array());
    assert_eq!(c.finish().hi.to_array(), b.finish().hi.to_array());
}
