//! `QD::from_sum` and `qv::renorm4_any`: four parts given in any order, summed exactly and renormalized. Checked
//! against exact dyadic arithmetic (`exact::Dy`), bitwise `QD::new` on normalized parts, and the 8 lanes bitwise the
//! scalar on every backend this CPU runs. Control: `renorm4`, which assumes ordered parts (and was `QD::new` before it
//! took parts in any order), must fail the exactness check on unordered ones.
//! The lanes' fast path and their pass-through of parts already normalized are checked against the scalar too, with
//! controls that drop their tests.
mod common;
use common::Rng;
use multidouble::dd::DD;
use multidouble::exact::Dy;
use multidouble::qd::{renorm4, renorm4_any, QD};
use multidouble::qv;
use multidouble::simd::{self, Kernel, Simd};
use multidouble::v8::V8;
use std::cmp::Ordering;

const N: usize = 40000;

/// CodeRabbit's case on PR #32: two cancelling pairs, out of order, whose sum is zero
const CANCEL: [f64; 4] = [1.0, 1e16, -1.0, -1e16];

/// the unit in the last place of a finite x (the subnormal spacing for x = 0 and subnormal x), exactly
fn ulp(x: f64) -> Dy {
    let e = ((x.to_bits() >> 52) & 0x7ff) as i64;
    Dy::from_f64(1.0).ldexp(if e == 0 { -1074 } else { e - 1075 })
}

/// r sums exactly to c and is normalized: zero parts only after the nonzero ones, each part at most the ulp of the one
/// before
fn exact_and_normalized(c: [f64; 4], r: [f64; 4]) -> bool {
    if !Dy::sum(&c).sub(&Dy::sum(&r)).is_zero() {
        return false;
    }
    (0..3).all(|k| {
        if r[k] == 0.0 {
            r[k + 1..].iter().all(|&x| x == 0.0)
        } else {
            Dy::from_f64(r[k + 1]).cmp_abs(&ulp(r[k])) != Ordering::Greater
        }
    })
}

/// +1 or -1 with equal odds
fn sign(r: &mut Rng) -> f64 {
    if r.next_u64() & 1 == 0 {
        1.0
    } else {
        -1.0
    }
}

/// a double with a random sign and an exponent in [lo, hi], zero one time in eight
fn double(r: &mut Rng, lo: i32, hi: i32) -> f64 {
    if r.next_u64().is_multiple_of(8) {
        return 0.0;
    }
    let e = lo + (r.next_u64() % (hi - lo + 1) as u64) as i32;
    (1.0 + r.unit()) * 2f64.powi(e) * sign(r)
}

/// the parts of a normalized quad-double from quad-double arithmetic
fn normalized(r: &mut Rng) -> [f64; 4] {
    let (a, b) = (r.dd(30), r.dd(30));
    QD::from_dd(a)
        .add_dd(DD::new(b.hi * 2f64.powi(-106), b.lo * 2f64.powi(-106)))
        .x
}

/// x in a random order (Fisher-Yates)
fn permuted(r: &mut Rng, mut x: [f64; 4]) -> [f64; 4] {
    for i in (1..4).rev() {
        x.swap(i, (r.next_u64() % (i as u64 + 1)) as usize);
    }
    x
}

/// unordered parts: a normalized quad-double's parts permuted, cancelling pairs, four independent doubles over a wide
/// range of exponents, and four in nearby binades (carries between parts)
fn unordered(r: &mut Rng, i: usize) -> [f64; 4] {
    match i % 4 {
        0 => {
            let x = normalized(r);
            permuted(r, x)
        }
        1 => {
            let (x, y) = (double(r, -60, 60), double(r, -60, 60));
            let z = if r.next_u64() & 1 == 0 { -y } else { y * 2f64.powi(-70) };
            permuted(r, [x, y, -x, z])
        }
        2 => std::array::from_fn(|_| double(r, -120, 120)),
        _ => {
            let e = (r.next_u64() % 41) as i32 - 20;
            std::array::from_fn(|_| double(r, e, e + 3))
        }
    }
}

/// `QD::from_sum` gives zero for CANCEL, and every unordered case sums exactly to a normalized result
#[test]
fn from_sum_is_exact_in_any_order() {
    let z = QD::from_sum([CANCEL[0], CANCEL[1], CANCEL[2], CANCEL[3]]);
    assert!(z.x.iter().all(|&x| x == 0.0), "{:?}", z.x);
    let mut r = Rng(17);
    let bad: Vec<[f64; 4]> = (0..N)
        .map(|i| unordered(&mut r, i))
        .filter(|&c| !exact_and_normalized(c, renorm4_any(c[0], c[1], c[2], c[3])))
        .collect();
    assert!(
        bad.is_empty(),
        "{} of {N} not exact or not normalized, e.g. {:?}",
        bad.len(),
        &bad[..bad.len().min(3)]
    );
}

/// parts on which QD::new's quick two-sums are exact, normalized ones among them, keep its bits
#[test]
fn from_sum_is_new_on_normalized_parts() {
    let mut r = Rng(19);
    for i in 0..N {
        let c = match i % 4 {
            0 => normalized(&mut r),
            3 => {
                // the parts the pinned systems of src/linalg.rs and the Python tests give QD::new
                let d = r.dd(30);
                [d.hi, d.lo, d.lo * 3.1e-17, d.hi * 7.3e-49]
            }
            1 => {
                let d = r.dd(300);
                [d.hi, d.lo, 0.0, 0.0]
            }
            _ => [double(&mut r, -1000, 1000), 0.0, 0.0, 0.0],
        };
        let (a, b) = (
            QD::from_sum([c[0], c[1], c[2], c[3]]),
            QD::new([c[0], c[1], c[2], c[3]]),
        );
        assert!(
            a.x.iter().zip(b.x).all(|(p, q)| p.to_bits() == q.to_bits()),
            "{c:?}: {:?} against {:?}",
            a.x,
            b.x
        );
    }
}

/// the check can fail: `renorm4` gives 1 for CANCEL, and misses on a share of the other unordered parts
#[test]
fn renorm4_fails_the_check_on_unordered_parts() {
    let z = renorm4(CANCEL[0], CANCEL[1], CANCEL[2], CANCEL[3]);
    assert!(!exact_and_normalized(CANCEL, z), "{z:?}");
    let mut r = Rng(17);
    let missed = (0..N)
        .map(|i| unordered(&mut r, i))
        .filter(|&c| !exact_and_normalized(c, renorm4(c[0], c[1], c[2], c[3])))
        .count();
    println!("renorm4 misses {missed} of {N} unordered cases");
    assert!(missed >= N / 10, "renorm4 missed only {missed} of {N}");
}

/// `qv::renorm4_any` on 8 lanes of mixed normalized, unordered and non-finite parts against the scalar, bit for bit
#[derive(Clone)]
struct LanesMatchScalar;

impl Kernel for LanesMatchScalar {
    type Output = ();
    /// the check on the backend S
    #[inline(always)]
    fn run<S: Simd>(self) {
        let mut r = Rng(23);
        for round in 0..N / 8 {
            // lanes mixing normalized and unordered parts, and non-finite ones, which keep renorm4
            let c: [[f64; 4]; 8] = std::array::from_fn(|j| match (round + j) % 5 {
                0 => normalized(&mut r),
                4 if j == 7 => [f64::INFINITY, 1.0, f64::NAN, 2.0],
                k => unordered(&mut r, k),
            });
            let part = |k: usize| V8::<S>::load(&std::array::from_fn::<f64, 8, _>(|j| c[j][k]));
            let v = qv::renorm4_any(part(0), part(1), part(2), part(3));
            let mut out = [[0.0f64; 8]; 4];
            for k in 0..4 {
                v[k].store(&mut out[k]);
            }
            for j in 0..8 {
                let want = renorm4_any(c[j][0], c[j][1], c[j][2], c[j][3]);
                for k in 0..4 {
                    let (a, b) = (out[k][j], want[k]);
                    assert!(
                        a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan()),
                        "{:?}: lane {:?}",
                        c[j],
                        a
                    );
                }
            }
        }
    }
}

/// LanesMatchScalar on every backend this CPU runs
#[test]
fn renorm4_any_lanes_match_scalar() {
    let ran: Vec<&str> = simd::for_each_available(LanesMatchScalar)
        .into_iter()
        .map(|r| r.0)
        .collect();
    assert_eq!(ran, simd::available());
    println!("checked on {ran:?}");
}

/// parts on `qv::renorm4_any`'s fast path, each at most 2^-53 of the one before (some exactly, some
/// with zero or subnormal tails), the lead in [2^-1000, 2^1000)
fn ladder(r: &mut Rng) -> [f64; 4] {
    let mut c = [double(r, -1000, 999), 0.0, 0.0, 0.0];
    for k in 1..4 {
        let u = match r.next_u64() % 4 {
            0 => sign(r),
            1 => 0.0,
            _ => r.sym(),
        };
        c[k] = c[k - 1] * 2f64.powi(-53) * u;
    }
    c
}

/// parts off the fast path: a lead of 2^1000 or more; the largest double with ladder parts whose first
/// two overflow in the scalar's Grow-Expansion but not in `renorm4`, or that overflow in both; a part
/// above 2^-53 of the one before; parts not finite
fn off_ladder(r: &mut Rng) -> [f64; 4] {
    let t = ladder(r);
    match r.next_u64() % 6 {
        0 => [2f64.powi(1000) * (1.0 + r.unit()) * sign(r), 2f64.powi(946), t[2], t[3]],
        1 => [f64::MAX, 2f64.powi(970), -(2f64.powi(917)), 0.0],
        5 => [f64::MAX, f64::MAX * 2f64.powi(-53), f64::MAX * 2f64.powi(-106), 0.0],
        2 => [t[0], t[0] * 2f64.powi(-52) * (1.0 + r.unit()), t[2], t[3]],
        3 => [f64::INFINITY, 1.0, 0.0, 0.0],
        _ => [1.0, f64::NAN, 0.0, 0.0],
    }
}

/// a block of lanes all on the fast path (normalized parts among them), all unordered, or all but one
/// on it
fn fast_path_block(r: &mut Rng, round: usize) -> [[f64; 4]; 8] {
    let odd = (r.next_u64() % 8) as usize;
    std::array::from_fn(|j| match round % 4 {
        0 | 1 if j % 3 == 2 => normalized(r),
        0 | 1 => ladder(r),
        2 => unordered(r, j),
        _ if j == odd => off_ladder(r),
        _ => ladder(r),
    })
}

/// `qv::renorm4_any`, or for a control its fast path without one test: 1 the ladder, 2 the result's
/// normalization, 3 the lead's bound
#[derive(Clone, Copy)]
struct FastPath(u8);

impl Kernel for FastPath {
    /// lanes that differ from the scalar `renorm4_any`, and blocks wholly on the fast path
    type Output = (usize, usize);
    #[inline(always)]
    fn run<S: Simd>(self) -> (usize, usize) {
        let mut r = Rng(29);
        let (mut differ, mut fast) = (0, 0);
        for round in 0..N / 8 {
            let c = fast_path_block(&mut r, round);
            let part = |k: usize| V8::<S>::load(&std::array::from_fn::<f64, 8, _>(|j| c[j][k]));
            let (c0, c1, c2, c3) = (part(0), part(1), part(2), part(3));
            let rn = qv::renorm4(c0, c1, c2, c3);
            let h = V8::splat(2f64.powi(-53));
            let below = |a: V8<S>, b: V8<S>| a.abs().ge(b.abs().mul(V8::splat(2f64.powi(53))));
            let tests = [
                below(c0, c1).and(below(c1, c2)).and(below(c2, c3)),
                (0..3).fold(c0.eq(c0).or(c0.ne(c0)), |m, k| {
                    m.and(h.mul(rn[k].abs()).ge(rn[k + 1].abs()))
                }),
                V8::splat(2f64.powi(1000)).gt(c0.abs()),
            ];
            let on = |skip: usize| {
                (0..3)
                    .filter(|&k| k + 1 != skip)
                    .fold(tests[0].or(tests[0].not()), |m, k| m.and(tests[k]))
            };
            fast += (on(0).bits() == 0xff) as usize;
            let v = if self.0 > 0 && on(self.0 as usize).bits() == 0xff {
                rn
            } else {
                qv::renorm4_any(c0, c1, c2, c3)
            };
            let mut out = [[0.0f64; 8]; 4];
            for k in 0..4 {
                v[k].store(&mut out[k]);
            }
            for (j, cj) in c.iter().enumerate() {
                let want = renorm4_any(cj[0], cj[1], cj[2], cj[3]);
                differ += (0..4).any(|k| {
                    let (a, b) = (out[k][j], want[k]);
                    a.to_bits() != b.to_bits() && !(a.is_nan() && b.is_nan())
                }) as usize;
            }
        }
        (differ, fast)
    }
}

/// `qv::renorm4_any` bitwise the scalar on blocks on, off and partly off its fast path, on every
/// backend this CPU runs, a third of the blocks on it at least. Controls: dropping the ladder test or
/// the lead's bound changes bits. Dropping the normalization test changes none here; it stays so that
/// the fast path rests on exactness alone.
#[test]
fn renorm4_any_fast_path_matches_scalar() {
    for (b, (differ, fast)) in simd::for_each_available(FastPath(0)) {
        println!("{b}: {fast} of {} blocks on the fast path", N / 8);
        assert_eq!(differ, 0, "{b}");
        assert!(fast >= N / 8 / 3, "{b}: {fast} blocks on the fast path");
    }
    for skip in [1, 3] {
        for (b, (differ, _)) in simd::for_each_available(FastPath(skip)) {
            println!("{b}: test {skip} dropped, {differ} lanes differ");
            assert!(differ > 0, "{b}: test {skip} dropped and no lane differs");
        }
    }
}

/// normalized parts that `qv::renorm4_any` passes through as they are: from quad-double arithmetic, and parts that each
/// tie with half the ulp of the one before (round-to-even keeps it), with a random sign
fn absorbing(r: &mut Rng, tie: bool) -> [f64; 4] {
    if tie {
        let s = sign(r);
        [s, s * 2f64.powi(-53), s * 2f64.powi(-106), s * 2f64.powi(-159)]
    } else {
        normalized(r)
    }
}

/// a block of lanes all absorbing (round % 5 of 0 or 3, a tie in lane 0 for 3), or all but one, whose parts are
/// normalized with signed zero tails (1), are above 2^1000 (2), or do not absorb the next (4)
fn absorbing_block(r: &mut Rng, round: usize) -> [[f64; 4]; 8] {
    let odd = (r.next_u64() % 8) as usize;
    std::array::from_fn(|j| {
        let x = absorbing(r, round % 5 == 3 && j == 0);
        match round % 5 {
            1 if j == odd => [x[0], x[1], -0.0, 0.0],
            2 if j == odd => x.map(|v| v * 2f64.powi(1000)),
            4 if j == odd => [1.0, 1.5 * 2f64.powi(-53), 2f64.powi(-110), 2f64.powi(-170)],
            _ => x,
        }
    })
}

/// `qv::renorm4_any`, or for the control parts that absorb the next passed through without the test that the lower
/// three are nonzero
#[derive(Clone, Copy)]
struct Absorbing(bool);

impl Kernel for Absorbing {
    /// lanes that differ from the scalar `renorm4_any`, and blocks passed through
    type Output = (usize, usize);
    #[inline(always)]
    fn run<S: Simd>(self) -> (usize, usize) {
        let mut r = Rng(31);
        let (mut differ, mut through) = (0, 0);
        for round in 0..N / 8 {
            let c = absorbing_block(&mut r, round);
            let part = |k: usize| V8::<S>::load(&std::array::from_fn::<f64, 8, _>(|j| c[j][k]));
            let p = [part(0), part(1), part(2), part(3)];
            let z = V8::<S>::zero();
            let lead = V8::splat(2f64.powi(1000)).gt(p[0].abs());
            let absorb = (0..3).fold(lead, |m, k| m.and(p[k].add(p[k + 1]).eq(p[k])));
            let nonzero = p[1].ne(z).and(p[2].ne(z)).and(p[3].ne(z));
            through += (absorb.and(nonzero).bits() == 0xff) as usize;
            let v = if self.0 && absorb.bits() == 0xff {
                p
            } else {
                qv::renorm4_any(p[0], p[1], p[2], p[3])
            };
            let mut out = [[0.0f64; 8]; 4];
            for k in 0..4 {
                v[k].store(&mut out[k]);
            }
            for (j, cj) in c.iter().enumerate() {
                let want = renorm4_any(cj[0], cj[1], cj[2], cj[3]);
                differ += (0..4).any(|k| out[k][j].to_bits() != want[k].to_bits()) as usize;
            }
        }
        (differ, through)
    }
}

/// `qv::renorm4_any` bitwise the scalar on blocks of normalized parts it passes through as they are, ties included,
/// and on blocks with one lane it must not pass through, on every backend this CPU runs, two blocks in five passed
/// through. Control: passing parts through without the test that the lower three are nonzero turns -0 tails into +0
/// in the scalar's result only.
#[test]
fn renorm4_any_passes_absorbing_parts_through() {
    for (b, (differ, through)) in simd::for_each_available(Absorbing(false)) {
        println!("{b}: {through} of {} blocks passed through", N / 8);
        assert_eq!(differ, 0, "{b}");
        assert!(through >= N / 8 * 2 / 5, "{b}: {through} blocks passed through");
    }
    for (b, (differ, _)) in simd::for_each_available(Absorbing(true)) {
        println!("{b}: nonzero test dropped, {differ} lanes differ");
        assert!(differ > 0, "{b}: nonzero test dropped and no lane differs");
    }
}
