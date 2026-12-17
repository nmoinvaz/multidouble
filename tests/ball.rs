//! Ball arithmetic (`ball::Ball`) against exact dyadic arithmetic (`exact::Dy`), which shares no code with it: every
//! point of the operands' balls, sampled at fixed dyadic fractions of their radii, maps into the result's ball; exact
//! operands give radii near the rounding bounds; and the cases outside the bounds' ranges give the whole line. The
//! controls (feature `mutate`, `ball::mutate`) drop one term of a radius each, and the enclosure must then fail.
use multidouble::ball::Ball;
use multidouble::dd::{pow2i, DD};
use multidouble::exact::Dy;
use std::cmp::Ordering;

/// u^2 = 2^-106
const U2: f64 = 1.232595164407831e-32;

/// xorshift64*
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    /// uniform in [0, 1)
    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 * 2f64.powi(-53)
    }
    /// uniform in lo..=hi
    fn int(&mut self, lo: i32, hi: i32) -> i32 {
        lo + (self.next() % (hi - lo + 1) as u64) as i32
    }
    fn sign(&mut self) -> f64 {
        if self.next() & 1 == 0 {
            1.0
        } else {
            -1.0
        }
    }
}

fn dy(x: DD) -> Dy {
    Dy::sum(&[x.hi, x.lo])
}

fn dyf(x: f64) -> Dy {
    Dy::from_f64(x)
}

/// -1, 0 or 1
fn sign(x: &Dy) -> i32 {
    if x.is_zero() {
        0
    } else if x.neg {
        -1
    } else {
        1
    }
}

/// a <= b exactly
fn le(a: &Dy, b: &Dy) -> bool {
    sign(&b.sub(a)) >= 0
}

/// the ball's ends mid - rad and mid + rad, exactly
fn ends(b: Ball) -> (Dy, Dy) {
    let (m, r) = (dy(b.mid()), dyf(b.rad()));
    (m.sub(&r), m.add(&r))
}

/// whether v lies in the ball, exactly
fn holds(b: Ball, v: &Dy) -> bool {
    let d = v.sub(&dy(b.mid()));
    d.cmp_abs(&dyf(b.rad())) != Ordering::Greater
}

/// the fractions t of the radius at which a ball is sampled, mid + t rad
const T: [f64; 6] = [-1.0, -0.75, -0.5, 0.0, 0.5, 1.0];

/// the points mid + t rad, exactly
fn points(b: Ball) -> Vec<Dy> {
    T.iter().map(|&t| dy(b.mid()).add(&dyf(b.rad()).mul(&dyf(t)))).collect()
}

/// a double word of magnitude about 2^e: hi = +-(1 + f) 2^e, lo up to ulp(hi) / 2 of either sign
fn word(r: &mut Rng, e: i32) -> DD {
    // pow2i: powi at run time gives 0 below 2^-1023
    let hi = r.sign() * (1.0 + r.unit()) * pow2i(e);
    let lo = r.sign() * r.unit() * hi.abs() * 2f64.powi(-53);
    DD::new(hi, lo)
}

/// The radius of a sampled ball about m: zero, at the rounding's scale, wide (2^-40 to 2^-20 of |m|) or very wide
/// (a quarter of |m|), by kind 0..4
fn radius(r: &mut Rng, m: DD, kind: u64) -> f64 {
    let a = m.hi.abs();
    match kind {
        0 => 0.0,
        1 => a * 2f64.powi(-r.int(100, 106)) * r.unit(),
        2 => a * 2f64.powi(-r.int(20, 40)) * r.unit(),
        _ => a * 0.25 * r.unit(),
    }
}

/// a ball about a word of magnitude 2^e, e in lo..=hi, of radius kind `kind` (or a random one for kind 4)
fn ball(r: &mut Rng, lo: i32, hi: i32, kind: u64) -> Ball {
    let e = r.int(lo, hi);
    let m = word(r, e);
    let kind = if kind == 4 { r.next() % 4 } else { kind };
    Ball::new(m, radius(r, m, kind))
}

/// The misses of an enclosure test: of the result of `op` on each operand pair, the point pairs (x, y) of the
/// operands whose exact result `inside` does not place in it; returns (misses, point pairs checked, results that were
/// the whole line)
fn misses(
    pairs: &[(Ball, Ball)],
    op: impl Fn(Ball, Ball) -> Ball,
    inside: impl Fn(Ball, &Dy, &Dy) -> bool,
) -> (usize, usize, usize) {
    let (mut miss, mut n, mut whole) = (0, 0, 0);
    for &(a, b) in pairs {
        let z = op(a, b);
        if !z.is_finite() {
            whole += 1;
            continue;
        }
        for x in points(a) {
            for y in points(b) {
                n += 1;
                if !inside(z, &x, &y) {
                    miss += 1;
                }
            }
        }
    }
    (miss, n, whole)
}

/// Operand pairs for the sum and the difference: magnitudes 2^-60 to 2^60 apart by up to 2^60, and pairs that
/// cancel to 2^-30, 2^-80 or 2^-120 of the operands
fn sum_pairs(seed: u64, kind: u64) -> Vec<(Ball, Ball)> {
    let mut r = Rng(seed);
    (0..2000)
        .map(|i| {
            let a = ball(&mut r, -60, 60, kind);
            let b = if i % 4 == 0 {
                let near = a.mid() + word(&mut r, a.mid().hi.abs().log2() as i32 - [30, 80, 120][i % 3]);
                let k = if kind == 4 { r.next() % 4 } else { kind };
                Ball::new(-near, radius(&mut r, near, k))
            } else {
                ball(&mut r, -60, 60, kind)
            };
            (a, b)
        })
        .collect()
}

/// Operand pairs for the product: magnitudes 2^-300 to 2^300, and pairs whose products underflow (2^-560 each)
fn mul_pairs(seed: u64, kind: u64) -> Vec<(Ball, Ball)> {
    let mut r = Rng(seed);
    (0..2000)
        .map(|i| {
            if i % 8 == 0 {
                (ball(&mut r, -560, -500, kind), ball(&mut r, -560, -500, kind))
            } else {
                (ball(&mut r, -300, 300, kind), ball(&mut r, -300, 300, kind))
            }
        })
        .collect()
}

/// Operand pairs for the quotient: magnitudes 2^-300 to 2^300, and every 8th pair 2^-890 to 2^-600, where
/// |m_b| (|m_b| - r_b) underflows; the divisor's radius at most a quarter of its midpoint, so that its ball excludes
/// zero
fn div_pairs(seed: u64, kind: u64) -> Vec<(Ball, Ball)> {
    let mut r = Rng(seed);
    (0..2000)
        .map(|i| {
            let (lo, hi) = if i % 8 == 0 { (-890, -600) } else { (-300, 300) };
            (ball(&mut r, lo, hi, kind), ball(&mut r, lo, hi, kind))
        })
        .collect()
}

fn sum_inside(z: Ball, x: &Dy, y: &Dy) -> bool {
    holds(z, &x.add(y))
}

fn diff_inside(z: Ball, x: &Dy, y: &Dy) -> bool {
    holds(z, &x.sub(y))
}

fn prod_inside(z: Ball, x: &Dy, y: &Dy) -> bool {
    holds(z, &x.mul(y))
}

/// x / y in [lo, hi], exactly: lo y <= x <= hi y for y > 0, the reverse for y < 0
fn quot_inside(z: Ball, x: &Dy, y: &Dy) -> bool {
    let (lo, hi) = ends(z);
    let (a, b) = (lo.mul(y), hi.mul(y));
    if sign(y) > 0 {
        le(&a, x) && le(x, &b)
    } else {
        le(x, &a) && le(&b, x)
    }
}

/// sqrt(x) in [lo, hi] for x >= 0, exactly: (lo <= 0 or lo^2 <= x) and hi >= 0 and x <= hi^2
fn root_inside(z: Ball, x: &Dy) -> bool {
    let (lo, hi) = ends(z);
    (sign(&lo) <= 0 || le(&lo.mul(&lo), x)) && sign(&hi) >= 0 && le(x, &hi.mul(&hi))
}

/// Balls for the square root: midpoints 2^-1000 to 2^1000, and every 8th one subnormal (2^-1070 to 2^-1023), radii
/// at most a quarter of them, so certainly positive
fn root_balls(seed: u64, kind: u64) -> Vec<Ball> {
    let mut r = Rng(seed);
    (0..3000)
        .map(|i| {
            let (lo, hi) = if i % 8 == 0 { (-1070, -1023) } else { (-1000, 1000) };
            let mut b = ball(&mut r, lo, hi, kind);
            if b.mid().hi < 0.0 {
                b = -b;
            }
            b
        })
        .collect()
}

/// Balls for the square root that reach zero: midpoints 2^-1000 to 2^1000, and radius hi where that leaves mid - rad
/// = lo >= 0, otherwise the f64 just below hi
fn zero_balls(seed: u64) -> Vec<Ball> {
    let mut r = Rng(seed);
    (0..1000)
        .map(|_| {
            let e = r.int(-1000, 1000);
            let m = word(&mut r, e);
            let m = if m.hi < 0.0 { -m } else { m };
            let rad = if m.lo >= 0.0 { m.hi } else { m.hi.next_down() };
            Ball::new(m, rad)
        })
        .collect()
}

/// the square root's misses, points checked and whole lines
fn root_misses(balls: &[Ball]) -> (usize, usize, usize) {
    let (mut miss, mut n, mut whole) = (0, 0, 0);
    for &b in balls {
        let z = b.sqrt();
        if !z.is_finite() {
            whole += 1;
            continue;
        }
        for x in points(b) {
            n += 1;
            if !root_inside(z, &x) {
                miss += 1;
            }
        }
    }
    (miss, n, whole)
}

/// Pass, written before the first run: over 2000 operand pairs each, with radii of every kind, and 36 point pairs
/// per pair, no exact sum, difference, product or quotient falls outside its result's ball, and over 3000 balls, and
/// 1000 more that reach zero, no exact square root (as lo^2 <= x <= hi^2); no result is the whole line, these
/// operands being in the bounds' ranges. The product's pairs include products down to 2^-1120, below the subnormals,
/// the quotient's operands down to 2^-890, and the roots' balls subnormal midpoints, at least 300 of them nonzero.
#[test]
fn results_contain_the_exact_values() {
    let sub = root_balls(5, 4)
        .iter()
        .filter(|b| b.mid().hi != 0.0 && b.mid().hi < f64::MIN_POSITIVE)
        .count();
    println!("square root: {sub} subnormal midpoints");
    assert!(sub >= 300, "{sub} subnormal midpoints");
    let cases: [(&str, (usize, usize, usize)); 6] = [
        ("sum", misses(&sum_pairs(1, 4), |a, b| a + b, sum_inside)),
        ("difference", misses(&sum_pairs(2, 4), |a, b| a - b, diff_inside)),
        ("product", misses(&mul_pairs(3, 4), |a, b| a * b, prod_inside)),
        ("quotient", misses(&div_pairs(4, 4), |a, b| a / b, quot_inside)),
        ("square root", root_misses(&root_balls(5, 4))),
        ("square root to zero", root_misses(&zero_balls(12))),
    ];
    for (name, (miss, n, whole)) in cases {
        println!("{name}: {miss} of {n} exact values outside, {whole} whole lines");
        assert!(
            miss == 0 && whole == 0 && n > 0,
            "{name}: {miss} misses, {whole} whole lines"
        );
    }
}

/// the largest of |exact - z| / scale over the pairs of exact operands, for an operation whose exact value is dyadic
fn worst_rounding(
    pairs: &[(Ball, Ball)],
    op: impl Fn(Ball, Ball) -> Ball,
    exact: impl Fn(&Dy, &Dy) -> Dy,
    scale: impl Fn(Ball, Ball, Ball) -> f64,
) -> (f64, f64) {
    let (mut err, mut rad) = (0.0f64, 0.0f64);
    for &(a, b) in pairs {
        let z = op(a, b);
        let e = exact(&dy(a.mid()), &dy(b.mid())).sub(&dy(z.mid()));
        let s = scale(a, b, z);
        err = err.max(e.to_f64().abs() / s);
        rad = rad.max(z.rad() / s);
    }
    (err, rad)
}

/// Pass, written before the first run: on exact operands (zero radii), the measured rounding errors are at most the
/// proved or derived bounds, 3u^2 / (1 - 4u) of |x + y| for sums and (6u^2 + 2u^3) |x_h y_h| for products (the
/// latter away from underflow), and the radii at most 1.01 times the module's constants, 4u^2 of |z| and 7u^2 of
/// |x_h| |y_h| (with the 2^-1073 for subnormal roundings, which these operands do not reach); the quotient's and the
/// root's radii at most 16.2u^2 and 4.05u^2 of |z|; and the spread of wide balls is at most 1 + 2^-40 times its exact
/// value r_a + r_b, |m_a| r_b + |m_b| r_a + r_a r_b, plus the rounding term.
#[test]
fn exact_operands_give_tight_radii() {
    let mag = |z: Ball| z.mid().hi.abs();
    let (se, sr) = worst_rounding(&sum_pairs(6, 0), |a, b| a + b, |x, y| x.add(y), |_, _, z| mag(z));
    let pairs: Vec<(Ball, Ball)> = mul_pairs(7, 0)
        .into_iter()
        .enumerate()
        .filter(|(i, _)| i % 8 != 0)
        .map(|p| p.1)
        .collect();
    let (pe, pr) = worst_rounding(
        &pairs,
        |a, b| a * b,
        |x, y| x.mul(y),
        |a, b, _| a.mid().hi.abs() * b.mid().hi.abs(),
    );
    println!("sum: error {:.4} u^2, radius {:.4} u^2", se / U2, sr / U2);
    println!("product: error {:.4} u^2, radius {:.4} u^2", pe / U2, pr / U2);
    assert!(se <= 3.0 * U2 * 1.000001 && sr <= 4.04 * U2, "sum: {se:e} {sr:e}");
    assert!(pe <= 6.000001 * U2 && pr <= 7.07 * U2, "product: {pe:e} {pr:e}");
    let mut q = 0.0f64;
    for (a, b) in div_pairs(8, 0) {
        let z = a / b;
        q = q.max(z.rad() / mag(z));
    }
    let mut s = 0.0f64;
    for b in root_balls(9, 0) {
        let z = b.sqrt();
        s = s.max(z.rad() / mag(z));
    }
    println!(
        "quotient: radius {:.4} u^2; square root: radius {:.4} u^2",
        q / U2,
        s / U2
    );
    assert!(q <= 16.2 * U2 && s <= 4.05 * U2, "quotient {q:e}, root {s:e}");
    // the spreads of wide balls against their exact values
    let mut worst = 0.0f64;
    for (a, b) in sum_pairs(10, 2) {
        let z = a + b;
        let exact = a.rad() + b.rad();
        worst = worst.max((z.rad() - 4.05 * U2 * mag(z)) / exact);
    }
    for (a, b) in mul_pairs(11, 2)
        .into_iter()
        .enumerate()
        .filter(|(i, _)| i % 8 != 0)
        .map(|p| p.1)
    {
        let z = a * b;
        let (ma, mb) = (a.mid().hi.abs(), b.mid().hi.abs());
        let exact = ma * b.rad() + mb * a.rad() + a.rad() * b.rad();
        worst = worst.max((z.rad() - 7.07 * U2 * ma * mb) / exact);
    }
    println!("wide balls: radius at most {worst:.15} of the exact spread");
    assert!(worst <= 1.0 + 2f64.powi(-40), "{worst}");
}

/// Pass, written before the first run: the whole line comes back where a bound does not apply or the result is
/// unbounded: a divisor's ball containing zero, a quotient of operands below 2^-900, a square root of a ball reaching
/// below zero, a sum near overflow, an operand with an infinite radius and a quotient whose spread overflows; a ball
/// contains its own points and not one just outside, contains a smaller ball, has no interior room for itself, and
/// its lower, upper, mig and mag bound its exact ends.
#[test]
fn edges_and_inclusions() {
    let one = Ball::from_f64(1.0);
    assert!(
        !(one / Ball::new(DD::from_f64(1.0), 2.0)).is_finite(),
        "divisor containing zero"
    );
    let tiny = Ball::from_f64(2f64.powi(-950));
    assert!(!(tiny / one).is_finite(), "quotient below 2^-900");
    assert!(
        !Ball::new(DD::from_f64(1.0), 1.5).sqrt().is_finite(),
        "root of a ball reaching below zero"
    );
    let huge = Ball::from_f64(2f64.powi(1021));
    assert!(!(huge + huge).is_finite(), "sum near overflow");
    assert!(
        !(one + Ball::new(DD::ONE, f64::INFINITY)).is_finite(),
        "infinite radius"
    );
    // [1 - 2^1000, 1 + 2^1000] over 2^-100: the spread 2^1100 overflows, so the radius is infinite, and not NaN
    let q = Ball::new(DD::ONE, 2f64.powi(1000)) / Ball::from_f64(2f64.powi(-100));
    assert!(q.rad() == f64::INFINITY, "an overflowed spread gave {}", q.rad());
    assert_eq!(
        Ball::new(DD { hi: 1.0, lo: 0.5 }, 0.0).mid(),
        DD::from_f64(1.5),
        "midpoint as a double word"
    );
    let b = Ball::new(DD::ONE, 2f64.powi(-60));
    assert!(b.contains(DD::new(1.0, 2f64.powi(-61))) && !b.contains(DD::new(1.0, 2f64.powi(-59))));
    assert!(b.contains_ball(Ball::new(DD::new(1.0, 2f64.powi(-62)), 2f64.powi(-62))));
    assert!(!b.interior(b) && b.interior(Ball::new(DD::ONE, 2f64.powi(-61))));
    let (lo, hi) = ends(b);
    assert!(
        le(&dyf(b.lower()), &lo) && le(&hi, &dyf(b.upper())),
        "lower or upper inside the ball"
    );
    assert!(
        le(&dyf(b.mig()), &lo) && le(&hi, &dyf(b.mag())),
        "mig or mag inside the ball"
    );
    // an exact zero numerator: 0 / [1, 3] is 0 exactly, and [-1, 1] / [1, 3] within 1
    let z = Ball::ZERO / Ball::new(DD::from_f64(2.0), 1.0);
    assert!(z.mid() == DD::ZERO && z.rad() == 0.0);
    let w = Ball::new(DD::ZERO, 1.0) / Ball::new(DD::from_f64(2.0), 1.0);
    assert!(w.rad() >= 1.0 && w.rad() <= 1.0 + 1e-15, "{}", w.rad());
}

/// Pass, written before the first run, at the ends of f64's range:
/// - the words -3 2^970 and f64::MAX, the larger second, make a finite midpoint equal to their exact sum;
/// - the whole line, about NaN or about 1 / 0, has lower -inf, upper and mag +inf, and mig 0;
/// - the whole line contains 1 and the words f64::MAX, f64::MAX (a real whose sum overflows), but not NaN or +-inf;
/// - the root of 2^-1074 exactly holds 2^-537 within 4.05u^2 of it, and the root of [0, 2] is finite and holds 0 and
///   sqrt 2, with a radius in [1, 1 + 2^-40];
/// - 2^-600 over itself, exactly, is finite and holds 1 within 16.2u^2; and 2^900 +- 2^899 over itself is finite and
///   holds 3 and 1/3, with a radius in [2, 2 + 2^-40].
#[test]
fn ends_of_the_range() {
    let big = 3.0 * 2f64.powi(970);
    let m = Ball::new(DD { hi: -big, lo: f64::MAX }, 0.0);
    let exact = dyf(f64::MAX).sub(&dyf(big));
    assert!(m.is_finite() && m.mid().lo.is_finite(), "{:?}", m.mid());
    assert!(dy(m.mid()).sub(&exact).is_zero(), "midpoint {:?}", m.mid());
    for w in [Ball::from_f64(f64::NAN), Ball::ONE / Ball::ZERO] {
        assert!(
            w.lower() == f64::NEG_INFINITY && w.upper() == f64::INFINITY,
            "{} {}",
            w.lower(),
            w.upper()
        );
        assert!(w.mag() == f64::INFINITY && w.mig() == 0.0, "{} {}", w.mag(), w.mig());
    }
    let whole = Ball::new(DD::ONE, f64::INFINITY);
    assert!(
        whole.contains(DD::ONE)
            && whole.contains(DD {
                hi: f64::MAX,
                lo: f64::MAX
            })
    );
    for x in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(
            !whole.contains(DD::from_f64(x)) && !whole.contains(DD { hi: 1.0, lo: x }),
            "contains {x}"
        );
    }
    let r = Ball::from_f64(f64::from_bits(1)).sqrt();
    let root = dyf(2f64.powi(-537));
    assert!(
        r.is_finite() && holds(r, &root) && r.rad() <= 4.05 * U2 * 2f64.powi(-537),
        "{r:?}"
    );
    let r = Ball::new(DD::ONE, 1.0).sqrt();
    assert!(
        r.is_finite() && root_inside(r, &dyf(0.0)) && root_inside(r, &dyf(2.0)),
        "{r:?}"
    );
    assert!(r.rad() >= 1.0 && r.rad() <= 1.0 + 2f64.powi(-40), "{}", r.rad());
    let t = Ball::from_f64(2f64.powi(-600));
    let q = t / t;
    assert!(q.is_finite() && holds(q, &dyf(1.0)) && q.rad() <= 16.2 * U2, "{q:?}");
    let wide = Ball::new(DD::from_f64(2f64.powi(900)), 2f64.powi(899));
    let q = wide / wide;
    let (x1, x3) = (dyf(2f64.powi(899)), dyf(3.0 * 2f64.powi(899)));
    assert!(
        q.is_finite() && quot_inside(q, &x3, &x1) && quot_inside(q, &x1, &x3),
        "{q:?}"
    );
    assert!(q.rad() >= 2.0 && q.rad() <= 2.0 + 2f64.powi(-40), "{}", q.rad());
}

#[cfg(feature = "mutate")]
mod controls {
    use super::*;
    use multidouble::ball::mutate;

    /// run f with mutation id selected in this thread
    fn with<R>(id: u32, f: impl FnOnce() -> R) -> R {
        mutate::set(id);
        let r = f();
        mutate::set(0);
        r
    }

    /// Pass, written before the first run: without the rounding term, exact operands' sums, products, quotients and
    /// roots fall outside their balls, each at least once.
    #[test]
    fn control_no_rounding_term() {
        with(mutate::NO_ROUND, || {
            let cases = [
                ("sum", misses(&sum_pairs(1, 0), |a, b| a + b, sum_inside).0),
                ("product", misses(&mul_pairs(3, 0), |a, b| a * b, prod_inside).0),
                ("quotient", misses(&div_pairs(4, 0), |a, b| a / b, quot_inside).0),
                ("square root", root_misses(&root_balls(5, 0)).0),
            ];
            for (name, miss) in cases {
                println!("control, no rounding term: {name} {miss} misses");
                assert!(miss > 0, "control: {name} without its rounding term went unseen");
            }
        });
    }

    /// Pass, written before the first run: without r_a r_b, products of wide balls fall outside at their corners.
    #[test]
    fn control_no_cross_term() {
        let miss = with(mutate::NO_CROSS, || {
            misses(&mul_pairs(3, 3), |a, b| a * b, prod_inside).0
        });
        println!("control, no r_a r_b: {miss} misses");
        assert!(miss > 0, "control: the missing r_a r_b went unseen");
    }

    /// Pass, written before the first run: with the divisor taken as its midpoint, quotients by wide balls fall
    /// outside.
    #[test]
    fn control_divisor_as_midpoint() {
        let miss = with(mutate::DIV_NO_SHRINK, || {
            misses(&div_pairs(4, 3), |a, b| a / b, quot_inside).0
        });
        println!("control, the divisor as its midpoint: {miss} misses");
        assert!(miss > 0, "control: the divisor's radius went unseen");
    }

    /// Pass, written before the first run: with the tangent's slope 1 / (2 sqrt(m)) for the root's spread, the roots
    /// of balls that reach zero fall outside, as the root's curve leaves its tangent there.
    #[test]
    fn control_root_by_its_tangent() {
        let miss = with(mutate::SQRT_TANGENT, || root_misses(&zero_balls(12)).0);
        println!("control, the root's spread by its tangent: {miss} misses");
        assert!(miss > 0, "control: the root's slope near zero went unseen");
    }
}
