//! Ball arithmetic on double-double numbers: a [`Ball`] is a midpoint m (a double-double, exactly hi + lo) and a radius
//! r (an f64), and stands for every real x with |x - m| <= r. Each operation returns a ball that contains the exact
//! result for every choice of its operands in theirs, so a chain of operations encloses the exact value of the
//! expression: the arithmetic of computer-assisted proofs, at double-double cost.
//!
//! The midpoint of a result is the double-double operation on the midpoints, and the radius adds two terms, each
//! rounded up (every f64 step of the radius is rounded to nearest and then moved one step up with `next_up`, which
//! bounds the exact value from above, subnormal and zero results included):
//!
//! * the spread of the exact results over the operands' balls: r_a + r_b for a sum, |m_a| r_b + |m_b| r_a + r_a r_b
//!   for a product, (|m_a| r_b + |m_b| r_a) / (|m_b| (|m_b| - r_b)) for a quotient, r / sqrt(m) for a square root;
//! * the rounding error of the double-double operation on the midpoints, from the proved bound of its algorithm,
//!   with u = 2^-53:
//!   - `+` is Algorithm 6 (AccurateDWPlusDW) of M. Joldes, J.-M. Muller and V. Popescu, "Tight and rigorous error
//!     bounds for basic building blocks of double-word arithmetic", ACM Trans. Math. Softw. 44(2), 2017, step for
//!     step, whose relative error is at most 3u^2 / (1 - 4u) (their theorem, proved formally by J.-M. Muller and
//!     L. Rideau, ACM Trans. Math. Softw. 48(1), 2022); taken here as 4u^2 of the computed sum;
//!   - `*` forms (p, e) = 2Prod(x_h, y_h), then RN(x_h y_l + e) and RN(x_l y_h + that) by fused multiply-adds, and
//!     Fast2Sum, which is none of that paper's algorithms. Its error is x_l y_l plus the two roundings: with
//!     |x_l| <= u |x_h|, |y_l| <= u |y_h| and |e| <= u |x_h y_h|, the first rounds a value of at most 2u |x_h y_h|
//!     and the second one of at most (3u + 2u^2) |x_h y_h|, so the error is at most (6u^2 + 2u^3) |x_h y_h|; taken
//!     here as 7u^2 |x_h| |y_h|. A rounding into the subnormal range errs by at most 2^-1075 instead (and so does a
//!     two-product whose error term underflows), so 2^-1073 is added for them;
//!   - `/` is [`DD::fast_div`], Algorithm 17 (DWDivDW2) of the same paper, whose relative error is at most
//!     15u^2 + 56u^3 (their Theorem 7.1, proved formally by Muller and Rideau); taken here as 16u^2 of the computed
//!     quotient, which also covers the subnormal roundings of its low-order terms while the operands and the
//!     quotient are at least 2^-900 in magnitude (each such rounding moves it by at most 2^-1075 / 2^-900 relative);
//!   - the square root is [`DD::sqrt`], Algorithm 8 of V. Lefevre, N. Louvet, J.-M. Muller, J. Picot and L. Rideau
//!     (ACM Trans. Math. Softw. 49(1), 2023), within 25/8 u^2 relative (their Theorem 3.5); taken here as 4u^2 of
//!     the computed root.
//!
//! The proved bounds assume that no step overflows, and the quotient's that its operands and result are in
//! [2^-900, 2^900] in magnitude (zero aside). Outside those ranges the result's radius is infinite: the ball is the
//! whole line, a result that carries no information but is never wrong. So is it when a divisor's ball contains zero,
//! or a square root's ball a negative number, and when an operand's midpoint or radius is not finite. The margin for
//! subnormal roundings is argued above, not proved formally.
//!
//! The operations are scalar double-double arithmetic only, so they give the same bits on every SIMD backend.
//!
//! ```
//! use multidouble::ball::Ball;
//! use multidouble::dd::DD;
//!
//! // a ball around sqrt 2 whose square certainly contains 2
//! let r = Ball::from_f64(2.0).sqrt();
//! assert!((r * r).contains(DD::from_f64(2.0)) && r.rad() < 1e-31);
//! ```
use crate::dd::{pow2i, two_sum, DD};
use std::ops::{Add, Div, Mul, Neg, Sub};

/// Deliberate breakage of the balls' radii for the controls of the tests (feature `mutate`).
pub mod mutate {
    /// every operation's rounding term left out of the radius, as if the midpoint's operation were exact
    pub const NO_ROUND: u32 = 1;
    /// the product's r_a r_b left out of its spread
    pub const NO_CROSS: u32 = 2;
    /// the quotient's spread with |m_b|^2 in place of |m_b| (|m_b| - r_b), as if the divisor were its midpoint
    pub const DIV_NO_SHRINK: u32 = 3;
    /// the square root's spread by the tangent's slope, r / (2 sqrt(m)), in place of r / sqrt(m)
    pub const SQRT_TANGENT: u32 = 4;
    /// number of ids
    pub const N: u32 = 4;
    /// the mutations' descriptions, by id
    pub const NAMES: [&str; 5] = [
        "none",
        "balls: no rounding term",
        "balls: no r_a r_b in a product",
        "balls: a quotient's divisor taken as its midpoint",
        "balls: a square root's spread by its tangent",
    ];

    #[cfg(feature = "mutate")]
    thread_local!(static ID: std::cell::Cell<u32> = const { std::cell::Cell::new(0) });

    /// select the mutation for the current thread (0 = none)
    #[cfg(feature = "mutate")]
    pub fn set(id: u32) {
        ID.with(|m| m.set(id));
    }

    /// whether mutation id is selected in the current thread
    #[cfg(feature = "mutate")]
    #[inline]
    pub fn on(id: u32) -> bool {
        ID.with(|m| m.get() == id)
    }

    /// whether mutation id is selected: never, without the feature `mutate`
    #[cfg(not(feature = "mutate"))]
    #[inline]
    pub fn on(_id: u32) -> bool {
        false
    }
}

/// 4u^2 = 2^-104, above 3u^2 / (1 - 4u) / (1 - 3u^2 / (1 - 4u)): the sum's error from its computed value
const K_ADD: f64 = pow2i(-104);
/// 7u^2, above 6u^2 + 2u^3: the product's error from |x_h| |y_h|
const K_MUL: f64 = 7.0 * pow2i(-106);
/// 16u^2 = 2^-102, above (15u^2 + 56u^3) / (1 - 15u^2 - 56u^3) and the subnormal roundings in range: the quotient's
/// error from its computed value
const K_DIV: f64 = pow2i(-102);
/// 4u^2, above (25/8) u^2 / (1 - (25/8) u^2): the square root's error from its computed value
const K_SQRT: f64 = pow2i(-104);
/// 2^-1073: the product's bound on its subnormal roundings
const TINY: f64 = pow2i(-1073);
/// the largest midpoint magnitude whose operations cannot overflow
const BIG: f64 = pow2i(1020);
/// the range of a quotient's operands and result
const DIV_LO: f64 = pow2i(-900);
const DIV_HI: f64 = pow2i(900);

/// a + b rounded up, for a, b >= 0 (an exact zero sum stays zero: a sum of nonnegative f64 rounds to zero only when it
/// is zero)
#[inline]
fn add_up(a: f64, b: f64) -> f64 {
    let s = a + b;
    if s == 0.0 {
        0.0
    } else {
        s.next_up()
    }
}

/// a b rounded up, for a, b >= 0 (zero when either is)
#[inline]
fn mul_up(a: f64, b: f64) -> f64 {
    if a == 0.0 || b == 0.0 {
        0.0
    } else {
        (a * b).next_up()
    }
}

/// a / b rounded up, for a >= 0 and b > 0
#[inline]
fn div_up(a: f64, b: f64) -> f64 {
    if a == 0.0 {
        0.0
    } else {
        (a / b).next_up()
    }
}

/// the parts of x summed exactly by a two-sum, the larger first so that no intermediate step overflows where the sum
/// does not
#[inline]
fn canon(x: DD) -> (f64, f64) {
    if x.hi.abs() >= x.lo.abs() {
        two_sum(x.hi, x.lo)
    } else {
        two_sum(x.lo, x.hi)
    }
}

/// an upper bound on |hi + lo|
#[inline]
fn mag_dd(x: DD) -> f64 {
    add_up(x.hi.abs(), x.lo.abs())
}

/// a lower bound on |hi + lo| for a double word (|lo| <= ulp(hi) / 2), at least 0
#[inline]
fn mig_dd(x: DD) -> f64 {
    (x.hi.abs() - x.lo.abs()).next_down().max(0.0)
}

/// A real number within `rad` of `mid`: the closed interval [mid - rad, mid + rad], with `mid` a double word (hi + lo
/// exactly, |lo| <= ulp(hi) / 2) and `rad` >= 0, possibly infinite (the module's documentation)
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Ball {
    mid: DD,
    rad: f64,
}

impl Ball {
    pub const ZERO: Ball = Ball {
        mid: DD::ZERO,
        rad: 0.0,
    };
    pub const ONE: Ball = Ball { mid: DD::ONE, rad: 0.0 };

    /// The ball of center mid and radius rad. The parts of mid are taken in either order and summed by a two-sum,
    /// exactly, so that the midpoint is a double word of the same value. A NaN radius is infinite, and so is the radius
    /// of a midpoint whose sum is not finite.
    ///
    /// # Panics
    /// `rad` is negative.
    pub fn new(mid: DD, rad: f64) -> Ball {
        assert!(rad.is_nan() || rad >= 0.0, "Ball::new: negative radius {rad}");
        let (hi, lo) = canon(mid);
        // + 0.0 turns a negative zero radius into +0
        let rad = if rad.is_nan() || !hi.is_finite() || !lo.is_finite() {
            f64::INFINITY
        } else {
            rad + 0.0
        };
        Ball {
            mid: DD { hi, lo: lo + 0.0 },
            rad,
        }
    }
    /// x exactly
    pub fn exact(x: DD) -> Ball {
        Ball::new(x, 0.0)
    }
    /// x exactly
    pub fn from_f64(x: f64) -> Ball {
        Ball::new(DD::from_f64(x), 0.0)
    }
    /// the midpoint
    pub fn mid(self) -> DD {
        self.mid
    }
    /// the radius
    pub fn rad(self) -> f64 {
        self.rad
    }
    /// whether the ball is bounded: a finite midpoint and radius
    pub fn is_finite(self) -> bool {
        self.mid.hi.is_finite() && self.rad.is_finite()
    }
    /// the whole line, about m: an infinite radius
    fn unbounded(m: DD) -> Ball {
        Ball {
            mid: m,
            rad: f64::INFINITY,
        }
    }
    /// an upper bound on |x| over the ball, infinite for the whole line
    pub fn mag(self) -> f64 {
        if !self.is_finite() {
            return f64::INFINITY;
        }
        add_up(mag_dd(self.mid), self.rad)
    }
    /// a lower bound on |x| over the ball, 0 where the ball may contain zero
    pub fn mig(self) -> f64 {
        (mig_dd(self.mid) - self.rad).next_down().max(0.0)
    }
    /// an f64 at most the ball's least point, mid - rad, and minus infinity for the whole line
    pub fn lower(self) -> f64 {
        if !self.is_finite() {
            return f64::NEG_INFINITY;
        }
        ((self.mid.hi + self.mid.lo).next_down() - self.rad).next_down()
    }
    /// an f64 at least the ball's greatest point, mid + rad, and infinity for the whole line
    pub fn upper(self) -> f64 {
        if !self.is_finite() {
            return f64::INFINITY;
        }
        ((self.mid.hi + self.mid.lo).next_up() + self.rad).next_up()
    }
    /// whether mid - rad >= 0 exactly: as hi = RN(hi + lo) and rounding is monotonic, hi > rad gives mid >= rad and
    /// hi < rad gives mid < rad, and where hi = rad the sign of lo decides
    fn nonnegative(self) -> bool {
        self.mid.hi > self.rad || (self.mid.hi == self.rad && self.mid.lo >= 0.0)
    }
    /// an upper bound on |x - mid| for a double-double x (its parts in either order), by the sum's bound; infinite
    /// where either is not finite
    fn dist(self, x: DD) -> f64 {
        let (hi, lo) = canon(x);
        let d = DD { hi, lo } - self.mid;
        if !(self.mid.hi.is_finite() && hi.is_finite() && d.hi.is_finite()) {
            return f64::INFINITY;
        }
        let m = mag_dd(d);
        add_up(m, mul_up(K_ADD, m))
    }
    /// whether x (a double-double, its parts in either order) is certainly in the ball: its parts are finite, and an
    /// upper bound on |x - mid| is at most rad. False only says that the bound did not show it.
    pub fn contains(self, x: DD) -> bool {
        x.hi.is_finite() && x.lo.is_finite() && self.dist(x) <= self.rad
    }
    /// whether the ball certainly contains every point of `other`
    pub fn contains_ball(self, other: Ball) -> bool {
        add_up(self.dist(other.mid), other.rad) <= self.rad
    }
    /// whether `other` certainly lies in the ball's interior, at a distance from its edge: the inclusion that
    /// Krawczyk's test and other fixed-point arguments ask for
    pub fn interior(self, other: Ball) -> bool {
        add_up(self.dist(other.mid), other.rad) < self.rad
    }
    /// The square root of every point of the ball, which must be certainly nonnegative (otherwise the radius is
    /// infinite, about the root of the midpoint or zero)
    pub fn sqrt(self) -> Ball {
        if !self.is_finite() {
            return Ball::unbounded(self.mid.sqrt());
        }
        if self.mid.hi == 0.0 && self.rad == 0.0 {
            return Ball::ZERO;
        }
        if self.mid.hi <= 0.0 || !self.nonnegative() {
            return Ball::unbounded(if self.mid.hi > 0.0 { self.mid.sqrt() } else { DD::ZERO });
        }
        let z = self.mid.sqrt();
        let round = if mutate::on(mutate::NO_ROUND) {
            0.0
        } else {
            mul_up(K_SQRT, mag_dd(z))
        };
        // |sqrt(x) - sqrt(m)| = |x - m| / (sqrt(x) + sqrt(m)) <= r / sqrt(m)
        let spread = if self.rad == 0.0 {
            0.0
        } else {
            let s = mig_dd(self.mid).sqrt().next_down();
            if s.is_nan() || s <= 0.0 {
                return Ball::unbounded(z);
            }
            let s = if mutate::on(mutate::SQRT_TANGENT) { s + s } else { s };
            div_up(self.rad, s)
        };
        Ball {
            mid: z,
            rad: add_up(spread, round),
        }
    }
    /// 1 / x over the ball (`Ball::ONE / self`)
    pub fn recip(self) -> Ball {
        Ball::ONE / self
    }
}

impl Neg for Ball {
    type Output = Ball;
    /// exact
    fn neg(self) -> Ball {
        Ball {
            mid: -self.mid,
            rad: self.rad,
        }
    }
}

impl Add for Ball {
    type Output = Ball;
    fn add(self, b: Ball) -> Ball {
        let z = self.mid + b.mid;
        let fits = self.mid.hi.abs() <= BIG && b.mid.hi.abs() <= BIG && z.hi.is_finite();
        if !(fits && self.rad.is_finite() && b.rad.is_finite()) {
            return Ball::unbounded(z);
        }
        let round = if mutate::on(mutate::NO_ROUND) {
            0.0
        } else {
            mul_up(K_ADD, mag_dd(z))
        };
        Ball {
            mid: z,
            rad: add_up(add_up(self.rad, b.rad), round),
        }
    }
}

impl Sub for Ball {
    type Output = Ball;
    fn sub(self, b: Ball) -> Ball {
        self + (-b)
    }
}

impl Mul for Ball {
    type Output = Ball;
    fn mul(self, b: Ball) -> Ball {
        let z = self.mid * b.mid;
        let (ah, bh) = (self.mid.hi.abs(), b.mid.hi.abs());
        let fits = ah <= BIG && bh <= BIG && mul_up(ah, bh) <= BIG && z.hi.is_finite();
        if !(fits && self.rad.is_finite() && b.rad.is_finite()) {
            return Ball::unbounded(z);
        }
        let (ma, mb) = (mag_dd(self.mid), mag_dd(b.mid));
        let cross = if mutate::on(mutate::NO_CROSS) {
            0.0
        } else {
            mul_up(self.rad, b.rad)
        };
        let spread = add_up(add_up(mul_up(ma, b.rad), mul_up(mb, self.rad)), cross);
        // a zero midpoint makes the product exact
        let round = if mutate::on(mutate::NO_ROUND) || ah == 0.0 || bh == 0.0 {
            0.0
        } else {
            add_up(mul_up(K_MUL, mul_up(ah, bh)), TINY)
        };
        Ball {
            mid: z,
            rad: add_up(spread, round),
        }
    }
}

impl Div for Ball {
    type Output = Ball;
    fn div(self, b: Ball) -> Ball {
        let z = if self.mid.hi == 0.0 {
            DD::ZERO
        } else {
            self.mid.fast_div(b.mid)
        };
        if !(self.is_finite() && b.is_finite()) {
            return Ball::unbounded(z);
        }
        // lb <= |m_b|, den <= |y| over b's ball
        let lb = mig_dd(b.mid);
        let den = (lb - b.rad).next_down();
        if den.is_nan() || den <= 0.0 {
            return Ball::unbounded(z);
        }
        let round = if self.mid.hi == 0.0 || mutate::on(mutate::NO_ROUND) {
            0.0
        } else {
            let inside = |v: f64| (DIV_LO..=DIV_HI).contains(&v.abs());
            if !(inside(self.mid.hi) && inside(b.mid.hi) && inside(z.hi)) {
                return Ball::unbounded(z);
            }
            mul_up(K_DIV, mag_dd(z))
        };
        // |x / y - m_a / m_b| <= (|m_a| / |m_b|) (r_b / (|m_b| - r_b)) + r_a / (|m_b| - r_b), as two quotients so that
        // no product of the operands' scales underflows
        let shrunk = if mutate::on(mutate::DIV_NO_SHRINK) { lb } else { den };
        let spread = add_up(
            mul_up(div_up(mag_dd(self.mid), lb), div_up(b.rad, shrunk)),
            div_up(self.rad, shrunk),
        );
        Ball {
            mid: z,
            rad: add_up(spread, round),
        }
    }
}
