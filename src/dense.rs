//! Dense double-double linear algebra in one fixed order of operations: the inverse (`inv`), the solution of a square
//! system (`solve`), least squares with (A^T A)^-1 (`lstsq`) and the eigensystem of a symmetric matrix (`eigh`). Each
//! works in double-double and corrects its result with residuals formed in quad-double. A double-double method alone
//! errs by about cond(A) 2^-104, 14 digits at cond(A) = 10^17; the corrections bring the error back to about 2^-104
//! relative while cond(A) 2^-104 stays well below one.
//!
//! The results are the same bits on every machine. Nothing runs on threads. Sums over a column's rows run on 8-row lane
//! vectors (`DV`, `QV`, `DDotAcc`, `QDotAcc`, each lane bitwise the scalar operation on every backend), and their 8
//! lane sums are added in lane order. Scalings are by powers of two taken from the exponent bits, and no libm function
//! is called. Matrices are `DdMat`s: column-major with the leading dimension `ld_for(rows)`, the padding rows zero.
use crate::dd::DD;
use crate::dv::{DDotAcc, DV};
use crate::linalg::{axpy_rows, dd_axpy, ld_for, DDLu, DdLuControl, BLOCKED_MIN};
use crate::qd::{QdAcc, QD};
use crate::qv::{QDotAcc, QV};
use crate::simd::{self, Kernel, Simd};
use crate::v8::V8;
use std::cmp::Ordering;

/// A dense double-double matrix, column-major with leading dimension `ld = ld_for(rows)` (a multiple of 8, so that
/// columns run on 8-row lane vectors). The padding rows are zero.
#[derive(Clone, Debug, PartialEq)]
pub struct DdMat {
    pub rows: usize,
    pub cols: usize,
    pub ld: usize,
    pub hi: Vec<f64>,
    pub lo: Vec<f64>,
}

/// the f64 values of each part of a rows x cols `DdMat`, its rows padded to a multiple of 8, or None where those
/// overflow a usize or their bytes `isize::MAX`, the most a `Vec` holds
fn padded_size(rows: usize, cols: usize) -> Option<usize> {
    let size = rows.checked_next_multiple_of(8)?.checked_mul(cols)?;
    (size.checked_mul(8)? <= isize::MAX as usize).then_some(size)
}

impl DdMat {
    /// the rows x cols zero matrix; panics if its padded storage does not fit in memory (`padded_size`)
    pub fn zeros(rows: usize, cols: usize) -> DdMat {
        let size = padded_size(rows, cols);
        let size = size.unwrap_or_else(|| panic!("a {rows} x {cols} matrix does not fit in memory"));
        DdMat {
            rows,
            cols,
            ld: ld_for(rows),
            hi: vec![0.0; size],
            lo: vec![0.0; size],
        }
    }

    /// the identity of order n
    pub fn eye(n: usize) -> DdMat {
        let mut m = DdMat::zeros(n, n);
        for i in 0..n {
            m.set(i, i, DD::ONE);
        }
        m
    }

    /// entry (i, j) = f(i, j); f is not called for an empty matrix
    pub fn from_fn(rows: usize, cols: usize, mut f: impl FnMut(usize, usize) -> DD) -> DdMat {
        let mut m = DdMat::zeros(rows, cols);
        if rows == 0 || cols == 0 {
            return m;
        }
        for j in 0..cols {
            for i in 0..rows {
                m.set(i, j, f(i, j));
            }
        }
        m
    }

    /// From row-major hi and lo arrays of rows x cols entries, each entry the exact sum of its two parts (`DD::new`).
    /// Err for a size whose padded storage does not fit in memory (`padded_size`), arrays of another length, or an
    /// entry that is not finite.
    pub fn from_rows(rows: usize, cols: usize, hi: &[f64], lo: &[f64]) -> Result<DdMat, String> {
        let len = rows.checked_mul(cols);
        if len.is_none() || padded_size(rows, cols).is_none() {
            return Err(format!("{rows} x {cols} entries do not fit in memory"));
        }
        if Some(hi.len()) != len || Some(lo.len()) != len {
            return Err(format!("{rows} x {cols} entries expected in both parts"));
        }
        let mut m = DdMat::zeros(rows, cols);
        if rows == 0 || cols == 0 {
            return Ok(m);
        }
        for i in 0..rows {
            for j in 0..cols {
                let v = DD::new(hi[i * cols + j], lo[i * cols + j]);
                if !(v.hi.is_finite() && v.lo.is_finite()) {
                    return Err(format!("entry ({i}, {j}) is not finite"));
                }
                m.set(i, j, v);
            }
        }
        Ok(m)
    }

    /// entry (i, j); panics outside the rows x cols entries
    #[inline(always)]
    pub fn at(&self, i: usize, j: usize) -> DD {
        assert!(
            i < self.rows && j < self.cols,
            "({i}, {j}) outside {} x {}",
            self.rows,
            self.cols
        );
        let k = j * self.ld + i;
        DD {
            hi: self.hi[k],
            lo: self.lo[k],
        }
    }

    /// entry (i, j) = v, its parts as they are; panics outside the rows x cols entries, so that the padding stays zero
    #[inline(always)]
    pub fn set(&mut self, i: usize, j: usize, v: DD) {
        assert!(
            i < self.rows && j < self.cols,
            "({i}, {j}) outside {} x {}",
            self.rows,
            self.cols
        );
        let k = j * self.ld + i;
        (self.hi[k], self.lo[k]) = (v.hi, v.lo);
    }

    /// whether every part of every entry is finite
    pub fn is_finite(&self) -> bool {
        self.hi.iter().chain(&self.lo).all(|v| v.is_finite())
    }

    /// the row-major hi and lo arrays (rows x cols)
    pub fn to_rows(&self) -> (Vec<f64>, Vec<f64>) {
        let (mut h, mut l) = (vec![0.0; self.rows * self.cols], vec![0.0; self.rows * self.cols]);
        if h.is_empty() {
            return (h, l);
        }
        for i in 0..self.rows {
            for j in 0..self.cols {
                let v = self.at(i, j);
                (h[i * self.cols + j], l[i * self.cols + j]) = (v.hi, v.lo);
            }
        }
        (h, l)
    }

    /// column j's hi and lo parts, ld entries each
    #[inline(always)]
    fn col(&self, j: usize) -> (&[f64], &[f64]) {
        let c = j * self.ld..(j + 1) * self.ld;
        (&self.hi[c.clone()], &self.lo[c])
    }

    /// column j's hi and lo parts, ld entries each, to change
    #[inline(always)]
    fn col_mut(&mut self, j: usize) -> (&mut [f64], &mut [f64]) {
        let c = j * self.ld..(j + 1) * self.ld;
        (&mut self.hi[c.clone()], &mut self.lo[c])
    }
}

/// the default limit on refinement steps of `inv`, `solve` and `lstsq`
pub const MAX_STEPS: usize = 10;

/// the default limit on sweeps of `eigh`
pub const MAX_SWEEPS: usize = 60;

/// the sum of the 8 lanes in lane order
#[inline(always)]
fn lane_sum<S: Simd>(v: DV<S>) -> DD {
    let mut s = DD::ZERO;
    for j in 0..8 {
        s = s + v.lane(j);
    }
    s
}

/// The sum of x_i y_i over two columns' 8-row blocks from the block of row `from` on, x and y each the same multiple of
/// 8 long. Rows the sum must leave out are zero in x or y. `DDotAcc` sums each lane, then the lanes are added in order.
#[inline(always)]
fn dot<S: Simd>(x: (&[f64], &[f64]), y: (&[f64], &[f64]), from: usize) -> DD {
    let mut acc = DDotAcc::<S>::zero();
    let mut i = 8 * (from / 8);
    while i < x.0.len() {
        let a = DV::load(&x.0[i..i + 8], &x.1[i..i + 8]);
        let b = DV::load(&y.0[i..i + 8], &y.1[i..i + 8]);
        acc = acc.add_prod(a, b);
        i += 8;
    }
    lane_sum(acc.finish())
}

/// 2^-e for the exponent e of x (finite, nonzero), so that |x| 2^-e < 2: a scale applied exactly
#[inline(always)]
fn inv_pow2(x: f64) -> f64 {
    let e = (((x.to_bits() >> 52) & 0x7ff) as i64).max(1) - 1023;
    f64::from_bits(((1023 - e).max(1) as u64) << 52)
}

/// max_i |x_i.hi|
#[inline(always)]
fn max_abs(x: impl Iterator<Item = f64>) -> f64 {
    x.fold(0.0f64, |m, v| m.max(v.abs()))
}

/// |d|_max / |x|_max, zero when both are zero
#[inline(always)]
fn rel(d: f64, x: f64) -> f64 {
    if d == 0.0 {
        0.0
    } else {
        d / x
    }
}

/// whether every part is finite
#[inline(always)]
fn finite(v: &[DD]) -> bool {
    v.iter().all(|d| d.hi.is_finite() && d.lo.is_finite())
}

/// m times the power of two s, exactly barring underflow (m itself for s = 1)
fn scaled(m: &DdMat, s: f64) -> DdMat {
    let mut out = m.clone();
    if s != 1.0 {
        out.hi.iter_mut().chain(out.lo.iter_mut()).for_each(|v| *v *= s);
    }
    out
}

/// the exponent k of a power of two s = 2^k
#[inline(always)]
fn exp2_of(s: f64) -> i32 {
    ((s.to_bits() >> 52) & 0x7ff) as i32 - 1023
}

/// x 2^k, in steps of at most 2^1000 one way, so that every intermediate value lies between x and the result and
/// underflows or overflows only where the result does
#[inline(always)]
fn ldexp(mut x: DD, mut k: i32) -> DD {
    while k != 0 {
        let step = k.clamp(-1000, 1000);
        x = x.mul_pwr2(f64::from_bits(((1023 + step) as u64) << 52));
        k -= step;
    }
    x
}

/// `f(1)`, the routine on A as it is, unless it fails or meets a value that is not finite (its flag): then `f(s)`, the
/// routine on s A with s the power of two that brings A's largest entry, amax, into [1, 2), whose result `f` maps
/// back to A's units. A's bits decide which runs, so the choice is the same on every machine. Near the ends of the f64
/// range one of the two can fit where the other overflows: a uniformly huge A needs s, and an A whose entries span
/// most of the range needs A as it is, which s would round to zero in places. Where both fail, the first's error.
#[inline(always)]
fn unscaled_first<T>(amax: f64, mut f: impl FnMut(f64) -> Result<(T, bool), String>) -> Result<T, String> {
    let s = if amax > 0.0 { inv_pow2(amax) } else { 1.0 };
    match f(1.0) {
        Ok((t, false)) => Ok(t),
        first if s == 1.0 => first.map(|r| r.0),
        first => match f(s) {
            Ok((t, _)) => Ok(t),
            Err(_) => first.map(|r| r.0),
        },
    }
}

/// 8 entries of a double-double vector from row i on, as lanes
#[inline(always)]
fn dv_at<S: Simd>(v: &[DD], i: usize) -> DV<S> {
    DV {
        hi: V8::from_array(std::array::from_fn(|t| v[i + t].hi)),
        lo: V8::from_array(std::array::from_fn(|t| v[i + t].lo)),
    }
}

/// 8 entries of a quad-double vector from row i on, as lanes
#[inline(always)]
fn qv_at<S: Simd>(v: &[QD], i: usize) -> QV<S> {
    QV::from_lanes(v[i..i + 8].try_into().unwrap())
}

/// out_i = b_i - r_i - sum_k a_ik x_k for every row i of A (ld rows, the padding included), in quad-double and
/// rounded to double-double. 8 rows at a time on `QDotAcc`: b first, then r (None for zero), then the columns in
/// order. b, r and out have ld entries.
#[inline(always)]
fn resid_qd<S: Simd>(a: &DdMat, b: &[DD], r: Option<&[QD]>, x: &[QD], out: &mut [DD]) {
    let nx: Vec<QV<S>> = x.iter().map(|&v| QV::splat(-v)).collect();
    for i in (0..a.ld).step_by(8) {
        let mut acc = QDotAcc::<S>::zero().add(QV::from_dv(dv_at(b, i)));
        if let Some(r) = r {
            acc = acc.add(-qv_at::<S>(r, i));
        }
        for (k, xk) in nx.iter().enumerate() {
            let (h, l) = a.col(k);
            acc.add_prod_mut(&QV::from_dv(DV::load(&h[i..i + 8], &l[i..i + 8])), xk);
        }
        let v = acc.finish().to_dv();
        for t in 0..8 {
            out[i + t] = v.lane(t);
        }
    }
}

/// `resid_qd` without r in double-double, x rounded to double-double: 8 rows at a time on `DDotAcc`, b first, then
/// the columns in order. The residual of `InvControl::ResidDd`.
#[inline(always)]
fn resid_dd<S: Simd>(a: &DdMat, b: &[DD], x: &[QD], out: &mut [DD]) {
    let nx: Vec<DV<S>> = x.iter().map(|&v| DV::splat(-v.to_dd())).collect();
    for i in (0..a.ld).step_by(8) {
        let mut acc = DDotAcc::<S>::zero().add(dv_at(b, i));
        for (k, xk) in nx.iter().enumerate() {
            let (h, l) = a.col(k);
            acc = acc.add_prod(DV::load(&h[i..i + 8], &l[i..i + 8]), *xk);
        }
        let v = acc.finish();
        for t in 0..8 {
            out[i + t] = v.lane(t);
        }
    }
}

/// out_j = c_j - sum_i a_ij r_i for every column j of A, in quad-double and rounded to double-double: each column's
/// sum 8 rows at a time on `QDotAcc`, its lane sums subtracted from c_j in lane order (`QdAcc`). r has ld entries.
#[inline(always)]
fn resid_t_qd<S: Simd>(a: &DdMat, c: &[DD], r: &[QD], out: &mut [DD]) {
    let rv: Vec<QV<S>> = (0..a.ld).step_by(8).map(|i| qv_at::<S>(r, i)).collect();
    for (j, o) in out.iter_mut().enumerate().take(a.cols) {
        let (h, l) = a.col(j);
        let mut acc = QDotAcc::<S>::zero();
        for (b, ri) in rv.iter().enumerate() {
            let i = 8 * b;
            acc.add_prod_mut(&QV::from_dv(DV::load(&h[i..i + 8], &l[i..i + 8])), ri);
        }
        let mut s = QdAcc::zero().add(QD::from_dd(c[j]));
        for v in acc.finish().lanes() {
            s = s.add(-v);
        }
        *o = s.finish().to_dd();
    }
}

/// the LU of `inv`, on the backend S: `DDLu`'s blocked or unblocked factorization as `DDLu::factor` chooses, serial
#[inline(always)]
fn lu_on<S: Simd>(a: &DdMat) -> Result<DDLu, String> {
    let (n, ld, h, l) = (a.rows, a.ld, a.hi.clone(), a.lo.clone());
    if n >= BLOCKED_MIN {
        DDLu::factor_blocked_on::<S>(n, ld, h, l, false, DdLuControl::None)
    } else {
        DDLu::factor_unblocked_on::<S>(n, ld, h, l, false, DdLuControl::None)
    }
}

/// Deliberate breakage of `inv_control`, for the controls of its tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvControl {
    None,
    /// each refinement step's residual I - A X formed in double-double (X rounded to it), not in quad-double
    ResidDd,
}

/// The inverse of `inv` and how its refinement went.
#[derive(Clone, Debug, PartialEq)]
pub struct Inverse {
    /// A^-1, n x n
    pub x: DdMat,
    /// the refinement steps taken
    pub steps: usize,
    /// whether the last step's correction was at most 2^-104 of X, so that X is A^-1 rounded to double-double
    pub converged: bool,
    /// the last step's correction: the largest over the columns of max_i |dx_ij| / max_i |x_ij|
    pub correction: f64,
}

/// A^-1 of a square matrix by `DDLu` (partial pivoting, serial) and iterative refinement in quad-double (C. B. Moler,
/// "Iterative refinement in floating point", J. ACM 14(2), 316–321, 1967, doi:10.1145/321386.321394). X starts as the
/// LU's solves of the columns of I. Each step forms R = I - A X in quad-double, solves A D = R with the LU and adds D to
/// X, which is kept in quad-double. A step multiplies X's error by about cond(A) 2^-104, so at cond(A) = 10^17 the
/// first step leaves about 10^-29 and the third reaches 2^-104. Refinement stops when a correction is at most 2^-104
/// of X (`converged`), when it is more than half the previous one or not a number, which is then left out (the
/// arithmetic's floor: cond(A) 2^-104 near one or above), or after `max_steps` steps; `max_steps` = 0 gives the LU's
/// inverse.
/// A is used as it is; where that meets a value that is not finite, the same steps run on A scaled by a power of two
/// (`unscaled_first`). Err if A is not square, the LU meets an exactly zero pivot, or A^-1 overflows.
pub fn inv(a: &DdMat, max_steps: usize) -> Result<Inverse, String> {
    inv_control(a, max_steps, InvControl::None)
}

/// `inv` with a control (`InvControl`; None is `inv`), on the same path
pub fn inv_control(a: &DdMat, max_steps: usize, ctl: InvControl) -> Result<Inverse, String> {
    simd::dispatch(InvK { a, max_steps, ctl })
}

/// `inv_control` on the backend S (`inv` takes the best one the CPU has; every backend gives the same bits)
pub fn inv_on<S: Simd>(a: &DdMat, max_steps: usize, ctl: InvControl) -> Result<Inverse, String> {
    S::vectorize(
        #[inline(always)]
        move || {
            if a.cols != a.rows {
                return Err(format!("inv: A must be square, not {} x {}", a.rows, a.cols));
            }
            unscaled_first(max_abs(a.hi.iter().copied()), |s| inv_at::<S>(a, s, max_steps, ctl))
        },
    )
}

/// `inv` of s A, a power of two, mapped back to A^-1 = s (s A)^-1, and whether a correction was not finite
#[inline(always)]
fn inv_at<S: Simd>(a: &DdMat, s: f64, max_steps: usize, ctl: InvControl) -> Result<(Inverse, bool), String> {
    let n = a.rows;
    let sa = scaled(a, s);
    let unit = |j: usize, e: &mut [DD]| {
        e.fill(DD::ZERO);
        e[j] = DD::ONE;
    };
    let r = refine_at::<S>(&sa, n, unit, max_steps, ctl, "inv: A^-1")?;
    let out = DdMat::from_fn(n, n, |i, j| r.x[j * n + i].to_dd().mul_pwr2(s));
    if !out.is_finite() {
        return Err("inv: A^-1 overflows double-double".into());
    }
    let inv = Inverse {
        x: out,
        steps: r.steps,
        converged: r.converged,
        correction: r.correction,
    };
    Ok((inv, r.overflowed))
}

/// X of `refine_at`, column j at j n, and how its refinement went
struct RefinedCols {
    x: Vec<QD>,
    steps: usize,
    converged: bool,
    correction: f64,
    /// whether a correction was not finite
    overflowed: bool,
}

/// X with A X = B for B's m columns, `col(j, e)` writing column j into e (ld entries, the padding zero): the LU's solves
/// refined in quad-double, all columns together (`inv`'s steps and stopping rule, the correction the largest over the
/// columns). Err, naming `what`, if the LU fails or a first solve overflows.
#[inline(always)]
fn refine_at<S: Simd>(
    a: &DdMat,
    m: usize,
    col: impl Fn(usize, &mut [DD]),
    max_steps: usize,
    ctl: InvControl,
    what: &str,
) -> Result<RefinedCols, String> {
    let (n, ld) = (a.rows, a.ld);
    let lu = lu_on::<S>(a)?;
    let mut x = vec![QD::ZERO; n * m];
    let mut d = vec![DD::ZERO; ld];
    for j in 0..m {
        col(j, &mut d);
        lu.solve_on::<S>(&mut d);
        if !finite(&d[..n]) {
            return Err(format!("{what}, column {j}, overflows double-double"));
        }
        for i in 0..n {
            x[j * n + i] = QD::from_dd(d[i]);
        }
    }
    let (mut steps, mut converged, mut correction) = (0, n == 0 || m == 0, 0.0);
    let (mut prev, mut overflowed) = (f64::INFINITY, false);
    let mut e = vec![DD::ZERO; ld];
    let mut dx = vec![DD::ZERO; n * m];
    while !converged && steps < max_steps {
        let mut c = 0.0f64;
        for j in 0..m {
            col(j, &mut e);
            let xj = &x[j * n..(j + 1) * n];
            match ctl {
                InvControl::None => resid_qd::<S>(a, &e, None, xj, &mut d),
                InvControl::ResidDd => resid_dd::<S>(a, &e, xj, &mut d),
            }
            lu.solve_on::<S>(&mut d);
            let dm = max_abs(d[..n].iter().map(|v| v.hi));
            // a correction that is not finite counts as one that does not contract
            let cj = if finite(&d[..n]) {
                rel(dm, max_abs(xj.iter().map(|v| v.x[0])))
            } else {
                f64::INFINITY
            };
            c = c.max(cj);
            dx[j * n..(j + 1) * n].copy_from_slice(&d[..n]);
        }
        overflowed = c == f64::INFINITY;
        if c > prev / 2.0 || overflowed {
            break;
        }
        for (xi, di) in x.iter_mut().zip(&dx) {
            *xi = *xi + QD::from_dd(*di);
        }
        steps += 1;
        (prev, correction) = (c, c);
        converged = c <= DD::EPS;
    }
    Ok(RefinedCols {
        x,
        steps,
        converged,
        correction,
        overflowed,
    })
}

struct InvK<'a> {
    a: &'a DdMat,
    max_steps: usize,
    ctl: InvControl,
}

impl Kernel for InvK<'_> {
    type Output = Result<Inverse, String>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        inv_on::<S>(self.a, self.max_steps, self.ctl)
    }
}

/// The solution of `solve` and how its refinement went.
#[derive(Clone, Debug, PartialEq)]
pub struct Solution {
    /// x, n entries
    pub x: Vec<DD>,
    /// the refinement steps taken
    pub steps: usize,
    /// whether the last step's correction was at most 2^-104 of x, so that x is A^-1 b rounded to double-double
    pub converged: bool,
    /// the last step's correction: max_i |dx_i| / max_i |x_i|
    pub correction: f64,
}

/// x with A x = b for a square A by `DDLu` (partial pivoting, serial) and iterative refinement in quad-double, `inv`'s
/// steps on the one column b: x starts as the LU's solve of b, and each step forms r = b - A x in quad-double, solves
/// A d = r with the LU and adds d to x, kept in quad-double. A step multiplies x's error by about cond(A) 2^-104, and
/// refinement stops as `inv`'s does; `max_steps` = 0 gives the LU's solution. A is used as it is unless that meets a
/// value that is not finite (`inv`). Err if A is not square, b's length is not A's order, the LU meets an exactly zero
/// pivot, or x overflows.
pub fn solve(a: &DdMat, b: &[DD], max_steps: usize) -> Result<Solution, String> {
    solve_control(a, b, max_steps, InvControl::None)
}

/// `solve` with a control (`InvControl`; None is `solve`), on the same path
pub fn solve_control(a: &DdMat, b: &[DD], max_steps: usize, ctl: InvControl) -> Result<Solution, String> {
    simd::dispatch(SolveK { a, b, max_steps, ctl })
}

/// `solve_control` on the backend S (`solve` takes the best one the CPU has; every backend gives the same bits)
pub fn solve_on<S: Simd>(a: &DdMat, b: &[DD], max_steps: usize, ctl: InvControl) -> Result<Solution, String> {
    S::vectorize(
        #[inline(always)]
        move || {
            if a.cols != a.rows {
                return Err(format!("solve: A must be square, not {} x {}", a.rows, a.cols));
            }
            if b.len() != a.rows {
                return Err(format!("solve: b has {} entries, A {} rows", b.len(), a.rows));
            }
            unscaled_first(max_abs(a.hi.iter().copied()), |s| {
                solve_at::<S>(a, b, s, max_steps, ctl)
            })
        },
    )
}

/// `solve` on s A, a power of two, mapped back to x = s (s A)^-1 b, and whether a correction was not finite
#[inline(always)]
fn solve_at<S: Simd>(
    a: &DdMat,
    b: &[DD],
    s: f64,
    max_steps: usize,
    ctl: InvControl,
) -> Result<(Solution, bool), String> {
    let n = a.rows;
    let sa = scaled(a, s);
    let rhs = |_: usize, e: &mut [DD]| {
        e[..n].copy_from_slice(b);
        e[n..].fill(DD::ZERO);
    };
    let r = refine_at::<S>(&sa, 1, rhs, max_steps, ctl, "solve: x")?;
    let x: Vec<DD> = r.x.iter().map(|v| v.to_dd().mul_pwr2(s)).collect();
    if !finite(&x) {
        return Err("solve: x overflows double-double".into());
    }
    let sol = Solution {
        x,
        steps: r.steps,
        converged: r.converged,
        correction: r.correction,
    };
    Ok((sol, r.overflowed))
}

struct SolveK<'a> {
    a: &'a DdMat,
    b: &'a [DD],
    max_steps: usize,
    ctl: InvControl,
}

impl Kernel for SolveK<'_> {
    type Output = Result<Solution, String>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        solve_on::<S>(self.a, self.b, self.max_steps, self.ctl)
    }
}

/// Deliberate breakage of `Qr` and `lstsq_control`, for the controls of their tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QrControl {
    None,
    /// every reflector applied as I + tau v v^T, the wrong sign, in the factorization and in the products by Q
    TauSign,
}

/// The Householder QR of an m x n matrix A, m >= n: A = Q [R; 0] with Q = H_0 H_1 ... H_(n-1), H_k = I - tau_k v_k
/// v_k^T. The reflectors are LAPACK's (dgeqrf, dlarfg): v_k is zero above row k and one at row k, and R's diagonal
/// entry beta_k = -sign(x_k) |x|, x the column below the diagonal, so that x_k - beta_k does not cancel. A column
/// already zero below the diagonal takes tau_k = 0, H_k = I. In double-double the factors are those of a matrix within
/// about m n 2^-104 |a_j| of each column a_j of A (the backward stability of Householder QR).
#[derive(Clone, Debug)]
pub struct Qr {
    /// the reflectors' vectors, m x n, column k v_k
    pub v: DdMat,
    /// the reflectors' factors
    pub tau: Vec<DD>,
    /// R, n x n upper triangular, its diagonal of either sign
    pub r: DdMat,
    ctl: QrControl,
}

impl Qr {
    /// the factorization of A (rows >= cols), of A as it is or, where that meets a value that is not finite, of A
    /// scaled by a power of two with R scaled back (`unscaled_first`); Err if A has more columns than rows, R has an
    /// exactly zero diagonal entry (A's columns are dependent) or the factors overflow
    pub fn factor(a: &DdMat) -> Result<Qr, String> {
        Self::factor_control(a, QrControl::None)
    }

    /// `factor` with a control (`QrControl`; None is `factor`), which the products by Q keep
    pub fn factor_control(a: &DdMat, ctl: QrControl) -> Result<Qr, String> {
        simd::dispatch(QrK { a, ctl })
    }

    /// `factor_control` on the backend S
    pub fn factor_on<S: Simd>(a: &DdMat, ctl: QrControl) -> Result<Qr, String> {
        S::vectorize(
            #[inline(always)]
            move || {
                if a.rows < a.cols {
                    return Err(format!(
                        "qr: A must have at least as many rows as columns, not {} x {}",
                        a.rows, a.cols
                    ));
                }
                // R of s A is s R, and the reflectors are the same
                unscaled_first(max_abs(a.hi.iter().copied()), |s| {
                    let mut qr = Self::factor_at::<S>(&scaled(a, s), ctl)?;
                    let k = -exp2_of(s);
                    qr.r = DdMat::from_fn(qr.r.rows, qr.r.cols, |i, j| ldexp(qr.r.at(i, j), k));
                    if !qr.r.is_finite() {
                        return Err("qr: R overflows double-double".into());
                    }
                    Ok((qr, false))
                })
            },
        )
    }

    /// `factor_on` of A as it is
    #[inline(always)]
    fn factor_at<S: Simd>(a: &DdMat, ctl: QrControl) -> Result<Qr, String> {
        let (m, n) = (a.rows, a.cols);
        let mut w = a.clone();
        let mut v = DdMat::zeros(m, n);
        let mut tau = vec![DD::ZERO; n];
        for k in 0..n {
            let x0 = w.at(k, k);
            v.set(k, k, DD::ONE);
            let tail = max_abs((k + 1..m).map(|i| w.hi[k * w.ld + i]));
            if tail == 0.0 {
                if x0.hi == 0.0 {
                    return Err(format!("qr: A's column {k} depends on the columns before it"));
                }
                continue;
            }
            // the reflector from the column scaled by a power of two s, its largest entry in [1, 2): |x| s and
            // x_k s - beta s neither overflow nor lose bits to underflow, tau and v do not change with s, and
            // the bits are those of the unscaled formulas wherever these stay in range
            let s = inv_pow2(tail.max(x0.hi.abs()));
            let mut xs = (vec![0.0; w.ld], vec![0.0; w.ld]);
            for i in k..m {
                let y = w.at(i, k).mul_pwr2(s);
                (xs.0[i], xs.1[i]) = (y.hi, y.lo);
            }
            let norm = dot::<S>((&xs.0, &xs.1), (&xs.0, &xs.1), k).sqrt();
            let x0s = x0.mul_pwr2(s);
            let beta = if x0.hi >= 0.0 { -norm } else { norm };
            tau[k] = (beta - x0s) / beta;
            let inv = DD::ONE / (x0s - beta);
            for i in k + 1..m {
                v.set(
                    i,
                    k,
                    DD {
                        hi: xs.0[i],
                        lo: xs.1[i],
                    } * inv,
                );
                w.set(i, k, DD::ZERO);
            }
            w.set(k, k, beta.mul_pwr2(1.0 / s));
            let t = if ctl == QrControl::TauSign { -tau[k] } else { tau[k] };
            let (vh, vl) = v.col(k);
            for j in k + 1..n {
                let (ch, cl) = w.col_mut(j);
                let p = t * dot::<S>((vh, vl), (ch, cl), k);
                axpy_rows::<S>(ch, cl, vh, Some(vl), k, m, -p);
            }
        }
        let r = DdMat::from_fn(n, n, |i, j| if i <= j { w.at(i, j) } else { DD::ZERO });
        if !(r.is_finite() && v.is_finite() && finite(&tau)) {
            return Err("qr: the factors overflow double-double".into());
        }
        Ok(Qr { v, tau, r, ctl })
    }

    /// y = H_k y for the k given in order, y's parts with ld rows
    #[inline(always)]
    fn reflect<S: Simd>(&self, y: (&mut [f64], &mut [f64]), ks: impl Iterator<Item = usize>) {
        let m = self.v.rows;
        for k in ks {
            let t = if self.ctl == QrControl::TauSign {
                -self.tau[k]
            } else {
                self.tau[k]
            };
            if t.hi == 0.0 {
                continue;
            }
            let (vh, vl) = self.v.col(k);
            let p = t * dot::<S>((vh, vl), (&*y.0, &*y.1), k);
            axpy_rows::<S>(y.0, y.1, vh, Some(vl), k, m, -p);
        }
    }

    /// x with R x = d (d: n entries), by columns from the last: x_k = d_k / r_kk, then d_i -= r_ik x_k for i < k,
    /// 8 rows at a time
    #[inline(always)]
    fn solve_r<S: Simd>(&self, d: &[DD]) -> Vec<DD> {
        let (n, ldr) = (self.r.rows, self.r.ld);
        let (mut h, mut l) = (vec![0.0; ldr], vec![0.0; ldr]);
        for k in 0..n {
            (h[k], l[k]) = (d[k].hi, d[k].lo);
        }
        for k in (0..n).rev() {
            let q = DD { hi: h[k], lo: l[k] } / self.r.at(k, k);
            (h[k], l[k]) = (q.hi, q.lo);
            let (rh, rl) = self.r.col(k);
            axpy_rows::<S>(&mut h, &mut l, rh, Some(rl), 0, k, -q);
        }
        (0..n).map(|k| DD { hi: h[k], lo: l[k] }).collect()
    }

    /// h with R^T h = g, by rows from the first: h_k = (g_k - sum_(i<k) r_ik h_i) / r_kk, the sum in order
    #[inline(always)]
    fn solve_rt(&self, g: &[DD]) -> Vec<DD> {
        let n = self.r.rows;
        let mut h = g[..n].to_vec();
        for k in 0..n {
            let mut acc = h[k];
            for i in 0..k {
                acc = dd_axpy(acc, self.r.at(i, k), -h[i]);
            }
            h[k] = acc / self.r.at(k, k);
        }
        h
    }

    /// The solution (dr, dx) of the augmented system r + A x = f, A^T r = g with these factors (f: ld entries, g: n):
    /// h = R^-T g, y = Q^T f, dx = R^-1 (y_(0..n) - h), dr = Q [h; y_(n..m)].
    #[inline(always)]
    fn aug_solve<S: Simd>(&self, f: &[DD], g: &[DD]) -> (Vec<DD>, Vec<DD>) {
        let n = self.r.rows;
        let h = self.solve_rt(g);
        let (mut yh, mut yl): (Vec<f64>, Vec<f64>) =
            (f.iter().map(|v| v.hi).collect(), f.iter().map(|v| v.lo).collect());
        self.reflect::<S>((&mut yh, &mut yl), 0..n);
        let d: Vec<DD> = (0..n).map(|k| DD { hi: yh[k], lo: yl[k] } - h[k]).collect();
        let dx = self.solve_r::<S>(&d);
        for k in 0..n {
            (yh[k], yl[k]) = (h[k].hi, h[k].lo);
        }
        self.reflect::<S>((&mut yh, &mut yl), (0..n).rev());
        let dr = yh.iter().zip(&yl).map(|(&hi, &lo)| DD { hi, lo }).collect();
        (dr, dx)
    }

    /// x and r with r + A x = b, A^T r = c (b: ld entries, c: n), refined in quad-double (Björck): the augmented
    /// system solved with these factors, then up to `max_steps` steps that each form f = b - r - A x and g = c - A^T r
    /// in quad-double, solve for the corrections and add them to x and r, kept in quad-double. The stopping rules are
    /// `inv`'s, on x. Returns `Refined`; Err if the first solution overflows.
    #[inline(always)]
    fn refine<S: Simd>(&self, a: &DdMat, b: &[DD], c: &[DD], max_steps: usize) -> Result<Refined, String> {
        let (dr, dx) = self.aug_solve::<S>(b, c);
        if !(finite(&dr) && finite(&dx)) {
            return Err("lstsq: the solution overflows double-double".into());
        }
        let mut x: Vec<QD> = dx.iter().map(|&v| QD::from_dd(v)).collect();
        let mut r: Vec<QD> = dr.iter().map(|&v| QD::from_dd(v)).collect();
        let (mut f, mut g) = (vec![DD::ZERO; a.ld], vec![DD::ZERO; a.cols]);
        let (mut steps, mut converged, mut correction, mut prev) = (0, false, 0.0, f64::INFINITY);
        let mut overflowed = false;
        while !converged && steps < max_steps {
            resid_qd::<S>(a, b, Some(&r), &x, &mut f);
            resid_t_qd::<S>(a, c, &r, &mut g);
            let (dr, dx) = self.aug_solve::<S>(&f, &g);
            // a correction that is not finite counts as one that does not contract
            overflowed = !(finite(&f) && finite(&g) && finite(&dr) && finite(&dx));
            if overflowed {
                break;
            }
            let cx = rel(max_abs(dx.iter().map(|v| v.hi)), max_abs(x.iter().map(|v| v.x[0])));
            if cx > prev / 2.0 {
                break;
            }
            for (xi, di) in x.iter_mut().zip(&dx) {
                *xi = *xi + QD::from_dd(*di);
            }
            for (ri, di) in r.iter_mut().zip(&dr) {
                *ri = *ri + QD::from_dd(*di);
            }
            steps += 1;
            (prev, correction) = (cx, cx);
            converged = cx <= DD::EPS;
        }
        Ok((x, r, steps, converged, correction, overflowed))
    }
}

/// `Qr::refine`'s x, r, steps, converged, last correction, and whether a residual or a correction was not finite
type Refined = (Vec<QD>, Vec<QD>, usize, bool, f64, bool);

struct QrK<'a> {
    a: &'a DdMat,
    ctl: QrControl,
}

impl Kernel for QrK<'_> {
    type Output = Result<Qr, String>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        Qr::factor_on::<S>(self.a, self.ctl)
    }
}

/// The least-squares solution of `lstsq` and what its standard errors need.
#[derive(Clone, Debug, PartialEq)]
pub struct Lstsq {
    /// x minimizing |b - A x|_2, n entries
    pub x: Vec<DD>,
    /// the residual b - A x, m entries
    pub resid: Vec<DD>,
    /// R of A = Q [R; 0], n x n upper triangular, its diagonal of either sign (`Qr`), as factored (not refined)
    pub r: DdMat,
    /// (A^T A)^-1, n x n, when asked for
    pub cov: Option<DdMat>,
    /// the most refinement steps any of the solves took
    pub steps: usize,
    /// whether every solve converged (`inv`'s rule)
    pub converged: bool,
    /// the largest last correction over the solves
    pub correction: f64,
}

/// The x minimizing |b - A x|_2 for an m x n matrix A of rank n (m >= n), by Householder QR in double-double (`Qr`;
/// G. Golub, "Numerical methods for solving linear least squares problems", Numer. Math. 7, 206–216, 1965,
/// doi:10.1007/BF01436075) and Björck's refinement of the augmented system [I A; A^T 0] [r; x] = [b; 0] with residuals
/// in quad-double (Å. Björck, "Iterative refinement of linear least squares solutions I", BIT 7, 257–278, 1967,
/// doi:10.1007/BF01939321). The plain QR solution errs by about cond(A) 2^-104 + cond(A)^2 2^-104 |r| / (|A| |x|),
/// and each refinement step multiplies the error by about cond(A) 2^-104, whatever the residual. With `cov`, also
/// (A^T A)^-1: column j is the x of the augmented system with b = 0 and A^T r = -e_j, refined the same way. The
/// stopping rules and `max_steps` are `inv`'s. Err if A has more columns than rows, its columns are dependent (an
/// exactly zero diagonal entry of R), b has another length than A's rows, or the result overflows. A and b are used
/// as they are; where that meets a value that is not finite, the same steps run on A and b scaled by powers of two
/// (`unscaled_first`).
pub fn lstsq(a: &DdMat, b: &[DD], cov: bool, max_steps: usize) -> Result<Lstsq, String> {
    lstsq_control(a, b, cov, max_steps, QrControl::None)
}

/// `lstsq` with a control (`QrControl`; None is `lstsq`), on the same path
pub fn lstsq_control(a: &DdMat, b: &[DD], cov: bool, max_steps: usize, ctl: QrControl) -> Result<Lstsq, String> {
    simd::dispatch(LstsqK {
        a,
        b,
        cov,
        max_steps,
        ctl,
    })
}

/// `lstsq_control` on the backend S
pub fn lstsq_on<S: Simd>(a: &DdMat, b: &[DD], cov: bool, max_steps: usize, ctl: QrControl) -> Result<Lstsq, String> {
    S::vectorize(
        #[inline(always)]
        move || {
            let m = a.rows;
            if b.len() != m {
                return Err(format!("lstsq: b must have {m} entries, not {}", b.len()));
            }
            unscaled_first(max_abs(a.hi.iter().copied()), |s| {
                let t = if s == 1.0 {
                    1.0
                } else {
                    let bmax = max_abs(b.iter().map(|v| v.hi));
                    if bmax > 0.0 {
                        inv_pow2(bmax)
                    } else {
                        1.0
                    }
                };
                lstsq_at::<S>(a, b, s, t, cov, max_steps, ctl)
            })
        },
    )
}

/// `lstsq` of s A and t b, powers of two, mapped back: x = (s / t) x', r = r' / t, R = R' / s and (A^T A)^-1 = s^2
/// (A^T A)'^-1; with whether a residual or a correction was not finite
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn lstsq_at<S: Simd>(
    a: &DdMat,
    b: &[DD],
    s: f64,
    t: f64,
    cov: bool,
    max_steps: usize,
    ctl: QrControl,
) -> Result<(Lstsq, bool), String> {
    let (m, n) = (a.rows, a.cols);
    let (ks, kt) = (exp2_of(s), exp2_of(t));
    let sa = scaled(a, s);
    let a = &sa;
    let qr = Qr::factor_on::<S>(a, ctl)?;
    let mut bp: Vec<DD> = b.iter().map(|v| v.mul_pwr2(t)).collect();
    bp.resize(a.ld, DD::ZERO);
    let zc = vec![DD::ZERO; n];
    let (x, r, mut steps, mut converged, mut correction, mut overflowed) = qr.refine::<S>(a, &bp, &zc, max_steps)?;
    let cov = if cov {
        let zb = vec![DD::ZERO; a.ld];
        let mut c = DdMat::zeros(n, n);
        let mut e = vec![DD::ZERO; n];
        for j in 0..n {
            e.fill(DD::ZERO);
            e[j] = -DD::ONE;
            let (y, _, st, ok, corr, over) = qr.refine::<S>(a, &zb, &e, max_steps)?;
            for (i, yi) in y.iter().enumerate() {
                c.set(i, j, ldexp(yi.to_dd(), 2 * ks));
            }
            steps = steps.max(st);
            converged &= ok;
            correction = f64::max(correction, corr);
            overflowed |= over;
        }
        Some(c)
    } else {
        None
    };
    let out = Lstsq {
        x: x.iter().map(|v| ldexp(v.to_dd(), ks - kt)).collect(),
        resid: r[..m].iter().map(|v| ldexp(v.to_dd(), -kt)).collect(),
        r: DdMat::from_fn(n, n, |i, j| ldexp(qr.r.at(i, j), -ks)),
        cov,
        steps,
        converged,
        correction,
    };
    if !(finite(&out.x) && finite(&out.resid) && out.r.is_finite() && out.cov.as_ref().is_none_or(DdMat::is_finite)) {
        return Err("lstsq: the result overflows double-double".into());
    }
    Ok((out, overflowed))
}

struct LstsqK<'a> {
    a: &'a DdMat,
    b: &'a [DD],
    cov: bool,
    max_steps: usize,
    ctl: QrControl,
}

impl Kernel for LstsqK<'_> {
    type Output = Result<Lstsq, String>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        lstsq_on::<S>(self.a, self.b, self.cov, self.max_steps, self.ctl)
    }
}

/// Deliberate breakage of `eigh_control`, for the controls of its tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EighControl {
    None,
    /// the rotation of the last pair, (n - 2, n - 1), left out of every sweep
    SkipPair,
}

/// The eigensystem of `eigh`.
#[derive(Clone, Debug, PartialEq)]
pub struct Eigh {
    /// the eigenvalues, ascending
    pub w: Vec<DD>,
    /// the eigenvectors, column k for w_k, each with its largest entry positive
    pub v: DdMat,
    /// the sweeps taken, the last one without a rotation when converged
    pub sweeps: usize,
    /// whether a sweep found every off-diagonal entry below the threshold
    pub converged: bool,
}

/// one entry's magnitude against another's: hi parts, then lo parts with hi's sign
#[inline(always)]
fn cmp_abs(a: DD, b: DD) -> Ordering {
    let (a, b) = (a.abs(), b.abs());
    a.hi.total_cmp(&b.hi).then(a.lo.total_cmp(&b.lo))
}

/// The eigenvalues and eigenvectors of the symmetric matrix whose lower triangle is A's (the upper one is not read),
/// by the cyclic Jacobi method in double-double (C. G. J. Jacobi, "Über ein leichtes Verfahren die in der Theorie der
/// Säcularstörungen vorkommenden Gleichungen numerisch aufzulösen", J. Reine Angew. Math. 30, 51–94, 1846,
/// doi:10.1515/crll.1846.30.51), with Rutishauser's rotation formulas (H. Rutishauser, "The Jacobi method for real
/// symmetric matrices", Numer. Math. 9, 1–10, 1966, doi:10.1007/BF02165223). Each sweep visits the pairs (p, q),
/// p < q, row by row, and rotates where |a_pq| > 2^-104 sqrt(|a_pp a_qq|), the threshold of J. Demmel and K. Veselić,
/// "Jacobi's method is more accurate than QR", SIAM J. Matrix Anal. Appl. 13(4), 1204–1245, 1992,
/// doi:10.1137/0613074. The sweeps stop at the first one that rotates nothing, or after `max_sweeps`.
///
/// The eigenvectors carry the method's error, about n 2^-104 |A| / gap. Each eigenvalue is then the Rayleigh quotient
/// of its eigenvector, v^T A v / v^T v, in quad-double: its error is of the order of |A| (n 2^-104 |A| / gap)^2, so
/// that small eigenvalues of an ill-conditioned matrix keep their relative accuracy, where the diagonal of the rotated
/// matrix has only 2^-104 |A|. The eigenvalues are sorted ascending (a stable sort, so equal ones keep the order of
/// their diagonal entries), and each eigenvector is negated if its entry of largest magnitude (the first of equals) is
/// negative. A is used as it is; where that meets a value that is not finite, on A scaled by a power of two
/// (`unscaled_first`). Err if A is not square or the eigensystem overflows.
pub fn eigh(a: &DdMat, max_sweeps: usize) -> Result<Eigh, String> {
    eigh_control(a, max_sweeps, EighControl::None)
}

/// `eigh` with a control (`EighControl`; None is `eigh`), on the same path
pub fn eigh_control(a: &DdMat, max_sweeps: usize, ctl: EighControl) -> Result<Eigh, String> {
    simd::dispatch(EighK { a, max_sweeps, ctl })
}

/// `eigh_control` on the backend S
pub fn eigh_on<S: Simd>(a: &DdMat, max_sweeps: usize, ctl: EighControl) -> Result<Eigh, String> {
    S::vectorize(
        #[inline(always)]
        move || {
            if a.cols != a.rows {
                return Err(format!("eigh: A must be square, not {} x {}", a.rows, a.cols));
            }
            let n = a.rows;
            let lower = (0..n).flat_map(|j| (j..n).map(move |i| (i, j)));
            let amax = max_abs(lower.map(|(i, j)| a.at(i, j).hi));
            unscaled_first(amax, |s| eigh_at::<S>(a, s, max_sweeps, ctl))
        },
    )
}

/// `eigh` of s A, a power of two, mapped back: the eigenvalues over s, the same eigenvectors
#[inline(always)]
fn eigh_at<S: Simd>(a: &DdMat, s: f64, max_sweeps: usize, ctl: EighControl) -> Result<(Eigh, bool), String> {
    let n = a.rows;
    let sym = DdMat::from_fn(n, n, |i, j| {
        let e = if i >= j { a.at(i, j) } else { a.at(j, i) };
        e.mul_pwr2(s)
    });
    let mut w = sym.clone();
    let mut v = DdMat::eye(n);
    let ld = w.ld;
    let (mut sweeps, mut converged) = (0, n <= 1);
    while !converged && sweeps < max_sweeps {
        let mut rotated = false;
        for p in 0..n - 1 {
            for q in p + 1..n {
                if ctl == EighControl::SkipPair && q + 1 == n && p + 2 == n {
                    continue;
                }
                let (apq, app, aqq) = (w.at(p, q), w.at(p, p), w.at(q, q));
                if apq.hi.abs() <= DD::EPS * app.hi.abs().sqrt() * aqq.hi.abs().sqrt() {
                    continue;
                }
                rotated = true;
                // theta = (a_qq - a_pp) / (2 a_pq) from the three entries scaled by the power of two that brings the
                // largest into [1, 2) (or 2^1022 times a subnormal one), which theta does not change: the difference
                // and 2 a_pq neither overflow nor round to zero. Past |theta| = 2^500, t = 1 / (2 theta) = a_pq /
                // (a_qq - a_pp), without forming theta.
                let sc = inv_pow2(app.hi.abs().max(aqq.hi.abs()).max(apq.hi.abs()));
                let (dq, cq) = (aqq.mul_pwr2(sc) - app.mul_pwr2(sc), apq.mul_pwr2(sc));
                let t = if dq.hi.abs() > f64::from_bits((1023 + 501) << 52) * cq.hi.abs() {
                    cq / dq
                } else {
                    let theta = dq / cq.mul_pwr2(2.0);
                    let t = DD::ONE / (theta.abs() + (theta.sqr() + DD::ONE).sqrt());
                    if theta.hi < 0.0 {
                        -t
                    } else {
                        t
                    }
                };
                let c = DD::ONE / (t.sqr() + DD::ONE).sqrt();
                let sn = t * c;
                let tau = sn / (DD::ONE + c);
                rotate_cols::<S>(&mut w, p, q, sn, tau);
                rotate_cols::<S>(&mut v, p, q, sn, tau);
                let ta = t * apq;
                w.set(p, p, app - ta);
                w.set(q, q, aqq + ta);
                w.set(p, q, DD::ZERO);
                w.set(q, p, DD::ZERO);
                // rows p and q from columns p and q: the rotation keeps the matrix symmetric
                for r in 0..n {
                    if r != p && r != q {
                        (w.hi[r * ld + p], w.lo[r * ld + p]) = (w.hi[p * ld + r], w.lo[p * ld + r]);
                        (w.hi[r * ld + q], w.lo[r * ld + q]) = (w.hi[q * ld + r], w.lo[q * ld + r]);
                    }
                }
            }
        }
        sweeps += 1;
        converged = !rotated;
    }
    // the Rayleigh quotients of a matrix whose largest entry is below one scaled up by the power of two that brings it
    // into [1, 2), so that the products of subnormal entries do not round, and the eigenvalues scaled back once, by k
    // below. A larger matrix is left as it is: scaled down, the products of its small eigenvalues would underflow.
    let sr = max_abs(sym.hi.iter().copied());
    let sr = if sr > 0.0 && sr < 1.0 { inv_pow2(sr) } else { 1.0 };
    let symr = scaled(&sym, sr);
    let lam: Vec<DD> = (0..n).map(|k| rayleigh::<S>(&symr, &v, k)).collect();
    let mut idx: Vec<usize> = (0..n).collect();
    idx.sort_by(|&i, &j| lam[i].hi.total_cmp(&lam[j].hi).then(lam[i].lo.total_cmp(&lam[j].lo)));
    let mut out = DdMat::zeros(n, n);
    for (k, &j) in idx.iter().enumerate() {
        let big = (0..n).fold(0, |b, i| {
            if cmp_abs(v.at(i, j), v.at(b, j)) == Ordering::Greater {
                i
            } else {
                b
            }
        });
        let neg = v.at(big, j).hi < 0.0;
        for i in 0..n {
            let e = v.at(i, j);
            out.set(i, k, if neg { -e } else { e });
        }
    }
    let k = -exp2_of(s) - exp2_of(sr);
    let vals: Vec<DD> = idx.iter().map(|&j| ldexp(lam[j], k)).collect();
    if !(finite(&vals) && out.is_finite()) {
        return Err("eigh: the eigensystem overflows double-double".into());
    }
    let e = Eigh {
        w: vals,
        v: out,
        sweeps,
        converged,
    };
    Ok((e, false))
}

/// columns p and q of m (every row, 8 at a time) by the rotation: g = m_ip, h = m_iq become g - s (h + tau g) and
/// h + s (g - tau h) (Rutishauser's form of c g - s h and s g + c h, tau = s / (1 + c))
#[inline(always)]
fn rotate_cols<S: Simd>(m: &mut DdMat, p: usize, q: usize, s: DD, tau: DD) {
    let (sv, tv) = (DV::<S>::splat(s), DV::<S>::splat(tau));
    let ld = m.ld;
    for i in (0..ld).step_by(8) {
        let (a, b) = (p * ld + i, q * ld + i);
        let g = DV::<S>::load(&m.hi[a..a + 8], &m.lo[a..a + 8]);
        let h = DV::<S>::load(&m.hi[b..b + 8], &m.lo[b..b + 8]);
        let g2 = g - sv * (h + tv * g);
        let h2 = h + sv * (g - tv * h);
        g2.store(&mut m.hi[a..a + 8], &mut m.lo[a..a + 8]);
        h2.store(&mut m.hi[b..b + 8], &mut m.lo[b..b + 8]);
    }
}

/// v_k^T A v_k / v_k^T v_k for column k of v, in quad-double, rounded to double-double: A v_k 8 rows at a time on
/// `QDotAcc` (the columns in order), then both sums over the rows on `QDotAcc` and their lane sums in lane order
#[inline(always)]
fn rayleigh<S: Simd>(a: &DdMat, v: &DdMat, k: usize) -> DD {
    let n = a.cols;
    let (vh, vl) = v.col(k);
    let vk: Vec<QV<S>> = (0..n).map(|j| QV::splat_dd(DD { hi: vh[j], lo: vl[j] })).collect();
    let (mut num, mut den) = (QDotAcc::<S>::zero(), QDotAcc::<S>::zero());
    for i in (0..a.ld).step_by(8) {
        let mut y = QDotAcc::<S>::zero();
        for (j, vj) in vk.iter().enumerate() {
            let (h, l) = a.col(j);
            y.add_prod_mut(&QV::from_dv(DV::load(&h[i..i + 8], &l[i..i + 8])), vj);
        }
        let x = QV::from_dv(DV::<S>::load(&vh[i..i + 8], &vl[i..i + 8]));
        num.add_prod_mut(&x, &y.finish());
        den.add_prod_mut(&x, &x);
    }
    let sum = |acc: QDotAcc<S>| {
        acc.finish()
            .lanes()
            .iter()
            .fold(QdAcc::zero(), |s, &q| s.add(q))
            .finish()
    };
    (sum(num) / sum(den)).to_dd()
}

struct EighK<'a> {
    a: &'a DdMat,
    max_sweeps: usize,
    ctl: EighControl,
}

impl Kernel for EighK<'_> {
    type Output = Result<Eigh, String>;
    #[inline(always)]
    fn run<S: Simd>(self) -> Self::Output {
        eigh_on::<S>(self.a, self.max_sweeps, self.ctl)
    }
}
