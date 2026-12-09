//! Python bindings of multidouble: double-double numbers as pairs of float64 numpy arrays (hi, lo), elementwise
//! arithmetic, dot products, matrix-vector products and the Horner sum of a power series on them on the best SIMD
//! backend the CPU has, quad-double arrays (four parts) plus a double-double one or plus a multiple of another, and
//! dense LU solves and the sign and log-determinant of a real matrix in double-double and in quad-double. The
//! octo-double solve and arrays are in `octo`.
use multidouble::dd::{self, DD};
use multidouble::dv::{self, DDotAcc, DV};
use multidouble::linalg::{ld_for, DDLu, DdLuControl, QDLu, QdLuControl, QdRefineControl, QD_REFINE_STEPS};
use multidouble::qd::QD;
use multidouble::qv::{axpy_parts, renorm4_any, QV};
use multidouble::simd::{self, Kernel, Simd};
use multidouble::v8::V8;
use numpy::ndarray::{ArrayD, Dimension};
use numpy::{
    IntoPyArray, IxDyn, PyArray, PyArray1, PyArray2, PyArrayDyn, PyArrayMethods, PyReadonlyArray, PyReadonlyArray1,
    PyReadonlyArray2, PyReadonlyArrayDyn, PyUntypedArrayMethods,
};

type Parts<'py> = (
    Bound<'py, PyArray1<f64>>,
    Bound<'py, PyArray1<f64>>,
    Bound<'py, PyArray1<f64>>,
    Bound<'py, PyArray1<f64>>,
);
use out::{empty, Out};
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::{intern, PyTypeInfo};

/// each named argument (a `&Bound<PyAny>`) as a float64 array of the dimensions d (`Ix1`, `Ix2`) under its own
/// name: all converted first (`f64_ready`), then borrowed (`f64_array`), and checked again where any conversion ran,
/// since a conversion runs Python code (an `__array__` method, say) that can reshape an argument already taken
macro_rules! f64_args {
    ($($d:ident: $($a:ident),+);+) => {
        $($(let $a = $crate::f64_ready::<numpy::$d>($a, stringify!($a))?;)+)+
        let recheck = false $($(|| matches!($a, $crate::Ready::Converted(_)))+)+;
        $($(let $a = $crate::f64_array::<numpy::$d>($a, stringify!($a), recheck)?;)+)+
    };
}

mod dense;
mod octo;

type Pair<'py> = (Bound<'py, PyArray1<f64>>, Bound<'py, PyArray1<f64>>);

const ADD: u8 = 0;
const MUL: u8 = 1;
const DIV: u8 = 2;
const SUB: u8 = 3;
/// `DD::fast_div`: an op of `fast_div` alone, not of `dd_op`
const FAST_DIV: u8 = 4;

/// The argument `name` ready for `f64_array`: `v` itself when it is an aligned C-contiguous float64 ndarray of D's
/// dimensions (not a subclass, such as a masked array), else the array the package's `_f64` makes of it, which
/// converts sequences and other dtypes and raises TypeError naming the argument for values it refuses. `_f64` is
/// looked up on each such call, so a test can replace it.
fn f64_ready<'py, D: Dimension>(v: &Bound<'py, PyAny>, name: &str) -> PyResult<Ready<'py, D>> {
    let py = v.py();
    // the cast checks the dimensions and the dtype; ndarray's type object is that of every PyArray
    if v.get_type().is(PyArray::<f64, D>::type_object(py)) {
        if let Ok(a) = v.cast::<PyArray<f64, D>>() {
            if a.ndim() > 0 && a.is_c_contiguous() && a.is_aligned() {
                return Ok(Ready::Array(a.clone()));
            }
        }
    }
    let f64_of = py.import(intern!(py, "multidouble"))?.getattr(intern!(py, "_f64"))?;
    Ok(Ready::Converted(f64_of.call1((v, name))?))
}

/// An argument after `f64_ready`: an array taken as it is, or what `_f64` returned for it.
enum Ready<'py, D> {
    Array(Bound<'py, PyArray<f64, D>>),
    Converted(Bound<'py, PyAny>),
}

/// An argument after `f64_ready` as a float64 array of D's dimensions, borrowed for reading. With recheck (when any
/// argument went to `_f64`, whose Python code can have changed the others), its dimensions and dtype are checked again
/// here; `slice` and `rows` check its layout where it is read.
fn f64_array<'py, D: Dimension>(a: Ready<'py, D>, name: &str, recheck: bool) -> PyResult<PyReadonlyArray<'py, f64, D>> {
    let a = match a {
        Ready::Array(a) if !recheck => return Ok(a.try_readonly()?),
        Ready::Array(a) => a.into_any(),
        Ready::Converted(a) => a,
    };
    let py = a.py();
    let a = a.cast_into::<PyArray<f64, D>>().map_err(|e| {
        let got = e
            .into_inner()
            .getattr(intern!(py, "ndim"))
            .and_then(|d| d.extract::<usize>());
        let want = D::NDIM.map_or("n".into(), |d| d.to_string());
        match got {
            Ok(got) => PyTypeError::new_err(format!("{name} must be {want}-D, not {got}-D")),
            Err(_) => PyTypeError::new_err(format!("{name} must be a float64 array")),
        }
    })?;
    Ok(a.try_readonly()?)
}

fn slice<'a>(a: &'a PyReadonlyArray1<f64>, name: &str) -> PyResult<&'a [f64]> {
    a.as_slice()
        .map_err(|_| PyValueError::new_err(format!("{name} must be a contiguous float64 array")))
}

/// an array's elements in row-major order. `as_slice` also takes a Fortran-ordered array, whose elements it gives in
/// column-major order, so that is refused here.
fn rows<'a, D: Dimension>(a: &'a PyReadonlyArray<'_, f64, D>, name: &str) -> PyResult<&'a [f64]> {
    let err = || PyValueError::new_err(format!("{name} must be C-contiguous"));
    if !a.is_c_contiguous() {
        return Err(err());
    }
    a.as_slice().map_err(|_| err())
}

/// out = a op b elementwise: 8 lanes at a time on the backend S, the remainder in scalar double-double (each lane is
/// bitwise the scalar result, so the split does not show in the output)
struct Elementwise<'a> {
    op: u8,
    a: (&'a [f64], &'a [f64]),
    b: (&'a [f64], &'a [f64]),
    out: (Out, Out),
}

impl Kernel for Elementwise<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let n = self.a.0.len();
        let full = n / 8 * 8;
        let (oh, ol) = self.out;
        for i in (0..full).step_by(8) {
            let x = DV::<S>::load(&self.a.0[i..i + 8], &self.a.1[i..i + 8]);
            let y = DV::<S>::load(&self.b.0[i..i + 8], &self.b.1[i..i + 8]);
            let r = match self.op {
                ADD => x + y,
                MUL => x * y,
                DIV => x / y,
                FAST_DIV => x.fast_div(y),
                _ => x - y,
            };
            oh.put8(i, r.hi);
            ol.put8(i, r.lo);
        }
        for i in full..n {
            let x = DD {
                hi: self.a.0[i],
                lo: self.a.1[i],
            };
            let y = DD {
                hi: self.b.0[i],
                lo: self.b.1[i],
            };
            let r = match self.op {
                ADD => x + y,
                MUL => x * y,
                DIV => x / y,
                FAST_DIV => x.fast_div(y),
                _ => x - y,
            };
            oh.put(i, r.hi);
            ol.put(i, r.lo);
        }
    }
}

fn elementwise<'py>(
    py: Python<'py>,
    op: u8,
    ah: &Bound<'py, PyAny>,
    al: &Bound<'py, PyAny>,
    bh: &Bound<'py, PyAny>,
    bl: &Bound<'py, PyAny>,
) -> PyResult<Pair<'py>> {
    f64_args!(Ix1: ah, al, bh, bl);
    let (a0, a1, b0, b1) = (
        slice(&ah, "ah")?,
        slice(&al, "al")?,
        slice(&bh, "bh")?,
        slice(&bl, "bl")?,
    );
    let n = a0.len();
    if a1.len() != n || b0.len() != n || b1.len() != n {
        return Err(PyValueError::new_err("ah, al, bh and bl must have the same length"));
    }
    // SAFETY: the kernel sets every element, through the `Out`s only
    let ((oh, ph), (ol, pl)) = unsafe { (empty(py, n), empty(py, n)) };
    // with the GIL held: the slices borrow the input arrays, which another thread could change or reallocate
    // (ndarray.resize with refcheck=False) while it is released; the operation is a single pass over memory
    simd::dispatch(Elementwise {
        op,
        a: (a0, a1),
        b: (b0, b1),
        out: (ph, pl),
    });
    Ok((oh, ol))
}

/// New arrays whose elements are set once each, by the kernels, without zeroing them first
mod out {
    use multidouble::simd::Simd;
    use multidouble::v8::V8;
    use numpy::{PyArray1, PyArrayMethods};
    use pyo3::prelude::*;

    /// a new float64 array of length n in numpy's own memory, its elements not set (zeroing them took 14% of the time
    /// of a double-double multiply), and the `Out` that sets them
    ///
    /// # Safety
    ///
    /// Every element must be set through the `Out` before the array is used or returned, no reference to the elements
    /// may exist before (as for rust-numpy's `PyArray::new`), and the `Out` must not be used once the array is.
    pub unsafe fn empty(py: Python<'_>, n: usize) -> (Bound<'_, PyArray1<f64>>, Out) {
        // SAFETY: passed on to the caller
        let a = unsafe { PyArray1::<f64>::new(py, n, false) };
        let p = a.data();
        (a, Out { p, n })
    }

    /// The elements of a new array from `empty`, each set once through a raw pointer: as they are not yet set, no
    /// reference to them may exist before. Only `empty` makes one.
    #[derive(Clone, Copy)]
    pub struct Out {
        p: *mut f64,
        n: usize,
    }

    impl Out {
        /// elements i..i + 8 set to v's lanes
        #[inline(always)]
        pub fn put8<S: Simd>(self, i: usize, v: V8<S>) {
            assert!(i + 8 <= self.n);
            let a = v.to_array();
            // SAFETY: in bounds of the array, which `empty`'s caller keeps to itself until every element is set
            unsafe { std::ptr::copy_nonoverlapping(a.as_ptr(), self.p.add(i), 8) }
        }
        /// element i set to x
        #[inline(always)]
        pub fn put(self, i: usize, x: f64) {
            assert!(i < self.n);
            // SAFETY: as in put8
            unsafe { self.p.add(i).write(x) }
        }
    }
}

/// (ah + al) op (bh + bl) elementwise in double-double, any length: op 0 add, 1 mul, 2 div, 3 sub.
/// Returns the (hi, lo) arrays of the result.
#[pyfunction]
fn dd_op<'py>(
    py: Python<'py>,
    op: u8,
    ah: &Bound<'py, PyAny>,
    al: &Bound<'py, PyAny>,
    bh: &Bound<'py, PyAny>,
    bl: &Bound<'py, PyAny>,
) -> PyResult<Pair<'py>> {
    if op > SUB {
        return Err(PyValueError::new_err(format!(
            "op must be 0 (add), 1 (mul), 2 (div) or 3 (sub), not {op}"
        )));
    }
    elementwise(py, op, ah, al, bh, bl)
}

/// a + b in double-double, elementwise: (hi, lo)
#[pyfunction]
fn add<'py>(
    py: Python<'py>,
    ah: &Bound<'py, PyAny>,
    al: &Bound<'py, PyAny>,
    bh: &Bound<'py, PyAny>,
    bl: &Bound<'py, PyAny>,
) -> PyResult<Pair<'py>> {
    elementwise(py, ADD, ah, al, bh, bl)
}

/// a - b in double-double, elementwise: (hi, lo)
#[pyfunction]
fn sub<'py>(
    py: Python<'py>,
    ah: &Bound<'py, PyAny>,
    al: &Bound<'py, PyAny>,
    bh: &Bound<'py, PyAny>,
    bl: &Bound<'py, PyAny>,
) -> PyResult<Pair<'py>> {
    elementwise(py, SUB, ah, al, bh, bl)
}

/// a b in double-double, elementwise: (hi, lo)
#[pyfunction]
fn mul<'py>(
    py: Python<'py>,
    ah: &Bound<'py, PyAny>,
    al: &Bound<'py, PyAny>,
    bh: &Bound<'py, PyAny>,
    bl: &Bound<'py, PyAny>,
) -> PyResult<Pair<'py>> {
    elementwise(py, MUL, ah, al, bh, bl)
}

/// a / b in double-double, elementwise: (hi, lo)
#[pyfunction]
fn div<'py>(
    py: Python<'py>,
    ah: &Bound<'py, PyAny>,
    al: &Bound<'py, PyAny>,
    bh: &Bound<'py, PyAny>,
    bl: &Bound<'py, PyAny>,
) -> PyResult<Pair<'py>> {
    elementwise(py, DIV, ah, al, bh, bl)
}

/// a / b in double-double by two quotients (`DD::fast_div`), elementwise: (hi, lo), where `div`
/// takes three. Within 15 u^2 + 56 u^3 relative, u = 2^-53, for normalized pairs (|lo| at most half
/// an ulp of hi), a finite nonzero divisor and no underflow or overflow
#[pyfunction]
fn fast_div<'py>(
    py: Python<'py>,
    ah: &Bound<'py, PyAny>,
    al: &Bound<'py, PyAny>,
    bh: &Bound<'py, PyAny>,
    bl: &Bound<'py, PyAny>,
) -> PyResult<Pair<'py>> {
    elementwise(py, FAST_DIV, ah, al, bh, bl)
}

/// z + d elementwise for a quad-double z (four parts in any order, summed exactly as `QD::from_sum` does) and a
/// double-double d (`QD::add_dd`): 8 lanes at a time on the backend S, the remainder in scalar quad-double (bitwise
/// the same per element)
struct QdAddDd<'a> {
    z: [&'a [f64]; 4],
    d: (&'a [f64], &'a [f64]),
    out: [Out; 4],
}

impl Kernel for QdAddDd<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let n = self.d.0.len();
        let full = n / 8 * 8;
        let (z, out) = (self.z, self.out);
        for i in (0..full).step_by(8) {
            let q = QV::<S>::load(&z[0][i..i + 8], &z[1][i..i + 8], &z[2][i..i + 8], &z[3][i..i + 8]);
            let q = QV {
                c: renorm4_any(q.c[0], q.c[1], q.c[2], q.c[3]),
            };
            let r = q.add_dv(DV::<S>::load(&self.d.0[i..i + 8], &self.d.1[i..i + 8]));
            for (o, c) in out.iter().zip(r.c) {
                o.put8(i, c);
            }
        }
        for i in full..n {
            let [z0, z1, z2, z3] = z.map(|p| p[i]);
            let r = QD::from_sum(z0, z1, z2, z3).add_dd(DD {
                hi: self.d.0[i],
                lo: self.d.1[i],
            });
            for (o, x) in out.iter().zip(r.x) {
                o.put(i, x);
            }
        }
    }
}

/// out = a op b elementwise for quad-double arrays a and b (four parts in any order each, summed exactly as
/// `QD::from_sum` does): 8 lanes at a time on the backend S, the remainder in scalar quad-double (bitwise the same per
/// element). Multiply and divide are the accurate forms (`accurate_mul`, `accurate_div`), not the default `*` and `/`.
struct QdElementwise<'a> {
    op: u8,
    a: [&'a [f64]; 4],
    b: [&'a [f64]; 4],
    out: [Out; 4],
}

impl Kernel for QdElementwise<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let n = self.a[0].len();
        let full = n / 8 * 8;
        let (a, b, out) = (self.a, self.b, self.out);
        let load = |z: [&[f64]; 4], i: usize| {
            let q = QV::<S>::load(&z[0][i..i + 8], &z[1][i..i + 8], &z[2][i..i + 8], &z[3][i..i + 8]);
            QV {
                c: renorm4_any(q.c[0], q.c[1], q.c[2], q.c[3]),
            }
        };
        for i in (0..full).step_by(8) {
            let (x, y) = (load(a, i), load(b, i));
            let r = match self.op {
                ADD => x + y,
                MUL => x.accurate_mul(y),
                DIV => x.accurate_div(y),
                _ => x - y,
            };
            for (o, c) in out.iter().zip(r.c) {
                o.put8(i, c);
            }
        }
        for i in full..n {
            let x = QD::from_sum(a[0][i], a[1][i], a[2][i], a[3][i]);
            let y = QD::from_sum(b[0][i], b[1][i], b[2][i], b[3][i]);
            let r = match self.op {
                ADD => x + y,
                MUL => x.accurate_mul(y),
                DIV => x.accurate_div(y),
                _ => x - y,
            };
            for (o, x) in out.iter().zip(r.x) {
                o.put(i, x);
            }
        }
    }
}

/// (a0 + a1 + a2 + a3) op (b0 + b1 + b2 + b3) elementwise in quad-double, any length: op 0 add, 1 mul, 2 div, 3 sub,
/// each element's parts in any order (renormalized first, as `qd_add_dd` takes them); mul and div are the crate's
/// `accurate_mul` and `accurate_div`. Returns the four parts of the result, normalized.
#[pyfunction]
#[allow(clippy::too_many_arguments)]
fn qd_op<'py>(
    py: Python<'py>,
    op: u8,
    a0: PyReadonlyArray1<'py, f64>,
    a1: PyReadonlyArray1<'py, f64>,
    a2: PyReadonlyArray1<'py, f64>,
    a3: PyReadonlyArray1<'py, f64>,
    b0: PyReadonlyArray1<'py, f64>,
    b1: PyReadonlyArray1<'py, f64>,
    b2: PyReadonlyArray1<'py, f64>,
    b3: PyReadonlyArray1<'py, f64>,
) -> PyResult<Parts<'py>> {
    if op > SUB {
        return Err(PyValueError::new_err(format!(
            "op must be 0 (add), 1 (mul), 2 (div) or 3 (sub), not {op}"
        )));
    }
    let a = [
        slice(&a0, "a0")?,
        slice(&a1, "a1")?,
        slice(&a2, "a2")?,
        slice(&a3, "a3")?,
    ];
    let b = [
        slice(&b0, "b0")?,
        slice(&b1, "b1")?,
        slice(&b2, "b2")?,
        slice(&b3, "b3")?,
    ];
    let n = a[0].len();
    if a.iter().chain(&b).any(|p| p.len() != n) {
        return Err(PyValueError::new_err(
            "a0, a1, a2, a3, b0, b1, b2 and b3 must have the same length",
        ));
    }
    // SAFETY: as in elementwise
    let [(o0, p0), (o1, p1), (o2, p2), (o3, p3)] = std::array::from_fn(|_| unsafe { empty(py, n) });
    // with the GIL held, as in elementwise
    simd::dispatch(QdElementwise {
        op,
        a,
        b,
        out: [p0, p1, p2, p3],
    });
    Ok((o0, o1, o2, o3))
}

/// (z0 + z1 + z2 + z3) + (dh + dl) elementwise in quad-double: a quad-double array (four float64 arrays, renormalized
/// first, so any four parts summing to the value will do) plus a double-double one, e.g. a Newton step applied to a
/// state kept in quad-double. Returns the four parts of the result, renormalized.
#[pyfunction]
fn qd_add_dd<'py>(
    py: Python<'py>,
    z0: &Bound<'py, PyAny>,
    z1: &Bound<'py, PyAny>,
    z2: &Bound<'py, PyAny>,
    z3: &Bound<'py, PyAny>,
    dh: &Bound<'py, PyAny>,
    dl: &Bound<'py, PyAny>,
) -> PyResult<Parts<'py>> {
    f64_args!(Ix1: z0, z1, z2, z3, dh, dl);
    let z = [
        slice(&z0, "z0")?,
        slice(&z1, "z1")?,
        slice(&z2, "z2")?,
        slice(&z3, "z3")?,
    ];
    let d = (slice(&dh, "dh")?, slice(&dl, "dl")?);
    let n = d.0.len();
    if d.1.len() != n || z.iter().any(|p| p.len() != n) {
        return Err(PyValueError::new_err(
            "z0, z1, z2, z3, dh and dl must have the same length",
        ));
    }
    // SAFETY: as in elementwise
    let [(o0, p0), (o1, p1), (o2, p2), (o3, p3)] = std::array::from_fn(|_| unsafe { empty(py, n) });
    // with the GIL held, as in elementwise
    simd::dispatch(QdAddDd {
        z,
        d,
        out: [p0, p1, p2, p3],
    });
    Ok((o0, o1, o2, o3))
}

/// sum_i x_i y_i in double-double: 8 lanes at a time with `DDotAcc` on the backend S (the last
/// block padded with zeros, whose products add nothing), each run of `DOT_RUN` lane steps folded
/// into a `DotTotal` per lane, then the 8 lane totals rounded to double-double and added in
/// double-double in lane order, so the result is bitwise the same on every backend
struct Dot<'a> {
    x: (&'a [f64], &'a [f64]),
    y: (&'a [f64], &'a [f64]),
}

/// Lane steps of `DDotAcc` per run of `dot_on`. Its float64 sum of error terms errs by about the
/// step count times u^2 times the lane's partial sum, so the runs are short and each run's sum
/// goes to the lane's `DotTotal`.
const DOT_RUN: usize = 8;

/// A lane total of `dot_on`, s + eh + el: each run's sum is added to s by an error-free sum whose
/// error goes to eh the same way, and eh's errors go to el in float64. A fold so loses about u^3 of
/// the total where a double-double add would lose u^2.
#[derive(Clone, Copy)]
struct DotTotal<S: Simd> {
    s: V8<S>,
    eh: V8<S>,
    el: V8<S>,
}

impl<S: Simd> DotTotal<S> {
    #[inline(always)]
    fn zero() -> Self {
        DotTotal {
            s: V8::zero(),
            eh: V8::zero(),
            el: V8::zero(),
        }
    }
    /// self + v
    #[inline(always)]
    fn add(&mut self, v: DV<S>) {
        let (s, t) = dv::two_sum(self.s, v.hi);
        let (eh, a) = dv::two_sum(self.eh, t);
        let (eh, b) = dv::two_sum(eh, v.lo);
        *self = DotTotal {
            s,
            eh,
            el: self.el.add(a.add(b)),
        };
    }
    /// s + eh + el rounded to double-double
    #[inline(always)]
    fn finish(self) -> DV<S> {
        let (h, l) = dv::two_sum(self.s, self.eh);
        let (hi, lo) = dv::two_sum(h, l.add(self.el));
        DV { hi, lo }
    }
}

/// elements i..i + 8 of a double-double array, padded with zeros past its end
#[inline(always)]
fn load_block<S: Simd>(x: (&[f64], &[f64]), i: usize) -> DV<S> {
    if i + 8 <= x.0.len() {
        DV::load(&x.0[i..i + 8], &x.1[i..i + 8])
    } else {
        let pad = |a: &[f64]| -> [f64; 8] { std::array::from_fn(|r| a.get(i + r).copied().unwrap_or(0.0)) };
        DV::load(&pad(x.0), &pad(x.1))
    }
}

/// the dot product of `Dot` on the backend S
#[inline(always)]
fn dot_on<S: Simd>(x: (&[f64], &[f64]), y: (&[f64], &[f64])) -> DD {
    let n = x.0.len();
    let mut tot = DotTotal::<S>::zero();
    let mut acc = DDotAcc::<S>::zero();
    for k in 0..n.div_ceil(8) {
        if k % DOT_RUN == 0 && k > 0 {
            tot.add(acc.finish());
            acc = DDotAcc::zero();
        }
        acc = acc.add_prod(load_block(x, 8 * k), load_block(y, 8 * k));
    }
    tot.add(acc.finish());
    let v = tot.finish();
    let mut sum = DD::ZERO;
    for j in 0..8 {
        sum = sum + v.lane(j);
    }
    sum
}

impl Kernel for Dot<'_> {
    type Output = DD;
    #[inline(always)]
    fn run<S: Simd>(self) -> DD {
        dot_on::<S>(self.x, self.y)
    }
}

/// Lane steps of `exact_step` per run, each run's sums then going to an `ExactTotal`. A run's float64 sum of error
/// terms errs by about (2 R^3 + 13 R^2) u^3 of the run's sum of |x_i y_i| for R steps, u = 2^-53: 2^-142.6 here.
const EXACT_RUN: usize = 32;

/// s + m + l + a b, a b's parts on three levels: its leading product to s by an error-free sum whose error goes to
/// m, that product's error and the high parts times the low ones to m the same way, the errors of those and the low
/// parts' product to l in float64. Only l's roundings lose anything.
#[inline(always)]
fn exact_step<S: Simd>(s: V8<S>, m: V8<S>, l: V8<S>, a: DV<S>, b: DV<S>) -> (V8<S>, V8<S>, V8<S>) {
    let (p, e1) = dv::two_prod(a.hi, b.hi);
    let (q2, e2) = dv::two_prod(a.hi, b.lo);
    let (q3, e3) = dv::two_prod(a.lo, b.hi);
    let r = a.lo.fma(b.lo, e2.add(e3));
    let (s, t) = dv::two_sum(s, p);
    let (m, u1) = dv::two_sum(m, t);
    let (m, u2) = dv::two_sum(m, e1);
    let (m, u3) = dv::two_sum(m, q2);
    let (m, u4) = dv::two_sum(m, q3);
    (s, m, l.add(u1.add(u2).add(u3.add(u4)).add(r)))
}

/// A lane total of the exact kernels, t0 + t1 + t2 + t3: a run's s, m and l go to t0, t1 and t2 by error-free sums
/// whose errors go one level down, and t2's to t3 in float64, which so loses about u^4 of the total.
#[derive(Clone, Copy)]
struct ExactTotal<S: Simd> {
    t0: V8<S>,
    t1: V8<S>,
    t2: V8<S>,
    t3: V8<S>,
}

impl<S: Simd> ExactTotal<S> {
    #[inline(always)]
    fn zero() -> Self {
        ExactTotal {
            t0: V8::zero(),
            t1: V8::zero(),
            t2: V8::zero(),
            t3: V8::zero(),
        }
    }
    /// self + s + m + l
    #[inline(always)]
    fn add(&mut self, s: V8<S>, m: V8<S>, l: V8<S>) {
        let (t0, a) = dv::two_sum(self.t0, s);
        let (t1, b) = dv::two_sum(self.t1, a);
        let (t1, c) = dv::two_sum(t1, m);
        let (t2, d) = dv::two_sum(self.t2, b);
        let (t2, e) = dv::two_sum(t2, c);
        let (t2, f) = dv::two_sum(t2, l);
        *self = ExactTotal {
            t0,
            t1,
            t2,
            t3: self.t3.add(d.add(e).add(f)),
        };
    }
    /// each lane's total rounded to double-double by `nearest_dd`
    #[inline(always)]
    fn finish(self) -> [DD; 8] {
        let (a0, a1, a2, a3) = (
            self.t0.to_array(),
            self.t1.to_array(),
            self.t2.to_array(),
            self.t3.to_array(),
        );
        std::array::from_fn(|j| nearest_dd([a0[j], a1[j], a2[j], a3[j]]))
    }
}

/// A sum of floats held exactly, as Shewchuk's expansions hold it (Adaptive precision floating-point arithmetic,
/// Discrete Comput. Geom. 18 (1997) 305): parts that do not overlap, in increasing magnitude, zeros dropped. Its sign
/// is its largest part's.
#[derive(Clone, Copy)]
struct Expansion {
    p: [f64; 8],
    n: usize,
}

impl Expansion {
    const ZERO: Expansion = Expansion { p: [0.0; 8], n: 0 };

    /// self + b, exactly (Shewchuk's GROW-EXPANSION with zero elimination; one part more at most)
    fn add(self, b: f64) -> Expansion {
        let mut out = Expansion::ZERO;
        let mut q = b;
        for &h in &self.p[..self.n] {
            let (s, e) = dd::two_sum(q, h);
            if e != 0.0 {
                out.p[out.n] = e;
                out.n += 1;
            }
            q = s;
        }
        if q != 0.0 {
            out.p[out.n] = q;
            out.n += 1;
        }
        out
    }

    /// -1, 0 or 1
    fn sign(self) -> f64 {
        if self.n == 0 {
            0.0
        } else {
            self.p[self.n - 1].signum()
        }
    }

    /// the float nearest the sum, ties to even: from an estimate refined once, each candidate c is kept when the
    /// sum lies within half the gap to c's neighbor on the sum's side, decided exactly by the sign of 2 (sum - c) -
    /// gap
    fn nearest(self) -> f64 {
        let approx = |e: Expansion| e.p[..e.n].iter().sum::<f64>();
        let c0 = approx(self);
        let mut c = c0 + approx(self.add(-c0));
        // the refined estimate is within one float of the sum, so that this ends in two rounds at most
        for _ in 0..4 {
            let r = self.add(-c);
            let s = r.sign();
            if s == 0.0 {
                break;
            }
            let next = if s > 0.0 { c.next_up() } else { c.next_down() };
            let mut twice = r;
            twice.p.iter_mut().for_each(|x| *x *= 2.0);
            let past = twice.add(c - next).sign() * s;
            if past < 0.0 {
                break;
            }
            if past == 0.0 {
                return if c.to_bits() & 1 == 0 { c } else { next };
            }
            c = next;
        }
        c
    }
}

/// the sum t0 + t1 + t2 + t3 rounded to double-double: hi the float nearest it and lo the float nearest the rest,
/// each with ties to even, from the sum held exactly (`Expansion`). A total that is not finite, or whose hi
/// overflows, gives the plain sum's error-free split.
fn nearest_dd(t: [f64; 4]) -> DD {
    // the usual case, the plain split hi + x with the rest y (and y's rounding, at most 2^-53 of it): kept where
    // |x| + |y| is below half the gap from hi to its nearer neighbor and |y| below half x's, so that hi and x are the
    // nearest
    let (hi, e) = dd::two_sum(t[0], t[1]);
    let (s, e2) = dd::two_sum(t[2], t[3]);
    let (x, e3) = dd::two_sum(e, s);
    let y = e3 + e2;
    // half that gap less 2^-50 of it, which covers the rounding of the tests (0 below the normal range, NaN for a
    // total that is not finite, both failing them)
    let room = |v: f64| (v.next_up() - v).min(v - v.next_down()) * (0.5 - 0.5 / (1u64 << 50) as f64);
    if x.abs() + y.abs() < room(hi) && y.abs() < room(x) {
        return DD { hi, lo: x };
    }
    let plain = || {
        let (h, e) = dd::two_sum(t[0], t[1]);
        let (hi, lo) = dd::two_sum(h, e + (t[2] + t[3]));
        DD { hi, lo }
    };
    if !t.iter().all(|x| x.is_finite()) {
        return plain();
    }
    let v = t.iter().fold(Expansion::ZERO, |v, &x| v.add(x));
    let hi = v.nearest();
    if !hi.is_finite() {
        return plain();
    }
    DD {
        hi,
        lo: v.add(-hi).nearest(),
    }
}

/// the 8 lanes of an `ExactTotal` added in lane order by the same error-free sums, then rounded to double-double by
/// `nearest_dd`
#[inline(always)]
fn exact_lanes<S: Simd>(t: ExactTotal<S>) -> DD {
    let (a0, a1, a2, a3) = (t.t0.to_array(), t.t1.to_array(), t.t2.to_array(), t.t3.to_array());
    let (mut t0, mut t1, mut t2, mut t3) = (0.0, 0.0, 0.0, 0.0);
    for j in 0..8 {
        let (x0, a) = dd::two_sum(t0, a0[j]);
        let (x1, b) = dd::two_sum(t1, a);
        let (x1, c) = dd::two_sum(x1, a1[j]);
        let (x2, d) = dd::two_sum(t2, b);
        let (x2, e) = dd::two_sum(x2, c);
        let (x2, f) = dd::two_sum(x2, a2[j]);
        (t0, t1, t2) = (x0, x1, x2);
        t3 += d + e + f + a3[j];
    }
    nearest_dd([t0, t1, t2, t3])
}

/// sum_i x_i y_i to within about 2^-142 sum |x_i y_i| for normalized pairs, then rounded to double-double: `exact_step`
/// 8 lanes at a time on the backend S (the last block padded with zeros), each run of `EXACT_RUN` lane steps to the
/// lane's `ExactTotal`, the lanes then added in lane order (`exact_lanes`), so bitwise the same on every backend
struct ExactDot<'a> {
    x: (&'a [f64], &'a [f64]),
    y: (&'a [f64], &'a [f64]),
}

impl Kernel for ExactDot<'_> {
    type Output = DD;
    #[inline(always)]
    fn run<S: Simd>(self) -> DD {
        let n = self.x.0.len();
        let mut tot = ExactTotal::<S>::zero();
        let (mut s, mut m, mut l) = (V8::zero(), V8::zero(), V8::zero());
        for k in 0..n.div_ceil(8) {
            if k % EXACT_RUN == 0 && k > 0 {
                tot.add(s, m, l);
                (s, m, l) = (V8::zero(), V8::zero(), V8::zero());
            }
            (s, m, l) = exact_step(s, m, l, load_block(self.x, 8 * k), load_block(self.y, 8 * k));
        }
        tot.add(s, m, l);
        exact_lanes(tot)
    }
}

/// out_rc = sum_k x_rk y_kc for X (rows, m) and Y (m, cols), all row-major, each entry as `ExactDot` sums but in
/// its own lane: 8 columns at a time on the backend S (the last block padded with zeros), x_rk broadcast and row k
/// of Y loaded, each run of `EXACT_RUN` steps to the lanes' `ExactTotal`, each lane then rounded to double-double.
/// An entry so depends only on row r of X and column c of Y, bitwise the same on every backend.
struct ExactRows<'a> {
    m: usize,
    cols: usize,
    x: (&'a [f64], &'a [f64]),
    y: (&'a [f64], &'a [f64]),
    out: (&'a mut [f64], &'a mut [f64]),
}

impl Kernel for ExactRows<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let ExactRows { m, cols, x, y, out } = self;
        let rows = if cols == 0 { 0 } else { out.0.len() / cols };
        // a block of columns of Y stays in cache while the rows of X go by
        for c in (0..cols).step_by(8) {
            let w = (cols - c).min(8);
            for r in 0..rows {
                let mut tot = ExactTotal::<S>::zero();
                let (mut s, mut mm, mut l) = (V8::zero(), V8::zero(), V8::zero());
                for k in 0..m {
                    if k % EXACT_RUN == 0 && k > 0 {
                        tot.add(s, mm, l);
                        (s, mm, l) = (V8::zero(), V8::zero(), V8::zero());
                    }
                    let a = DV {
                        hi: V8::splat(x.0[r * m + k]),
                        lo: V8::splat(x.1[r * m + k]),
                    };
                    let row = k * cols + c;
                    let b = load_block((&y.0[row..row + w], &y.1[row..row + w]), 0);
                    (s, mm, l) = exact_step(s, mm, l, a, b);
                }
                tot.add(s, mm, l);
                for (j, d) in tot.finish()[..w].iter().enumerate() {
                    (out.0[r * cols + c + j], out.1[r * cols + c + j]) = (d.hi, d.lo);
                }
            }
        }
    }
}

/// a (rows, cols) row-major array transposed, (cols, rows)
fn transposed(a: &[f64], rows: usize, cols: usize) -> Vec<f64> {
    let mut t = vec![0.0; a.len()];
    for i in 0..rows {
        for j in 0..cols {
            t[j * rows + i] = a[i * cols + j];
        }
    }
    t
}

/// y_i = sum_j a_ij v_j, each row the dot product of `Dot` (A row-major, n rows of m)
struct MatVec<'a> {
    m: usize,
    a: (&'a [f64], &'a [f64]),
    v: (&'a [f64], &'a [f64]),
    out: (&'a mut [f64], &'a mut [f64]),
}

impl Kernel for MatVec<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let m = self.m;
        for i in 0..self.out.0.len() {
            let row = (&self.a.0[i * m..(i + 1) * m], &self.a.1[i * m..(i + 1) * m]);
            let d = dot_on::<S>(row, self.v);
            self.out.0[i] = d.hi;
            self.out.1[i] = d.lo;
        }
    }
}

/// sum_i (xh + xl)_i (yh + yl)_i in double-double, 8 lanes at a time on the best SIMD backend, bitwise the same on
/// every backend, barring underflow and overflow. By default (`ExactDot`) every product's parts are kept, the sum is
/// within about 2^-142 sum |x_i y_i| for normalized pairs before its one rounding to double-double, hi the float
/// nearest it and lo the float nearest the rest. With fast, in about 40% of the time (`Dot`): each lane sums its
/// products with an error-free sum of their leading parts and the rest in float64, in runs of 8 steps whose sums it
/// adds to a total of three floats by error-free sums but the last, then the 8 lane totals are added in double-double,
/// within about (min(n, 64) / 8 + 13 + n^3 2^-71 / 3) u^2 of sum |x_i y_i|, u^2 = 2^-106, the last term below 1 up to n
/// = 2^24. Returns (hi, lo) as floats.
#[pyfunction]
#[pyo3(signature = (xh, xl, yh, yl, fast = false))]
fn dd_dot(
    xh: &Bound<'_, PyAny>,
    xl: &Bound<'_, PyAny>,
    yh: &Bound<'_, PyAny>,
    yl: &Bound<'_, PyAny>,
    fast: bool,
) -> PyResult<(f64, f64)> {
    f64_args!(Ix1: xh, xl, yh, yl);
    let (x0, x1, y0, y1) = (
        slice(&xh, "xh")?,
        slice(&xl, "xl")?,
        slice(&yh, "yh")?,
        slice(&yl, "yl")?,
    );
    let n = x0.len();
    if x1.len() != n || y0.len() != n || y1.len() != n {
        return Err(PyValueError::new_err("xh, xl, yh and yl must have the same length"));
    }
    let (x, y) = ((x0, x1), (y0, y1));
    // with the GIL held, as the elementwise functions: the slices borrow the input arrays
    let d = if fast {
        simd::dispatch(Dot { x, y })
    } else {
        simd::dispatch(ExactDot { x, y })
    };
    Ok((d.hi, d.lo))
}

/// A v in double-double: A as (n, m) row-major hi and lo arrays, v as hi and lo arrays of length m, bitwise the
/// same on every backend, barring underflow and overflow. By default each row is `dd_dot`'s exact sum, rounded to
/// double-double, but summed in its own lane of `ExactRows` (on A^T, v the one row of X), so row i is
/// `dd_matmul(A, B)[i, j]` for B[:, j] = v. With fast, each row is the dot product of `dd_dot` with fast (8 lanes
/// at a time, then the lane sums), within about (min(m, 64) / 8 + 13 + m^3 2^-71 / 3) u^2 of sum_j |a_ij v_j|, u^2
/// = 2^-106. Returns the (hi, lo) arrays of A v.
#[pyfunction]
#[pyo3(signature = (ah, al, vh, vl, fast = false))]
fn dd_matvec<'py>(
    py: Python<'py>,
    ah: &Bound<'py, PyAny>,
    al: &Bound<'py, PyAny>,
    vh: &Bound<'py, PyAny>,
    vl: &Bound<'py, PyAny>,
    fast: bool,
) -> PyResult<Pair<'py>> {
    f64_args!(Ix2: ah, al; Ix1: vh, vl);
    let [n, m] = ah.shape() else {
        return Err(PyValueError::new_err("A must be two-dimensional"));
    };
    let (n, m) = (*n, *m);
    if al.shape() != [n, m] || vh.len() != m || vl.len() != m {
        return Err(PyValueError::new_err(
            "A must be (n, m) in both parts and v of length m in both parts",
        ));
    }
    let (ahs, als) = (rows(&ah, "ah")?, rows(&al, "al")?);
    let (v0, v1) = (slice(&vh, "vh")?, slice(&vl, "vl")?);
    let mut oh = vec![0.0; n];
    let mut ol = vec![0.0; n];
    // with the GIL held, as the elementwise functions: the slices borrow the input arrays
    if fast {
        simd::dispatch(MatVec {
            m,
            a: (ahs, als),
            v: (v0, v1),
            out: (&mut oh, &mut ol),
        });
    } else {
        let (th, tl) = (transposed(ahs, n, m), transposed(als, n, m));
        simd::dispatch(ExactRows {
            m,
            cols: n,
            x: (v0, v1),
            y: (&th, &tl),
            out: (&mut oh, &mut ol),
        });
    }
    Ok((oh.into_pyarray(py), ol.into_pyarray(py)))
}

type Pair2<'py> = (Bound<'py, PyArray2<f64>>, Bound<'py, PyArray2<f64>>);

/// C = A B, each entry the dot product of `Dot` of a row of A (row-major, n rows of m) and a column of B (given as
/// the k columns of m, contiguous); C row-major (n, k)
struct MatMul<'a> {
    m: usize,
    k: usize,
    a: (&'a [f64], &'a [f64]),
    bt: (&'a [f64], &'a [f64]),
    out: (&'a mut [f64], &'a mut [f64]),
}

impl Kernel for MatMul<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let (m, k) = (self.m, self.k);
        let n = if k == 0 { 0 } else { self.out.0.len() / k };
        for i in 0..n {
            let row = (&self.a.0[i * m..(i + 1) * m], &self.a.1[i * m..(i + 1) * m]);
            for j in 0..k {
                let col = (&self.bt.0[j * m..(j + 1) * m], &self.bt.1[j * m..(j + 1) * m]);
                let d = dot_on::<S>(row, col);
                self.out.0[i * k + j] = d.hi;
                self.out.1[i * k + j] = d.lo;
            }
        }
    }
}

/// A B in double-double: A as (n, m) and B as (m, k) row-major hi and lo arrays, column j bitwise
/// `dd_matvec(A, B[:, j])` with the same fast, and bitwise the same on every backend, barring underflow and
/// overflow. By default each entry is `dd_dot`'s exact sum, rounded to double-double, by `ExactRows` on B^T and
/// A^T, which gives C^T. With fast, each entry is the dot product of `dd_dot` with fast of a row of A and a column
/// of B (8 lanes at a time, then the lane sums), within about (min(m, 64) / 8 + 13 + m^3 2^-71 / 3) u^2 of sum_l
/// |a_il b_lj|, u^2 = 2^-106. Returns the (hi, lo) arrays of A B, (n, k).
#[pyfunction]
#[pyo3(signature = (ah, al, bh, bl, fast = false))]
fn dd_matmul<'py>(
    py: Python<'py>,
    ah: &Bound<'py, PyAny>,
    al: &Bound<'py, PyAny>,
    bh: &Bound<'py, PyAny>,
    bl: &Bound<'py, PyAny>,
    fast: bool,
) -> PyResult<Pair2<'py>> {
    f64_args!(Ix2: ah, al, bh, bl);
    let (n, m, mb, k) = (ah.shape()[0], ah.shape()[1], bh.shape()[0], bh.shape()[1]);
    if mb != m || al.shape() != [n, m] || bl.shape() != [m, k] {
        return Err(PyValueError::new_err(
            "A must be (n, m) and B (m, k), each the same in both parts",
        ));
    }
    let (ahs, als) = (rows(&ah, "ah")?, rows(&al, "al")?);
    let (bhs, bls) = (rows(&bh, "bh")?, rows(&bl, "bl")?);
    let (mut oh, mut ol) = (vec![0.0; n * k], vec![0.0; n * k]);
    // with the GIL held, as the elementwise functions: the slices borrow the input arrays
    if fast {
        // B's columns, each contiguous, for the dot products
        let (th, tl) = (transposed(bhs, m, k), transposed(bls, m, k));
        simd::dispatch(MatMul {
            m,
            k,
            a: (ahs, als),
            bt: (&th, &tl),
            out: (&mut oh, &mut ol),
        });
    } else {
        // C^T = B^T A^T, row j of it column j of C
        let (bth, btl) = (transposed(bhs, m, k), transposed(bls, m, k));
        let (ath, atl) = (transposed(ahs, n, m), transposed(als, n, m));
        simd::dispatch(ExactRows {
            m,
            cols: n,
            x: (&bth, &btl),
            y: (&ath, &atl),
            out: (&mut oh, &mut ol),
        });
        (oh, ol) = (transposed(&oh, k, n), transposed(&ol, k, n));
    }
    let shape = |v: Vec<f64>| {
        numpy::ndarray::Array2::from_shape_vec((n, k), v).map_err(|e| PyValueError::new_err(e.to_string()))
    };
    Ok((shape(oh)?.into_pyarray(py), shape(ol)?.into_pyarray(py)))
}

/// y + a x elementwise in quad-double for quad-double arrays x and y (four float64 arrays each, the parts
/// normalized as a quad-double keeps them, e.g. the output of `qd_add_dd`) and a float a: each element times a and
/// the sum in quad-double, 8 at a time on the best SIMD backend, bitwise the same on every backend. Returns the four
/// parts of the result.
#[pyfunction]
#[allow(clippy::too_many_arguments)]
fn qd_axpy<'py>(
    py: Python<'py>,
    a: f64,
    x0: &Bound<'py, PyAny>,
    x1: &Bound<'py, PyAny>,
    x2: &Bound<'py, PyAny>,
    x3: &Bound<'py, PyAny>,
    y0: &Bound<'py, PyAny>,
    y1: &Bound<'py, PyAny>,
    y2: &Bound<'py, PyAny>,
    y3: &Bound<'py, PyAny>,
) -> PyResult<Parts<'py>> {
    f64_args!(Ix1: x0, x1, x2, x3, y0, y1, y2, y3);
    let x = [
        slice(&x0, "x0")?,
        slice(&x1, "x1")?,
        slice(&x2, "x2")?,
        slice(&x3, "x3")?,
    ];
    let y = [
        slice(&y0, "y0")?,
        slice(&y1, "y1")?,
        slice(&y2, "y2")?,
        slice(&y3, "y3")?,
    ];
    let n = y[0].len();
    if x.iter().chain(y.iter()).any(|p| p.len() != n) {
        return Err(PyValueError::new_err(
            "x0, x1, x2, x3, y0, y1, y2 and y3 must have the same length",
        ));
    }
    // with the GIL held, as in elementwise
    let [o0, o1, o2, o3] = axpy_parts(a, x, y);
    Ok((
        o0.into_pyarray(py),
        o1.into_pyarray(py),
        o2.into_pyarray(py),
        o3.into_pyarray(py),
    ))
}

type DynParts<'py> = (
    Bound<'py, PyArrayDyn<f64>>,
    Bound<'py, PyArrayDyn<f64>>,
    Bound<'py, PyArrayDyn<f64>>,
    Bound<'py, PyArrayDyn<f64>>,
);

/// A in the layout of `QDLu::factor`: four (n, n) row-major part arrays, each entry the exact sum of its parts in any
/// order (`QD::from_sum`), stored column-major with leading dimension `ld_for(n)`, the padding rows zero. Returns (n,
/// ld, parts). Raises ValueError for unequal or non-square shapes and for an entry that is not finite.
fn qd_matrix(a: [&PyReadonlyArray2<'_, f64>; 4]) -> PyResult<(usize, usize, [Vec<f64>; 4])> {
    let n = a[0].shape()[0];
    if a.iter().any(|p| p.shape() != [n, n]) {
        return Err(PyValueError::new_err("A must be (n, n), the same in all four parts"));
    }
    let s = [
        rows(a[0], "a0")?,
        rows(a[1], "a1")?,
        rows(a[2], "a2")?,
        rows(a[3], "a3")?,
    ];
    let ld = ld_for(n);
    let mut c: [Vec<f64>; 4] = std::array::from_fn(|_| vec![0.0; ld * n]);
    for i in 0..n {
        for j in 0..n {
            let k = i * n + j;
            let v = QD::from_sum(s[0][k], s[1][k], s[2][k], s[3][k]);
            if !v.x.iter().all(|x| x.is_finite()) {
                return Err(PyValueError::new_err(format!("A has a non-finite entry at ({i}, {j})")));
            }
            for (q, part) in c.iter_mut().enumerate() {
                part[j * ld + i] = v.x[q];
            }
        }
    }
    Ok((n, ld, c))
}

/// b as k columns of n quad-doubles, each entry the exact sum of its parts in any order (`QD::from_sum`): four part
/// arrays of shape (n,) (k = 1) or (n, k), row-major. Returns b's shape and the columns. Raises ValueError for another
/// shape, unequal shapes or an entry that is not finite.
fn qd_rhs(b: [&PyReadonlyArrayDyn<'_, f64>; 4], n: usize) -> PyResult<(Vec<usize>, Vec<Vec<QD>>)> {
    let shape = b[0].shape().to_vec();
    let k = match shape[..] {
        [r] if r == n => 1,
        [r, k] if r == n => k,
        _ => {
            return Err(PyValueError::new_err(format!(
                "b must be of shape (n,) or (n, k), n = {n} the order of A"
            )))
        }
    };
    if b.iter().any(|p| p.shape() != shape) {
        return Err(PyValueError::new_err("b0, b1, b2 and b3 must have the same shape"));
    }
    let s = [
        rows(b[0], "b0")?,
        rows(b[1], "b1")?,
        rows(b[2], "b2")?,
        rows(b[3], "b3")?,
    ];
    let mut cols = vec![vec![QD::ZERO; n]; k];
    for i in 0..n {
        for (j, col) in cols.iter_mut().enumerate() {
            let o = i * k + j;
            let v = QD::from_sum(s[0][o], s[1][o], s[2][o], s[3][o]);
            if !v.x.iter().all(|x| x.is_finite()) {
                return Err(PyValueError::new_err(if shape.len() == 1 {
                    format!("b has a non-finite entry at {i}")
                } else {
                    format!("b has a non-finite entry at ({i}, {j})")
                }));
            }
            col[i] = v;
        }
    }
    Ok((shape, cols))
}

/// the columns of a quad-double solution as four part arrays of b's shape
fn qd_parts<'py>(py: Python<'py>, shape: &[usize], cols: &[Vec<QD>]) -> PyResult<DynParts<'py>> {
    let (n, k) = (shape[0], cols.len());
    let part = |q: usize| -> PyResult<Bound<'py, PyArrayDyn<f64>>> {
        let mut v = vec![0.0; n * k];
        for (j, col) in cols.iter().enumerate() {
            for (i, x) in col.iter().enumerate() {
                v[i * k + j] = x.x[q];
            }
        }
        let a = ArrayD::from_shape_vec(IxDyn(shape), v).map_err(|e| PyValueError::new_err(e.to_string()))?;
        Ok(a.into_pyarray(py))
    };
    Ok((part(0)?, part(1)?, part(2)?, part(3)?))
}

/// each column solved in place with the factors (A x = b, or A^T x = b when transpose), with the GIL released
fn solve_cols(py: Python<'_>, lu: &QDLu, cols: &mut [Vec<QD>], transpose: bool) {
    py.detach(|| {
        for x in cols.iter_mut() {
            if transpose {
                lu.solve_t(x);
            } else {
                lu.solve(x);
            }
        }
    });
}

/// x with A x = b in quad-double, by LU with partial pivoting (the crate's `QDLu`) refined in octo-double
/// (`QDLu::solve_refined`, each column on its own): A as four (n, n) row-major part arrays, b as four part arrays of
/// shape (n,) or (n, k) (k right-hand sides, the columns of b), each entry the exact sum of its parts in any order.
/// max_steps: the most refinement steps (0 for the LU's solution alone, the bits of `QDLu.solve`). control: "none", or
/// "resid_qd" (each step's residual in quad-double, a breakage for the tests' controls). Returns the four parts of x,
/// of b's shape. Raises ValueError if A is singular, if A or b has a non-finite entry, or for mismatched shapes.
#[pyfunction]
#[allow(clippy::too_many_arguments)]
#[pyo3(signature = (a0, a1, a2, a3, b0, b1, b2, b3, max_steps = QD_REFINE_STEPS, control = "none"))]
fn qd_solve<'py>(
    py: Python<'py>,
    a0: PyReadonlyArray2<'py, f64>,
    a1: PyReadonlyArray2<'py, f64>,
    a2: PyReadonlyArray2<'py, f64>,
    a3: PyReadonlyArray2<'py, f64>,
    b0: PyReadonlyArrayDyn<'py, f64>,
    b1: PyReadonlyArrayDyn<'py, f64>,
    b2: PyReadonlyArrayDyn<'py, f64>,
    b3: PyReadonlyArrayDyn<'py, f64>,
    max_steps: usize,
    control: &str,
) -> PyResult<DynParts<'py>> {
    let ctl = match control {
        "none" => QdRefineControl::None,
        "resid_qd" => QdRefineControl::ResidQd,
        _ => return Err(PyValueError::new_err(format!("unknown control {control:?}"))),
    };
    let (n, ld, c) = qd_matrix([&a0, &a1, &a2, &a3])?;
    // b is read and checked before the factorization, which costs n^3 / 3 quad-double updates
    let (shape, mut cols) = qd_rhs([&b0, &b1, &b2, &b3], n)?;
    // the refinement's residuals read A, which the factorization takes
    let a = (max_steps > 0).then(|| c.clone());
    let lu = py
        .detach(|| QDLu::factor(n, ld, c, false))
        .map_err(PyValueError::new_err)?;
    match &a {
        Some(a) => py.detach(|| {
            for x in cols.iter_mut() {
                lu.solve_refined_control(a, x, max_steps, ctl);
            }
        }),
        None => solve_cols(py, &lu, &mut cols, false),
    }
    qd_parts(py, &shape, &cols)
}

/// The quad-double LU of A with partial pivoting (the crate's `QDLu`), factored once for several solves: QDLu(a0, a1,
/// a2, a3) with A as four (n, n) row-major part arrays, each entry the exact sum of its parts in any order. Raises
/// ValueError if A is singular or has a non-finite entry.
#[pyclass(name = "QDLu", module = "multidouble._multidouble", frozen)]
struct PyQdLu {
    lu: QDLu,
}

#[pymethods]
impl PyQdLu {
    #[new]
    fn new(
        py: Python<'_>,
        a0: PyReadonlyArray2<'_, f64>,
        a1: PyReadonlyArray2<'_, f64>,
        a2: PyReadonlyArray2<'_, f64>,
        a3: PyReadonlyArray2<'_, f64>,
    ) -> PyResult<Self> {
        let (n, ld, c) = qd_matrix([&a0, &a1, &a2, &a3])?;
        let lu = py
            .detach(|| QDLu::factor(n, ld, c, false))
            .map_err(PyValueError::new_err)?;
        Ok(PyQdLu { lu })
    }

    /// the order n of A
    #[getter]
    fn n(&self) -> usize {
        self.lu.n
    }

    /// x with A x = b (A^T x = b when transpose) in quad-double: b as four part arrays of shape (n,) or (n, k), each
    /// entry the exact sum of its parts in any order. Returns the four parts of x, of b's shape; with transpose false,
    /// bitwise those of qd_solve. Raises ValueError if b has a non-finite entry or the wrong shape.
    #[pyo3(signature = (b0, b1, b2, b3, transpose = false))]
    fn solve<'py>(
        &self,
        py: Python<'py>,
        b0: PyReadonlyArrayDyn<'py, f64>,
        b1: PyReadonlyArrayDyn<'py, f64>,
        b2: PyReadonlyArrayDyn<'py, f64>,
        b3: PyReadonlyArrayDyn<'py, f64>,
        transpose: bool,
    ) -> PyResult<DynParts<'py>> {
        let (shape, mut cols) = qd_rhs([&b0, &b1, &b2, &b3], self.lu.n)?;
        solve_cols(py, &self.lu, &mut cols, transpose);
        qd_parts(py, &shape, &cols)
    }
}

/// A in the layout of `DDLu::factor`: (n, n) row-major hi and lo arrays, each entry the exact sum of its two parts
/// (`DD::new`), stored column-major with leading dimension `ld_for(n)`, the padding rows zero. Returns (n, ld, hi,
/// lo). Raises ValueError for unequal or non-square shapes and for an entry that is not finite.
fn dd_matrix(
    ah: &PyReadonlyArray2<'_, f64>,
    al: &PyReadonlyArray2<'_, f64>,
) -> PyResult<(usize, usize, Vec<f64>, Vec<f64>)> {
    let n = ah.shape()[0];
    if ah.shape() != [n, n] || al.shape() != [n, n] {
        return Err(PyValueError::new_err("A must be (n, n), the same in both parts"));
    }
    let (sh, sl) = (rows(ah, "ah")?, rows(al, "al")?);
    let ld = ld_for(n);
    let (mut h, mut l) = (vec![0.0; ld * n], vec![0.0; ld * n]);
    for i in 0..n {
        for j in 0..n {
            let v = DD::new(sh[i * n + j], sl[i * n + j]);
            if !(v.hi.is_finite() && v.lo.is_finite()) {
                return Err(PyValueError::new_err(format!("A has a non-finite entry at ({i}, {j})")));
            }
            h[j * ld + i] = v.hi;
            l[j * ld + i] = v.lo;
        }
    }
    Ok((n, ld, h, l))
}

/// b as nrhs rows of n double-doubles in the layout of `DDLu::solve_many` ((nrhs, n) row-major hi and lo), each entry
/// the exact sum of its two parts (`DD::new`): two part arrays of shape (n,) (nrhs = 1) or (n, k), row-major. Returns
/// b's shape and the rows. Raises ValueError for another shape, unequal shapes or an entry that is not finite.
fn dd_rhs(
    bh: &PyReadonlyArrayDyn<'_, f64>,
    bl: &PyReadonlyArrayDyn<'_, f64>,
    n: usize,
) -> PyResult<(Vec<usize>, Vec<f64>, Vec<f64>)> {
    let shape = bh.shape().to_vec();
    let k = match shape[..] {
        [r] if r == n => 1,
        [r, k] if r == n => k,
        _ => {
            return Err(PyValueError::new_err(format!(
                "b must be of shape (n,) or (n, k), n = {n} the order of A"
            )))
        }
    };
    if bl.shape() != shape {
        return Err(PyValueError::new_err("bh and bl must have the same shape"));
    }
    let (sh, sl) = (rows(bh, "bh")?, rows(bl, "bl")?);
    let (mut h, mut l) = (vec![0.0; n * k], vec![0.0; n * k]);
    for i in 0..n {
        for j in 0..k {
            let v = DD::new(sh[i * k + j], sl[i * k + j]);
            if !(v.hi.is_finite() && v.lo.is_finite()) {
                return Err(PyValueError::new_err(if shape.len() == 1 {
                    format!("b has a non-finite entry at {i}")
                } else {
                    format!("b has a non-finite entry at ({i}, {j})")
                }));
            }
            (h[j * n + i], l[j * n + i]) = (v.hi, v.lo);
        }
    }
    Ok((shape, h, l))
}

type DynPair<'py> = (Bound<'py, PyArrayDyn<f64>>, Bound<'py, PyArrayDyn<f64>>);

/// The double-double LU of A with partial pivoting (the crate's `DDLu`), factored once for several solves: DDLu(ah,
/// al) with A as (n, n) row-major hi and lo arrays, each entry the exact sum of its two parts, or `factor_f64(a)`, the
/// f64 LU of an f64 matrix (lo = 0), whose solves still run in double-double. Raises ValueError if A is singular or
/// has a non-finite entry.
#[pyclass(name = "DDLu", module = "multidouble._multidouble", frozen)]
struct PyDdLu {
    lu: DDLu,
}

#[pymethods]
impl PyDdLu {
    /// factor A in double-double (`DDLu::factor`); par: update the trailing columns on rayon's threads
    #[new]
    #[pyo3(signature = (ah, al, par = false))]
    fn new(py: Python<'_>, ah: PyReadonlyArray2<'_, f64>, al: PyReadonlyArray2<'_, f64>, par: bool) -> PyResult<Self> {
        let (n, ld, h, l) = dd_matrix(&ah, &al)?;
        let lu = py
            .detach(|| DDLu::factor(n, ld, h, l, par))
            .map_err(PyValueError::new_err)?;
        Ok(PyDdLu { lu })
    }

    /// factor an f64 matrix A ((n, n), row-major) in f64 (`DDLu::factor_f64`, the blocked LU in plain f64), stored
    /// with lo = 0 so that the double-double solves use these factors as they are
    #[staticmethod]
    #[pyo3(signature = (a, par = false))]
    fn factor_f64(py: Python<'_>, a: PyReadonlyArray2<'_, f64>, par: bool) -> PyResult<Self> {
        let n = a.shape()[0];
        if a.shape() != [n, n] {
            return Err(PyValueError::new_err("A must be (n, n)"));
        }
        let s = rows(&a, "a")?;
        let ld = ld_for(n);
        let mut c = vec![0.0; ld * n];
        for i in 0..n {
            for j in 0..n {
                let v = s[i * n + j];
                if !v.is_finite() {
                    return Err(PyValueError::new_err(format!("A has a non-finite entry at ({i}, {j})")));
                }
                c[j * ld + i] = v;
            }
        }
        let lu = py
            .detach(|| DDLu::factor_f64(n, ld, c, par))
            .map_err(PyValueError::new_err)?;
        Ok(PyDdLu { lu })
    }

    /// the order n of A
    #[getter]
    fn n(&self) -> usize {
        self.lu.n
    }

    /// x with A x = b (A^T x = b when transpose) in double-double: b as hi and lo arrays of shape (n,) or (n, k),
    /// each entry the exact sum of its two parts. One right-hand side of shape (n,) takes `DDLu::solve` (`solve_t`),
    /// k of them `DDLu::solve_many`, eight to a lane vector and the groups of eight on rayon's threads when par, each
    /// column bitwise its own solve. Returns the (hi, lo) arrays of x, of b's shape. Raises ValueError if b has a
    /// non-finite entry or the wrong shape.
    #[pyo3(signature = (bh, bl, transpose = false, par = false))]
    fn solve<'py>(
        &self,
        py: Python<'py>,
        bh: PyReadonlyArrayDyn<'py, f64>,
        bl: PyReadonlyArrayDyn<'py, f64>,
        transpose: bool,
        par: bool,
    ) -> PyResult<DynPair<'py>> {
        let n = self.lu.n;
        let (shape, mut h, mut l) = dd_rhs(&bh, &bl, n)?;
        let k = if shape.len() == 1 { 1 } else { shape[1] };
        let lu = &self.lu;
        py.detach(|| {
            if shape.len() == 1 {
                let mut b: Vec<DD> = h.iter().zip(&l).map(|(&hi, &lo)| DD { hi, lo }).collect();
                if transpose {
                    lu.solve_t(&mut b);
                } else {
                    lu.solve(&mut b);
                }
                for (i, v) in b.iter().enumerate() {
                    (h[i], l[i]) = (v.hi, v.lo);
                }
            } else {
                lu.solve_many(&mut h, &mut l, k, transpose, par);
            }
        });
        // the (k, n) rows back in b's (n, k) layout
        let part = |v: &[f64]| -> PyResult<Bound<'py, PyArrayDyn<f64>>> {
            let mut o = vec![0.0; n * k];
            for i in 0..n {
                for j in 0..k {
                    o[i * k + j] = v[j * n + i];
                }
            }
            let a = ArrayD::from_shape_vec(IxDyn(&shape), o).map_err(|e| PyValueError::new_err(e.to_string()))?;
            Ok(a.into_pyarray(py))
        };
        Ok((part(&h)?, part(&l)?))
    }
}

/// The breakage `dd_logdet` and `qd_logdet` apply for the tests' controls (their argument `control`): "none";
/// "no_pivot", the LU without row interchanges (`DdLuControl::NoPivot`, `QdLuControl::NoPivot`); "no_swap_sign", the
/// sign without its flip per row interchange; and, for `qd_logdet` only, "update_dd", every trailing update rounded to
/// double-double (`QdLuControl::UpdateDd`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum DetControl {
    None,
    NoPivot,
    NoSwapSign,
    UpdateDd,
}

fn det_control(name: &str, qd: bool) -> PyResult<DetControl> {
    match name {
        "none" => Ok(DetControl::None),
        "no_pivot" => Ok(DetControl::NoPivot),
        "no_swap_sign" => Ok(DetControl::NoSwapSign),
        "update_dd" if qd => Ok(DetControl::UpdateDd),
        _ => Err(PyValueError::new_err(format!("unknown control {name:?}"))),
    }
}

/// (sign, ln|det|, min |u_kk|, max |u_kk|) from an LU's `logdet`, `pivot_range` and row interchanges; under
/// `DetControl::NoSwapSign` the sign drops its flips for the interchanges
fn det_parts(sign_ln: (f64, f64), range: (f64, f64), perm: &[usize], ctl: DetControl) -> (f64, f64, f64, f64) {
    let swaps = perm.iter().enumerate().filter(|&(k, &p)| p != k).count();
    let sign = if ctl == DetControl::NoSwapSign && swaps % 2 == 1 {
        -sign_ln.0
    } else {
        sign_ln.0
    };
    (sign, sign_ln.1, range.0, range.1)
}

/// (sign, ln|det|, min |u_kk|, max |u_kk|) of a real n x n matrix A by the double-double LU with partial pivoting
/// (`DDLu::factor`, then `DDLu::logdet` and `DDLu::pivot_range`): A as (n, n) row-major hi and lo arrays, each entry
/// the exact sum of its two parts. par: update the trailing columns on rayon's threads. control: "none", or a
/// breakage for the tests' controls (`DetControl`). Raises ValueError if A is singular (an exactly zero pivot), has
/// an entry that is not finite or is not square.
#[pyfunction]
#[pyo3(signature = (ah, al, par = false, control = "none"))]
fn dd_logdet(
    py: Python<'_>,
    ah: PyReadonlyArray2<'_, f64>,
    al: PyReadonlyArray2<'_, f64>,
    par: bool,
    control: &str,
) -> PyResult<(f64, f64, f64, f64)> {
    let ctl = det_control(control, false)?;
    let (n, ld, h, l) = dd_matrix(&ah, &al)?;
    let lc = if ctl == DetControl::NoPivot {
        DdLuControl::NoPivot
    } else {
        DdLuControl::None
    };
    let lu = py
        .detach(|| DDLu::factor_control(n, ld, h, l, par, lc))
        .map_err(PyValueError::new_err)?;
    Ok(det_parts(lu.logdet(), lu.pivot_range(), &lu.perm, ctl))
}

/// (sign, ln|det|, min |u_kk|, max |u_kk|) of a real n x n matrix A by the quad-double LU with partial pivoting
/// (`QDLu::factor`, then `QDLu::logdet` and `QDLu::pivot_range`): A as four (n, n) row-major part arrays, each entry
/// the exact sum of its parts in any order. par: update the trailing columns on rayon's threads. control: "none", or a
/// breakage for the tests' controls (`DetControl`). Raises ValueError if A is singular (an exactly zero pivot), has
/// an entry that is not finite or is not square.
#[pyfunction]
#[pyo3(signature = (a0, a1, a2, a3, par = false, control = "none"))]
fn qd_logdet(
    py: Python<'_>,
    a0: PyReadonlyArray2<'_, f64>,
    a1: PyReadonlyArray2<'_, f64>,
    a2: PyReadonlyArray2<'_, f64>,
    a3: PyReadonlyArray2<'_, f64>,
    par: bool,
    control: &str,
) -> PyResult<(f64, f64, f64, f64)> {
    let ctl = det_control(control, true)?;
    let (n, ld, c) = qd_matrix([&a0, &a1, &a2, &a3])?;
    let lc = match ctl {
        DetControl::NoPivot => QdLuControl::NoPivot,
        DetControl::UpdateDd => QdLuControl::UpdateDd,
        _ => QdLuControl::None,
    };
    let lu = py
        .detach(|| QDLu::factor_control(n, ld, c, par, lc))
        .map_err(PyValueError::new_err)?;
    Ok(det_parts(lu.logdet(), lu.pivot_range(), &lu.perm, ctl))
}

/// a x in double-double for an f64 a, as the numpy `dd_scale` forms it: the two-product of a and x.hi (exact, so
/// bitwise Dekker's product there), then a x.lo added to its error unfused (`DD::mul_f` fuses it), then the quick
/// two-sum
#[inline(always)]
fn scale_dd(x: DD, a: f64) -> DD {
    let (p, e) = dd::two_prod(a, x.hi);
    let e = e + a * x.lo;
    let (h, l) = dd::quick_two_sum(p, e);
    DD { hi: h, lo: l }
}

/// `scale_dd` on 8 lanes
#[inline(always)]
fn scale_dv<S: Simd>(x: DV<S>, a: V8<S>) -> DV<S> {
    let (p, e) = dv::two_prod(a, x.hi);
    let e = e.add(a.mul(x.lo));
    let (h, l) = dv::quick_two_sum(p, e);
    DV { hi: h, lo: l }
}

/// sum_k c_k a^k by Horner's rule: p = c_N, then p = c_k + `scale_dd`(p, a) for k = N - 1, ..., 0, which is the
/// numpy `dd_add(c_k, dd_scale(p, a))` bit for bit. The coefficients are the rows of (N + 1) n row-major arrays. 8
/// values at a time on the backend S, two such blocks interleaved, the remainder in scalar double-double with the same
/// operations (bitwise the same per value).
struct Horner<'a> {
    n: usize,
    c: (&'a [f64], &'a [f64]),
    a: f64,
    out: (Out, Out),
}

/// coefficient k of values i..i + 8
#[inline(always)]
fn row_dv<S: Simd>(c: (&[f64], &[f64]), n: usize, k: usize, i: usize) -> DV<S> {
    let o = k * n + i;
    DV::<S>::load(&c.0[o..o + 8], &c.1[o..o + 8])
}

/// the Horner sums of the W blocks of 8 values from i, their chains interleaved step by step
#[inline(always)]
fn horner_blocks<S: Simd, const W: usize>(
    c: (&[f64], &[f64]),
    n: usize,
    nc: usize,
    i: usize,
    a: V8<S>,
    out: (Out, Out),
) {
    let mut p: [DV<S>; W] = std::array::from_fn(|w| row_dv::<S>(c, n, nc - 1, i + 8 * w));
    for k in (0..nc - 1).rev() {
        for (w, pw) in p.iter_mut().enumerate() {
            *pw = row_dv::<S>(c, n, k, i + 8 * w) + scale_dv(*pw, a);
        }
    }
    for (w, pw) in p.iter().enumerate() {
        let o = i + 8 * w;
        out.0.put8(o, pw.hi);
        out.1.put8(o, pw.lo);
    }
}

impl Kernel for Horner<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let (n, c) = (self.n, self.c);
        let nc = c.0.len() / n;
        let full = n / 8 * 8;
        let (oh, ol) = self.out;
        let a = V8::<S>::splat(self.a);
        // two blocks at a time, so that one block's chain of dependent steps runs while the other's waits
        let mut i = 0;
        while i + 16 <= full {
            horner_blocks::<S, 2>(c, n, nc, i, a, self.out);
            i += 16;
        }
        if i < full {
            horner_blocks::<S, 1>(c, n, nc, i, a, self.out);
        }
        for i in full..n {
            let mut p = DD {
                hi: c.0[(nc - 1) * n + i],
                lo: c.1[(nc - 1) * n + i],
            };
            for k in (0..nc - 1).rev() {
                let ck = DD {
                    hi: c.0[k * n + i],
                    lo: c.1[k * n + i],
                };
                p = ck + scale_dd(p, self.a);
            }
            oh.put(i, p.hi);
            ol.put(i, p.lo);
        }
    }
}

/// sum_k (ch + cl)_k a^k by Horner's rule in double-double at a float a: the coefficients c_0, ..., c_N as (N + 1, n)
/// row-major hi and lo arrays, coefficient k in row k. From p = c_N, each step p = c_k + a p is the numpy
/// `dd_add(c_k, dd_scale(p, a))` bit for bit, 8 values at a time on the best SIMD backend, bitwise the same on every
/// backend. Returns the (hi, lo) arrays of the n sums. Raises ValueError for no coefficients or unequal shapes.
#[pyfunction]
fn dd_horner<'py>(
    py: Python<'py>,
    ch: PyReadonlyArray2<'py, f64>,
    cl: PyReadonlyArray2<'py, f64>,
    a: f64,
) -> PyResult<Pair<'py>> {
    let [nc, n] = ch.shape() else {
        return Err(PyValueError::new_err("ch must be two-dimensional, (N + 1, n)"));
    };
    let (nc, n) = (*nc, *n);
    if cl.shape() != [nc, n] {
        return Err(PyValueError::new_err("ch and cl must have one shape, (N + 1, n)"));
    }
    if nc == 0 {
        return Err(PyValueError::new_err("a series needs at least one coefficient"));
    }
    let (chs, cls) = (rows(&ch, "ch")?, rows(&cl, "cl")?);
    // SAFETY: as in elementwise (there is no element when n is 0)
    let ((oh, ph), (ol, pl)) = unsafe { (empty(py, n), empty(py, n)) };
    if n > 0 {
        // with the GIL held, as the elementwise functions: the slices borrow the input arrays
        simd::dispatch(Horner {
            n,
            c: (chs, cls),
            a,
            out: (ph, pl),
        });
    }
    Ok((oh, ol))
}

/// the SIMD backend the elementwise functions run on (avx512, avx2, sse2, neon or portable), detected at run time
#[pyfunction]
fn isa() -> &'static str {
    simd::isa()
}

#[pymodule]
fn _multidouble(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(dd_op, m)?)?;
    m.add_function(wrap_pyfunction!(add, m)?)?;
    m.add_function(wrap_pyfunction!(sub, m)?)?;
    m.add_function(wrap_pyfunction!(mul, m)?)?;
    m.add_function(wrap_pyfunction!(div, m)?)?;
    m.add_function(wrap_pyfunction!(fast_div, m)?)?;
    m.add_function(wrap_pyfunction!(dd_dot, m)?)?;
    m.add_function(wrap_pyfunction!(dd_matvec, m)?)?;
    m.add_function(wrap_pyfunction!(dd_matmul, m)?)?;
    m.add_function(wrap_pyfunction!(dd_horner, m)?)?;
    m.add_class::<PyDdLu>()?;
    m.add_function(wrap_pyfunction!(qd_solve, m)?)?;
    m.add_class::<PyQdLu>()?;
    m.add_function(wrap_pyfunction!(dd_logdet, m)?)?;
    m.add_function(wrap_pyfunction!(qd_logdet, m)?)?;
    m.add_function(wrap_pyfunction!(qd_add_dd, m)?)?;
    m.add_function(wrap_pyfunction!(qd_axpy, m)?)?;
    m.add_function(wrap_pyfunction!(qd_op, m)?)?;
    m.add_function(wrap_pyfunction!(isa, m)?)?;
    octo::register(m)?;
    dense::register(m)?;
    Ok(())
}
