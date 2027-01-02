//! The elementary functions of double-double arrays, elementwise, for `DDArray`
use crate::out::{empty, Out};
use crate::{slice, Pair};
use multidouble::dd::DD;
use multidouble::dv::DV;
use multidouble::simd::{self, Kernel, Simd};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;

#[derive(Clone, Copy)]
enum Function {
    Exp,
    Log,
    Sin,
    Cos,
    Sinh,
    Cosh,
}

/// f(x) for an `f: Function` and an x of `DD` or `DV`
macro_rules! apply {
    ($f:expr, $x:expr) => {
        match $f {
            Function::Exp => $x.exp(),
            Function::Log => $x.ln(),
            Function::Sin => $x.sin(),
            Function::Cos => $x.cos(),
            Function::Sinh => $x.sinh(),
            Function::Cosh => $x.cosh(),
        }
    };
}

/// out = f(a): 8 numbers at a time on the backend S and the remainder by `DD`'s functions, whose bits each lane has
struct Elementwise<'a> {
    f: Function,
    a: (&'a [f64], &'a [f64]),
    out: (Out, Out),
}

impl Kernel for Elementwise<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let (ah, al) = self.a;
        let (oh, ol) = self.out;
        let full = ah.len() / 8 * 8;
        for i in (0..full).step_by(8) {
            let y = apply!(self.f, DV::<S>::load(&ah[i..i + 8], &al[i..i + 8]));
            oh.put8(i, y.hi);
            ol.put8(i, y.lo);
        }
        for i in full..ah.len() {
            let x = DD { hi: ah[i], lo: al[i] };
            let y = apply!(self.f, x);
            oh.put(i, y.hi);
            ol.put(i, y.lo);
        }
    }
}

/// the function of that name ("exp", "log", "sin", "cos", "sinh" or "cosh") of normalized double-doubles: (hi, lo)
#[pyfunction]
fn dd_function<'py>(
    py: Python<'py>,
    name: &str,
    ah: &Bound<'py, PyAny>,
    al: &Bound<'py, PyAny>,
) -> PyResult<Pair<'py>> {
    let f = match name {
        "exp" => Function::Exp,
        "log" => Function::Log,
        "sin" => Function::Sin,
        "cos" => Function::Cos,
        "sinh" => Function::Sinh,
        "cosh" => Function::Cosh,
        _ => return Err(PyValueError::new_err(format!("no function {name}"))),
    };
    f64_args!(Ix1: ah, al);
    let a = (slice(&ah, "ah")?, slice(&al, "al")?);
    let n = a.0.len();
    if a.1.len() != n {
        return Err(PyValueError::new_err("ah and al must have the same length"));
    }
    // SAFETY: the kernel sets every element, through the `Out`s only
    let ((oh, ph), (ol, pl)) = unsafe { (empty(py, n), empty(py, n)) };
    // with the GIL held, as in `elementwise`
    simd::dispatch(Elementwise { f, a, out: (ph, pl) });
    Ok((oh, ol))
}

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(dd_function, m)?)
}
