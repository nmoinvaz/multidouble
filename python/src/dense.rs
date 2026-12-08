//! The solution of a square system, the inverse, least squares and symmetric eigensystem of the crate's `dense` module:
//! `dd_solve`, `dd_inv`, `dd_lstsq` and `dd_eigh`, with matrices and vectors as (hi, lo) pairs of float64 arrays, the
//! same bits on every machine.
use multidouble::dd::DD;
use multidouble::dense::{self, DdMat, EighControl, InvControl, QrControl};
use numpy::{IntoPyArray, PyArray1, PyArray2, PyReadonlyArray1, PyReadonlyArray2, PyUntypedArrayMethods};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;

type Pair<'py> = (Bound<'py, PyArray1<f64>>, Bound<'py, PyArray1<f64>>);
type Pair2<'py> = (Bound<'py, PyArray2<f64>>, Bound<'py, PyArray2<f64>>);

/// A from (rows, cols) row-major hi and lo arrays, each entry the exact sum of its two parts. Raises ValueError for
/// unequal shapes, an array that is not C-contiguous or an entry that is not finite.
fn mat(ah: &PyReadonlyArray2<'_, f64>, al: &PyReadonlyArray2<'_, f64>) -> PyResult<DdMat> {
    let [r, c] = ah.shape() else {
        return Err(PyValueError::new_err("A must be two-dimensional"));
    };
    if al.shape() != ah.shape() {
        return Err(PyValueError::new_err("ah and al must have the same shape"));
    }
    let (h, l) = (crate::rows(ah, "ah")?, crate::rows(al, "al")?);
    DdMat::from_rows(*r, *c, h, l).map_err(|e| PyValueError::new_err(format!("A: {e}")))
}

/// b from hi and lo arrays of one length, each entry the exact sum of its two parts
fn vector(bh: &PyReadonlyArray1<'_, f64>, bl: &PyReadonlyArray1<'_, f64>) -> PyResult<Vec<DD>> {
    let (h, l) = (crate::slice(bh, "bh")?, crate::slice(bl, "bl")?);
    if h.len() != l.len() {
        return Err(PyValueError::new_err("bh and bl must have the same length"));
    }
    h.iter()
        .zip(l)
        .enumerate()
        .map(|(i, (&h, &l))| {
            let v = DD::new(h, l);
            if v.hi.is_finite() && v.lo.is_finite() {
                Ok(v)
            } else {
                Err(PyValueError::new_err(format!("b has a non-finite entry at {i}")))
            }
        })
        .collect()
}

/// a matrix as its row-major (hi, lo) arrays
fn mat_parts<'py>(py: Python<'py>, m: &DdMat) -> PyResult<Pair2<'py>> {
    let (h, l) = m.to_rows();
    let shape = |v: Vec<f64>| {
        numpy::ndarray::Array2::from_shape_vec((m.rows, m.cols), v).map_err(|e| PyValueError::new_err(e.to_string()))
    };
    Ok((shape(h)?.into_pyarray(py), shape(l)?.into_pyarray(py)))
}

/// a vector as its (hi, lo) arrays
fn vec_parts<'py>(py: Python<'py>, v: &[DD]) -> Pair<'py> {
    (
        v.iter().map(|d| d.hi).collect::<Vec<_>>().into_pyarray(py),
        v.iter().map(|d| d.lo).collect::<Vec<_>>().into_pyarray(py),
    )
}

fn control_err(name: &str) -> PyErr {
    PyValueError::new_err(format!("unknown control {name:?}"))
}

/// the `InvControl` named by control
fn inv_control(control: &str) -> PyResult<InvControl> {
    match control {
        "none" => Ok(InvControl::None),
        "resid_dd" => Ok(InvControl::ResidDd),
        _ => Err(control_err(control)),
    }
}

/// x with A x = b by `dense::solve`: the double-double LU with partial pivoting, refined in quad-double. A as (n, n)
/// row-major hi and lo arrays, b as hi and lo arrays of length n, each entry the exact sum of its two parts.
/// max_steps: the most refinement steps (0 for the LU's solution alone, the bits of `DDLu.solve`). control: "none",
/// or "resid_dd" (each step's residual in double-double, a breakage for the tests' controls). Returns the (hi, lo)
/// arrays of x. Raises ValueError if A is not square, b's length is not n, A is singular (an exactly zero pivot), an
/// entry is not finite or x overflows.
#[pyfunction]
#[pyo3(signature = (ah, al, bh, bl, max_steps = dense::MAX_STEPS, control = "none"))]
fn dd_solve<'py>(
    py: Python<'py>,
    ah: PyReadonlyArray2<'py, f64>,
    al: PyReadonlyArray2<'py, f64>,
    bh: PyReadonlyArray1<'py, f64>,
    bl: PyReadonlyArray1<'py, f64>,
    max_steps: usize,
    control: &str,
) -> PyResult<Pair<'py>> {
    let ctl = inv_control(control)?;
    let a = mat(&ah, &al)?;
    let b = vector(&bh, &bl)?;
    let r = py
        .detach(|| dense::solve_control(&a, &b, max_steps, ctl))
        .map_err(PyValueError::new_err)?;
    Ok(vec_parts(py, &r.x))
}

/// A^-1 of a square matrix by `dense::inv`: the double-double LU with partial pivoting, refined in quad-double. A as
/// (n, n) row-major hi and lo arrays. max_steps: the most refinement steps (0 for the LU's inverse alone). control:
/// "none", or "resid_dd" (each step's residual in double-double, a breakage for the tests' controls). Returns ((hi,
/// lo) of A^-1, steps, converged, last correction). Raises ValueError if A is not square, is singular (an exactly
/// zero pivot) or has an entry that is not finite.
#[pyfunction]
#[pyo3(signature = (ah, al, max_steps = dense::MAX_STEPS, control = "none"))]
fn dd_inv<'py>(
    py: Python<'py>,
    ah: PyReadonlyArray2<'py, f64>,
    al: PyReadonlyArray2<'py, f64>,
    max_steps: usize,
    control: &str,
) -> PyResult<(Pair2<'py>, usize, bool, f64)> {
    let ctl = inv_control(control)?;
    let a = mat(&ah, &al)?;
    let r = py
        .detach(|| dense::inv_control(&a, max_steps, ctl))
        .map_err(PyValueError::new_err)?;
    Ok((mat_parts(py, &r.x)?, r.steps, r.converged, r.correction))
}

/// The least-squares solution of A x = b by `dense::lstsq`: Householder QR in double-double and Björck's refinement
/// of the augmented system in quad-double. A as (m, n) row-major hi and lo arrays (m >= n), b as hi and lo arrays of
/// length m. cov: also (A^T A)^-1, by column from the same refined solve. control: "none", or "tau_sign" (every
/// reflector with the wrong sign, a breakage for the tests' controls). Returns ((hi, lo) of x, of the residual b - A x,
/// of R, of (A^T A)^-1 or None, steps, converged, last correction). Raises ValueError if A has more columns than rows
/// or dependent columns (an exactly zero diagonal entry of R), for a b of another length and for entries that are not
/// finite.
#[pyfunction]
#[pyo3(signature = (ah, al, bh, bl, cov = true, max_steps = dense::MAX_STEPS, control = "none"))]
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn dd_lstsq<'py>(
    py: Python<'py>,
    ah: PyReadonlyArray2<'py, f64>,
    al: PyReadonlyArray2<'py, f64>,
    bh: PyReadonlyArray1<'py, f64>,
    bl: PyReadonlyArray1<'py, f64>,
    cov: bool,
    max_steps: usize,
    control: &str,
) -> PyResult<(Pair<'py>, Pair<'py>, Pair2<'py>, Option<Pair2<'py>>, usize, bool, f64)> {
    let ctl = match control {
        "none" => QrControl::None,
        "tau_sign" => QrControl::TauSign,
        _ => return Err(control_err(control)),
    };
    let a = mat(&ah, &al)?;
    let b = vector(&bh, &bl)?;
    let r = py
        .detach(|| dense::lstsq_control(&a, &b, cov, max_steps, ctl))
        .map_err(PyValueError::new_err)?;
    let c = match &r.cov {
        Some(c) => Some(mat_parts(py, c)?),
        None => None,
    };
    Ok((
        vec_parts(py, &r.x),
        vec_parts(py, &r.resid),
        mat_parts(py, &r.r)?,
        c,
        r.steps,
        r.converged,
        r.correction,
    ))
}

/// The eigenvalues and eigenvectors of a symmetric matrix by `dense::eigh`: cyclic Jacobi in double-double, each
/// eigenvalue the quad-double Rayleigh quotient of its eigenvector. A as (n, n) row-major hi and lo arrays, of which
/// the lower triangle is read. control: "none", or "skip_pair" (the rotation of the last pair left out of every
/// sweep, a breakage for the tests' controls). Returns ((hi, lo) of the eigenvalues, ascending, (hi, lo) of the
/// eigenvectors as columns, sweeps, converged). Raises ValueError if A is not square or has an entry that is not
/// finite.
#[pyfunction]
#[pyo3(signature = (ah, al, max_sweeps = dense::MAX_SWEEPS, control = "none"))]
fn dd_eigh<'py>(
    py: Python<'py>,
    ah: PyReadonlyArray2<'py, f64>,
    al: PyReadonlyArray2<'py, f64>,
    max_sweeps: usize,
    control: &str,
) -> PyResult<(Pair<'py>, Pair2<'py>, usize, bool)> {
    let ctl = match control {
        "none" => EighControl::None,
        "skip_pair" => EighControl::SkipPair,
        _ => return Err(control_err(control)),
    };
    let a = mat(&ah, &al)?;
    let r = py
        .detach(|| dense::eigh_control(&a, max_sweeps, ctl))
        .map_err(PyValueError::new_err)?;
    Ok((vec_parts(py, &r.w), mat_parts(py, &r.v)?, r.sweeps, r.converged))
}

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(dd_solve, m)?)?;
    m.add_function(wrap_pyfunction!(dd_inv, m)?)?;
    m.add_function(wrap_pyfunction!(dd_lstsq, m)?)?;
    m.add_function(wrap_pyfunction!(dd_eigh, m)?)?;
    Ok(())
}
