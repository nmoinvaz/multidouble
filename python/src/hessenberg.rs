//! `HessenbergCLu`, the LU of a complex double-double block upper Hessenberg matrix with dense borders.
use multidouble::linalg::{HessenbergCLu, HessenbergControl};
use numpy::{IntoPyArray, PyArray1, PyReadonlyArray1, PyReadonlyArray2, PyUntypedArrayMethods};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;

type Parts<'py> = (
    Bound<'py, PyArray1<f64>>,
    Bound<'py, PyArray1<f64>>,
    Bound<'py, PyArray1<f64>>,
    Bound<'py, PyArray1<f64>>,
);

/// The LU with partial pivoting of a complex double-double block upper Hessenberg matrix with dense borders (the
/// crate's `HessenbergCLu`). rows(g) returns block row g as four 2-D float64 arrays, Re hi, Re lo, Im hi, Im lo.
/// Raises ValueError for a block row of another shape, a control of another name, a singular or non-finite pivot and
/// whatever rows raises.
#[pyclass(name = "HessenbergCLu", module = "multidouble._multidouble", frozen)]
struct PyHessenbergCLu {
    lu: HessenbergCLu,
}

/// copy rows(g)'s four arrays into the block row's parts
fn block_row(rows: &Py<PyAny>, g: usize, width: usize, out: [&mut [f64]; 4]) -> PyResult<()> {
    Python::attach(|py| {
        let got = rows.call1(py, (g,))?;
        let parts: [PyReadonlyArray2<'_, f64>; 4] = got.extract(py)?;
        for (part, out) in parts.iter().zip(out) {
            let shape = [out.len() / width.max(1), width];
            if part.shape() != shape {
                return Err(PyValueError::new_err(format!(
                    "block row {g} must have shape {shape:?}, not {:?}",
                    part.shape()
                )));
            }
            out.copy_from_slice(crate::rows(part, "a block row")?);
        }
        Ok(())
    })
}

#[pymethods]
impl PyHessenbergCLu {
    #[new]
    #[pyo3(signature = (rows, nb, nblocks, border = 0, keep = true, control = "none"))]
    fn new(
        py: Python<'_>,
        rows: Py<PyAny>,
        nb: usize,
        nblocks: usize,
        border: usize,
        keep: bool,
        control: &str,
    ) -> PyResult<Self> {
        let ctl = match control {
            "none" => HessenbergControl::None,
            "skip_update" => HessenbergControl::SkipUpdate,
            "no_pivot" => HessenbergControl::NoPivot,
            _ => return Err(PyValueError::new_err(format!("unknown control {control:?}"))),
        };
        let n = nb
            .checked_mul(nblocks)
            .and_then(|m| m.checked_add(border))
            .ok_or_else(|| PyValueError::new_err("matrix too large"))?;
        let mut raised = None;
        let lu = py.detach(|| {
            let fill = |g: usize, out: [&mut [f64]; 4]| {
                let first = if g < nblocks { g.saturating_sub(1) * nb } else { 0 };
                block_row(&rows, g, n - first, out).map_err(|e| {
                    raised = Some(e);
                    "rows failed".to_string()
                })
            };
            HessenbergCLu::factor_control(nb, nblocks, border, fill, keep, ctl)
        });
        match (raised, lu) {
            (Some(e), _) => Err(e),
            (None, lu) => Ok(PyHessenbergCLu {
                lu: lu.map_err(PyValueError::new_err)?,
            }),
        }
    }

    /// the order of T
    #[getter]
    fn n(&self) -> usize {
        self.lu.n()
    }

    /// (ln|det T|, arg det T in (-pi, pi])
    fn logdet(&self) -> (f64, f64) {
        self.lu.logdet()
    }

    /// x with T x = b, or T^T x = b (no conjugation) when transpose: b and x as the parts Re hi, Re lo, Im hi, Im lo
    #[pyo3(signature = (brh, brl, bih, bil, transpose = false))]
    fn solve<'py>(
        &self,
        py: Python<'py>,
        brh: PyReadonlyArray1<'py, f64>,
        brl: PyReadonlyArray1<'py, f64>,
        bih: PyReadonlyArray1<'py, f64>,
        bil: PyReadonlyArray1<'py, f64>,
        transpose: bool,
    ) -> PyResult<Parts<'py>> {
        let mut rh = crate::slice(&brh, "brh")?.to_vec();
        let mut rl = crate::slice(&brl, "brl")?.to_vec();
        let mut ih = crate::slice(&bih, "bih")?.to_vec();
        let mut il = crate::slice(&bil, "bil")?.to_vec();
        py.detach(|| self.lu.solve([&mut rh, &mut rl, &mut ih, &mut il], transpose))
            .map_err(PyValueError::new_err)?;
        Ok((
            rh.into_pyarray(py),
            rl.into_pyarray(py),
            ih.into_pyarray(py),
            il.into_pyarray(py),
        ))
    }
}

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<PyHessenbergCLu>()
}
