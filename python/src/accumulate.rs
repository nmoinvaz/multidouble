//! Running sums, products and maxima of double-double arrays down the columns of a matrix, for `DDArray`
use multidouble::dd::DD;
use multidouble::dv::DV;
use multidouble::simd::{self, Kernel, Simd};
use numpy::{IntoPyArray, PyArray2, PyArrayMethods, PyReadonlyArray2, PyUntypedArrayMethods};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;

type Pair2<'py> = (Bound<'py, PyArray2<f64>>, Bound<'py, PyArray2<f64>>);

const PRODUCT: u8 = 1;
const MAXIMUM: u8 = 2;

/// Row 0 of a (n, w) as it is, and each further row of out the one above it op that row of a: 8 columns at a time on the
/// backend S, the last block padded, so that each column has the bits of `+` or `*` done one after another
struct Columns<'a> {
    product: bool,
    w: usize,
    a: (&'a [f64], &'a [f64]),
    out: (&'a mut [f64], &'a mut [f64]),
}

impl Kernel for Columns<'_> {
    type Output = ();
    #[inline(always)]
    fn run<S: Simd>(self) {
        let (w, a, out) = (self.w, self.a, self.out);
        for c in (0..w).step_by(8) {
            let m = (w - c).min(8);
            let mut acc = DV::<S>::zero();
            for (k, row) in (c..a.0.len()).step_by(w).enumerate() {
                let (mut h, mut l) = ([0.0; 8], [0.0; 8]);
                h[..m].copy_from_slice(&a.0[row..row + m]);
                l[..m].copy_from_slice(&a.1[row..row + m]);
                let x = DV::load(&h, &l);
                acc = match (k, self.product) {
                    (0, _) => x,
                    (_, false) => acc + x,
                    (_, true) => acc * x,
                };
                acc.store(&mut h, &mut l);
                out.0[row..row + m].copy_from_slice(&h[..m]);
                out.1[row..row + m].copy_from_slice(&l[..m]);
            }
        }
    }
}

/// the larger of two normalized numbers, NaN where either is
fn larger(a: DD, b: DD) -> DD {
    let above = b.hi > a.hi || b.hi == a.hi && b.lo > a.lo;
    if !a.hi.is_nan() && (above || b.hi.is_nan()) {
        b
    } else {
        a
    }
}

/// the running sums (op 0), products (1) or maxima (2) down each column of a C-contiguous (n, w) array of normalized
/// double-doubles
#[pyfunction]
fn dd_accumulate<'py>(
    py: Python<'py>,
    op: u8,
    ah: PyReadonlyArray2<'py, f64>,
    al: PyReadonlyArray2<'py, f64>,
) -> PyResult<Pair2<'py>> {
    let &[n, w] = ah.shape() else {
        return Err(PyValueError::new_err("ah must be two-dimensional"));
    };
    if al.shape() != ah.shape() || op > MAXIMUM {
        return Err(PyValueError::new_err(
            "ah and al must have one shape, and op be 0, 1 or 2",
        ));
    }
    let (h, l) = (crate::rows(&ah, "ah")?, crate::rows(&al, "al")?);
    let (mut oh, mut ol) = (h.to_vec(), l.to_vec());
    if op == MAXIMUM {
        for i in w..oh.len() {
            let up = DD {
                hi: oh[i - w],
                lo: ol[i - w],
            };
            let m = larger(up, DD { hi: oh[i], lo: ol[i] });
            (oh[i], ol[i]) = (m.hi, m.lo);
        }
    } else if w > 0 {
        simd::dispatch(Columns {
            product: op == PRODUCT,
            w,
            a: (h, l),
            out: (&mut oh, &mut ol),
        });
    }
    let shaped = |v: Vec<f64>| v.into_pyarray(py).reshape([n, w]);
    Ok((shaped(oh)?, shaped(ol)?))
}

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(dd_accumulate, m)?)
}
