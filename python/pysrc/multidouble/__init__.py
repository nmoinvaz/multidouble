"""Double-double arithmetic on numpy arrays.

A double-double array is a pair of float64 arrays (hi, lo) with value hi + lo elementwise (about 32 significant digits).

Backed by the Rust crate multidouble, on the best SIMD backend the CPU has (``isa()``):

- ``add``, ``sub``, ``mul``, ``div``: elementwise operations; ``dd_op(op, ...)`` with op 0 add, 1 mul, 2 div, 3 sub;
- ``fast_div``: elementwise division by two quotients where ``div`` takes three, in about a quarter of the time,
  within 15 2^-106 + 56 2^-159 relative for normalized pairs and barring underflow and overflow;
- ``DDArray``: an array of double-double numbers with numpy's operators, broadcasting, ``@`` and slices, over the
  functions below, which refuses numpy's own functions where they would round it to float64; its methods ``exp``,
  ``log``, ``sin``, ``cos``, ``sinh`` and ``cosh`` have proved error bounds;
- ``dd_dot``: a dot product in double-double, the exact sum rounded to double-double (to within about 2^-142 sum |x_i
  y_i| before the rounding, for normalized pairs), barring underflow and overflow; with ``fast=True`` in about 40% of
  the time, typically to about (min(n, 64) / 8 + 13 + n^3 2^-71 / 3) 2^-106 of sum |x_i y_i|; ``dd_dot_bound``,
  ``dd_matvec_bound`` and ``dd_matmul_bound`` give proved bounds;
- ``dd_matvec``: A v in double-double, each row a ``dd_dot``; ``dd_matmul``: A B, each entry its sum rounded once to
  double-double, from n, m and k of 128 up by Ozaki scheme II; both take ``fast`` as
  ``dd_dot`` does;
- ``HessenbergCLu``: the LU of a complex double-double block upper Hessenberg matrix with dense borders, its
  determinant and solves, the matrix given block row by block row;
- ``dd_horner``: sum_k c_k a^k by Horner's rule in double-double at a float a, each step ``dd_add(c_k, dd_scale(p,
  a))`` bit for bit;
- ``dd_solve``: x with A x = b by LU with partial pivoting, A and b in double-double, refined in quad-double to x
  rounded to double-double while cond(A) 2^-104 stays well below one; ``DDLu`` factors A once for several solves
  (and solves with A^T, several right-hand sides at once), or factors a float64 matrix in f64;
- ``qd_solve``: x with A x = b by LU with partial pivoting in quad-double, A and b as four float64 part arrays each,
  refined in octo-double to x rounded to quad-double while cond(A) 2^-209 stays well below one; ``QDLu`` factors A
  once for several solves (and solves with A^T);
- ``dd_logdet``, ``qd_logdet``: the sign and ln|det A| of a real square matrix by the LU of ``dd_solve`` or
  ``qd_solve``, with the smallest and largest pivot, A as two or four float64 part arrays (a float64 matrix a is
  (a, zeros));
- ``ruiz_pow2``, ``scale_pow2``: power-of-two row and column scalings of a matrix by Ruiz's iteration, and their
  exact application to every part of it, e.g. before ``dd_logdet`` or ``qd_logdet``;
- ``qd_add_dd``: a quad-double array (four float64 arrays) plus a double-double one, elementwise in quad-double;
- ``qd_axpy``: y + a x for quad-double arrays x, y and a float a, elementwise in quad-double;
- ``qd_add``, ``qd_sub``, ``qd_mul``, ``qd_div``: elementwise quad-double operations on four-part arrays; ``qd_op(op,
  ...)`` with op 0 add, 1 mul, 2 div, 3 sub;
- ``od_solve``: x with A x = b by LU with partial pivoting in octo-double, A and b as eight float64 part arrays each,
  to about cond(A) 2^-418; ``ODLu`` factors A once for several solves (and solves with A^T);
- ``od_solve_mixed``: the same x by a quad-double LU refined in octo-double, in about a third of the time and with
  less error where the refinement converges; ``ODMixedLu`` factors A once for several solves (and solves with A^T);
- ``od_add_dd``: an octo-double array (eight float64 arrays) plus a double-double one, elementwise in octo-double;
- ``od_axpy``: y + a x for octo-double arrays x, y and a float a, elementwise in octo-double;
- ``dd_inv``, ``dd_lstsq``, ``dd_eigh``: the inverse, least squares with (A^T A)^-1 by Householder QR, and the
  eigensystem of a symmetric matrix by cyclic Jacobi, in double-double corrected with quad-double residuals, serial in
  one fixed order, so that they keep double-double accuracy while cond(A) 2^-104 is well below one (tested to cond(A)
  = 2e18) and give the same bits on every machine; A as a  float64 array or a (hi, lo) tuple.

Their array arguments may be any arrays or sequences of real numbers, strided, in Fortran order or of another numeric
dtype. Each is converted to a C-contiguous float64 array, and one that is already so is passed on without a copy.

In numpy, for code that composes them with other numpy operations (these are plain numpy expressions, so the same
inputs give the same bits on every machine with IEEE float64 arithmetic):

- ``two_sum``, ``two_prod``: the error-free transformations (``two_prod`` by Dekker's splitting, no FMA needed);
- ``dd_add`` (the accurate double-double sum), ``dd_scale`` (times an f64 scalar), ``dd_axpy`` (y + a x);
- ``dd_norm`` (max |hi + lo|);
- ``dd_from_mp``, ``qd_from_mp``, ``od_from_mp`` and ``parts_from_mp(v, n)``: the 2, 4, 8 or n parts of mpmath numbers,
  each the nearest float64 to what the ones before leave, the remainders exact; ``mp_from_parts``, their exact sums
  (needs mpmath);
- ``gcr``: x with A x = b in double-double by preconditioned GMRES (its GCR form), given the products A u in
  double-double and a preconditioner, typically an f64 LU of A: the refinement of a mixed-precision solve.
"""
import sys
import time
from collections import namedtuple

import numpy as np

from . import _multidouble as _md
from ._multidouble import isa

__all__ = ["add", "sub", "mul", "div", "dd_op", "dd_matvec", "dd_horner", "dd_solve", "DDLu", "qd_solve", "QDLu",
           "qd_add_dd", "qd_axpy", "isa", "two_sum", "two_prod", "dd_add", "dd_scale", "dd_axpy", "dd_norm", "dd_from_mp", "dd_dot",
           "gcr", "dd_logdet", "qd_logdet"]


def _masked(v):
    """v, or an array or element of a sequence or object array v (nested ones included), has a masked value"""
    # no masked value exists before numpy.ma loads, and loading it fails once a scalar type without
    # finfo is registered (xprec 1.4.7, numpy 2.5)
    ma = sys.modules.get("numpy.ma")
    # getattr: another thread may be partway through importing it
    is_masked = getattr(ma, "isMaskedArray", None)
    if is_masked is not None and is_masked(v):
        return bool(ma.getmaskarray(v).any())
    if isinstance(v, np.ndarray) and v.dtype == object:
        return any(_masked(x) for x in v.flat)
    if isinstance(v, (list, tuple)):
        return any(_masked(x) for x in v)
    return False


_F64 = np.dtype(np.float64)


def _f64(v, name):
    """v as a C-contiguous float64 array for the Rust functions: v itself if it is one (no copy), else a converted
    copy (np.ascontiguousarray, copied again if its memory is not aligned for float64, as in a view at an odd byte
    offset of a buffer). Any array or sequence of real numbers converts (float, integer, unsigned and bool
    dtypes, and objects that float() converts). Complex, string and other dtypes, None and masked values raise
    TypeError naming the argument, where numpy's conversion would drop an imaginary part or a mask, parse a string or
    give nan. The elementwise bindings (dd_op, add, sub, mul, div, fast_div, qd_add_dd, qd_axpy, od_add_dd, od_axpy),
    dd_dot, dd_matvec and dd_matmul make the first check below in Rust and call this only for other values."""
    # the common case first, in a third of the time of the checks below: an aligned C-contiguous float64 array, not a
    # subclass such as a masked array, of one dimension or more (np.ascontiguousarray makes a 0-d one 1-d); numpy's
    # float64 dtype is one object
    if type(v) is np.ndarray and v.dtype is _F64 and v.ndim:
        f = v.flags
        if f.c_contiguous and f.aligned:
            return v
    # np.asarray drops the masks, also of masked arrays in a list, and passes the hidden values on
    if _masked(v):
        raise TypeError(f"{name} must not have masked values")
    a = np.asarray(v)
    if a.dtype.kind == "O":
        # astype would turn None into nan and parse strings
        if any(x is None or isinstance(x, (str, bytes)) for x in a.flat):
            raise TypeError(f"{name} must be real numbers, not None or strings")
        try:
            a = a.astype(np.float64)
        except (TypeError, ValueError) as e:
            raise TypeError(f"{name} must be real numbers ({e})") from e
    elif a.dtype.kind not in "biuf":
        raise TypeError(f"{name} must be real numbers, not {a.dtype}")
    a = np.ascontiguousarray(a, dtype=np.float64)
    # np.ascontiguousarray keeps a misaligned array, which the Rust functions refuse
    return a if a.flags.aligned else a.copy()


def dd_op(op, ah, al, bh, bl):
    """(ah + al) op (bh + bl) elementwise in double-double, any length: op 0 add, 1 mul, 2 div, 3 sub. Returns the
    (hi, lo) arrays of the result."""
    return _md.dd_op(op, ah, al, bh, bl)


def add(ah, al, bh, bl):
    """a + b in double-double, elementwise: (hi, lo)"""
    return _md.add(ah, al, bh, bl)


def sub(ah, al, bh, bl):
    """a - b in double-double, elementwise: (hi, lo)"""
    return _md.sub(ah, al, bh, bl)


def mul(ah, al, bh, bl):
    """a b in double-double, elementwise: (hi, lo)"""
    return _md.mul(ah, al, bh, bl)


def div(ah, al, bh, bl):
    """a / b in double-double, elementwise: (hi, lo)"""
    return _md.div(ah, al, bh, bl)


def fast_div(ah, al, bh, bl):
    """a / b in double-double by two quotients, elementwise: (hi, lo); div takes three, in about four
    times the time. Within 15 2^-106 + 56 2^-159 relative for normalized pairs (|lo| at most half an
    ulp of hi, as every result here is), a finite nonzero divisor and no underflow or overflow."""
    return _md.fast_div(ah, al, bh, bl)


__all__ += ["fast_div"]


def dd_matvec(ah, al, vh, vl, fast=False):
    """A v in double-double: A as (n, m) hi and lo arrays, v as hi and lo arrays of length m, each row of the result
    the dot product of dd_dot with the same fast: by default the exact sum rounded to double-double. Row i is bitwise
    dd_matmul(A, B, fast)[i, j] for B[:, j] = v with fast=True, and by default where dd_matmul takes dd_dot's sums.
    Returns the (hi, lo) arrays of A v."""
    return _md.dd_matvec(ah, al, vh, vl, fast)


def dd_matmul(ah, al, bh, bl, fast=False):
    """A B in double-double: A as (n, m) hi and lo arrays and B as (m, k) ones, the same bits on every backend, barring
    underflow and overflow. By default each entry is the exact sum rounded to double-double: from n, m and k of 128 up
    (and m up to 3872) by Ozaki scheme II, to within about 2^-174.7 sum_l |a_il b_lj| before the rounding; otherwise as
    dd_dot, to within about 2^-142 sum_l |a_il b_lj| for normalized pairs, column j bitwise dd_matvec(A, B[:, j]). The
    two give the same entries except within about 2^-142 sum_l |a_il b_lj| of a midpoint of the rounding. With fast=True
    each entry is dd_dot with fast of a row of A and a column of B, column j bitwise dd_matvec(A, B[:, j], fast),
    and errs as dd_dot with fast does, in about 65% of the default's time at n = 256 on an Apple M5. Returns the (hi, lo) arrays of A B, (n, k). The GIL is released during the product, so
    products on several Python threads run at the same time."""
    return _md.dd_matmul(ah, al, bh, bl, fast)


__all__ += ["dd_matmul"]


def dd_horner(ch, cl, a):
    """sum_k (ch + cl)_k a^k by Horner's rule in double-double at a float a. ch and cl hold the hi and lo parts of the
    coefficients c_0, ..., c_N, each a sequence of N + 1 arrays of one length n or an (N + 1, n) array, the form in
    which a Taylor series' coefficients are collected order by order. From p = c_N each step p = c_k + a p is
    dd_add(c_k, dd_scale(p, a)) bit for bit, in Rust, 8 values at a time on the best SIMD backend. A sum with
    float64 powers a**k would carry an error of about 2^-53 of each term unless a is a power of two. Returns the
    (hi, lo) arrays of the n sums."""
    h, l = _f64(ch, "ch"), _f64(cl, "cl")
    if h.ndim != 2 or l.ndim != 2:
        raise ValueError("ch and cl must be sequences of N + 1 arrays of one length, or (N + 1, n) arrays")
    return _md.dd_horner(h, l, float(a))


def dd_solve(ah, al, bh, bl, max_steps=10, control="none"):
    """x with A x = b in double-double: A as (n, n) hi and lo arrays and b as hi and lo arrays of length n, each entry
    the exact sum of its two parts. The double-double LU with partial pivoting (serial) gives a first x, which errs by
    about cond(A) 2^-104, and each refinement step forms b - A x in quad-double, solves for the correction with the LU
    and adds it to x, kept in quad-double (dd_inv's steps on one column). A step multiplies the error by about cond(A)
    2^-104, so x is A^-1 b rounded to double-double after two steps at cond(A) = 10^3 or 10^17. Refinement stops as
    dd_inv's does, or after max_steps steps; max_steps=0 gives the LU's solution, the bits of DDLu(ah, al).solve. The
    sums run in one fixed order, the same bits on every machine. control: "none", or "resid_dd" (each residual in
    double-double, a breakage for the tests' controls). Returns the (hi, lo) arrays of x. Raises ValueError if A is
    not square or singular (an exactly zero pivot), b's length is not n, an entry is not finite or x overflows."""
    return _md.dd_solve(_f64(ah, "ah"), _f64(al, "al"), _f64(bh, "bh"), _f64(bl, "bl"), int(max_steps), str(control))


class DDLu:
    """The double-double LU of A with partial pivoting (the Rust crate's DDLu), factored once for several solves:
    DDLu(ah, al) with A as (n, n) hi and lo arrays, each entry the exact sum of its two parts, or DDLu.factor_f64(a),
    the f64 LU of a float64 matrix, e.g. the preconditioner of a mixed-precision solve. par: update the trailing
    columns on rayon's threads (RAYON_NUM_THREADS sets how many), with the same bits. The factorization costs about
    n^3 / 3 double-double multiply-adds (f64 ones for factor_f64) and each solve about n^2. Raises ValueError if A is
    singular (an exactly zero pivot) or has an entry that is not finite."""

    def __init__(self, ah, al, par=False):
        self._lu = _md.DDLu(_f64(ah, "ah"), _f64(al, "al"), bool(par))

    @classmethod
    def factor_f64(cls, a, par=False):
        """the LU of a float64 matrix A ((n, n)) in plain f64 (backward stable, L U = P (A + E) with |E| of the order
        of n 2^-53 |L| |U|), its factors stored with zero lo parts, so that solve runs in double-double on them: x to
        about cond(A) 2^-53 relative"""
        self = cls.__new__(cls)
        self._lu = _md.DDLu.factor_f64(_f64(a, "a"), bool(par))
        return self

    @property
    def n(self):
        """the order of A"""
        return self._lu.n

    def solve(self, bh, bl, transpose=False, par=False):
        """x with A x = b in double-double, or A^T x = b when transpose: b as hi and lo arrays of shape (n,) or (n, k)
        (k right-hand sides, the columns of b), each entry the exact sum of its two parts. k columns run eight to a
        lane vector (and the groups of eight on rayon's threads when par), each column bitwise its own solve of shape
        (n,). With the factors of DDLu(ah, al) (not factor_f64) and normalized parts (hi the float64 nearest hi + lo),
        A x = b gives the bits of dd_solve with max_steps=0. Returns the (hi, lo) arrays of x, of b's shape. Raises
        ValueError if b has an entry that is not finite or the wrong shape."""
        return self._lu.solve(_f64(bh, "bh"), _f64(bl, "bl"), bool(transpose), bool(par))


def _parts(names, *v):
    """each of the arrays v converted by _f64 under its name, e.g. the four parts a0, a1, a2, a3 of a quad-double
    array"""
    return [_f64(x, n) for x, n in zip(v, names)]


class HessenbergCLu:
    """The LU with partial pivoting of a complex double-double block upper Hessenberg matrix with dense borders (the
    Rust crate's HessenbergCLu). T is of order n = nb nblocks + border: its leading nb nblocks square is zero below
    its first block subdiagonal, its last border rows and columns are dense. rows(g) returns block row g of T as four
    2-D float64 arrays (Re hi, Re lo, Im hi, Im lo): for g < nblocks, nb rows by the columns (max(g, 1) - 1) nb to n;
    for g = nblocks, asked for when border > 0, the border rows by all n columns. Only 2 nb + border rows are held
    while factoring. keep: hold the factors, for solve. control: "none", or "skip_update" or "no_pivot" (breakages for
    the tests' controls). The same bits on every backend. Raises ValueError for a block row of another shape, or a
    singular or non-finite pivot."""

    def __init__(self, rows, nb, nblocks, border=0, keep=True, control="none"):
        def block_row(g):
            return tuple(_f64(a, "a block row") for a in rows(g))

        self._lu = _md.HessenbergCLu(block_row, int(nb), int(nblocks), int(border), bool(keep), str(control))

    @property
    def n(self):
        """the order of T"""
        return self._lu.n

    def logdet(self):
        """(ln|det T|, arg det T in (-pi, pi]) from the pivots rounded to f64"""
        return self._lu.logdet()

    def solve(self, brh, brl, bih, bil, transpose=False):
        """x with T x = b, or T^T x = b (no conjugation) when transpose: b and the returned x as four arrays of length
        n (Re hi, Re lo, Im hi, Im lo)"""
        return self._lu.solve(*_parts(("brh", "brl", "bih", "bil"), brh, brl, bih, bil), bool(transpose))


__all__ += ["HessenbergCLu"]


def qd_matmul(a0, a1, a2, a3, b0, b1, b2, b3):
    """A B in quad-double: A as four (n, m) part arrays and B as four (m, k) ones, the parts of an entry normalized as a
    quad-double keeps them (the output of qd_from_mp, qd_op or qd_solve), the same bits on every backend, barring
    underflow and overflow. From n, m and k of 16 up, and m up to 512, the sums come by Ozaki scheme II, to within about
    2^-205.8 sum_l |a_il b_lj|; other products add quad-double products. The GIL is released during the product, so
    products on several Python threads run at the same time. Returns the four parts of A B, (n, k)."""
    a = _parts(("a0", "a1", "a2", "a3"), a0, a1, a2, a3)
    b = _parts(("b0", "b1", "b2", "b3"), b0, b1, b2, b3)
    return _md.qd_matmul(*a, *b)


__all__ += ["qd_matmul"]


def qd_solve(a0, a1, a2, a3, b0, b1, b2, b3, max_steps=10, control="none"):
    """x with A x = b in quad-double, by LU with partial pivoting (the Rust crate's QDLu: getf2 order below n = 32,
    blocked from there with the trailing products by Ozaki scheme II, its updates 8 rows at a time on the best SIMD
    backend, bitwise the same on every backend): A as four (n, n) part arrays (A = a0 + a1 + a2 + a3 entrywise), b as
    four part arrays of shape (n,), or (n, k) for k right-hand sides, the columns of b. Each entry is the exact sum of
    its four parts in any order, so any four parts summing to the value will do, and normalized parts give the bits of
    their renormalization as before. The LU's x errs by about cond(A) 2^-209 relative (partial pivoting is backward
    stable), and each refinement step forms b - A x in octo-double from A's entries and x kept in octo-double, solves
    for the correction with the LU and adds it to x (Moler's iterative refinement, each column on its own). A step
    multiplies the error by about cond(A) 2^-209, so x is A^-1 b rounded to quad-double after two steps at cond(A) =
    10^31. Refinement stops when a correction is at most 2^-209 of x, when it is more than half the one before or not
    finite, which is then left out, or after max_steps steps; max_steps=0 gives the LU's solution, the bits of
    QDLu(a0, a1, a2, a3).solve(b0, b1, b2, b3), which keeps the factors. control: "none", or "resid_qd" (each
    residual in quad-double, a breakage for the tests' controls). Returns the four parts of x, of b's shape. Raises
    ValueError if A is singular (an exactly zero pivot), if A or b has an entry that is not finite, or for mismatched
    shapes."""
    a = _parts(("a0", "a1", "a2", "a3"), a0, a1, a2, a3)
    b = _parts(("b0", "b1", "b2", "b3"), b0, b1, b2, b3)
    return _md.qd_solve(*a, *b, int(max_steps), str(control))


class QDLu:
    """The quad-double LU of A with partial pivoting, factored once for several solves, e.g. the same Jacobian over
    several Newton steps: QDLu(a0, a1, a2, a3) with A as four (n, n) part arrays, each entry the exact sum of its parts
    in any order. The factorization costs about n^3 / 3 quad-double multiply-adds and each solve about n^2. Raises
    ValueError if A is singular or has an entry that is not finite."""

    def __init__(self, a0, a1, a2, a3):
        self._lu = _md.QDLu(*_parts(("a0", "a1", "a2", "a3"), a0, a1, a2, a3))

    @property
    def n(self):
        """the order of A"""
        return self._lu.n

    def solve(self, b0, b1, b2, b3, transpose=False):
        """x with A x = b in quad-double, or A^T x = b when transpose: b as four part arrays of shape (n,) or (n, k),
        each entry the exact sum of its parts in any order. Returns the four parts of x, of b's shape. A x = b gives the
        bits of qd_solve with max_steps=0 (8 rows at a time on the SIMD lanes); A^T x = b runs in scalar quad-double. Raises ValueError
        if b has an entry that is not finite or the wrong shape."""
        return self._lu.solve(*_parts(("b0", "b1", "b2", "b3"), b0, b1, b2, b3), bool(transpose))


def dd_logdet(ah, al, par=False, control="none"):
    """(sign, ln|det A|, min |u_kk|, max |u_kk|) of a real square matrix A, by the double-double LU with partial
    pivoting of dd_solve (the Rust crate's DDLu): A as (n, n) hi and lo arrays, each entry the exact sum of its two
    parts, so a float64 matrix a is (a, np.zeros_like(a)). The sign, 1.0 or -1.0, is that of the product of the pivots
    u_kk, flipped once per row interchange. ln|det A| is the float64 sum of ln|u_kk|, each pivot rounded to float64, so
    it carries float64 rounding of about n 2^-53 (1 + sum_k |ln|u_kk||) at most. min and max |u_kk| are over the
    pivots' leading parts. The factors are those of a matrix within about n 2^-106 |L| |U| of A entrywise (partial
    pivoting is backward stable), so the sign is that of det A unless a perturbation that small makes A singular.
    par: update the trailing columns on rayon's threads (RAYON_NUM_THREADS, read at their first use, sets how many),
    with the same bits. The factorization costs about n^3 / 3 double-double multiply-adds. control: "none", or a
    breakage for tests' controls: "no_pivot" (the LU without row interchanges) or "no_swap_sign" (the sign without its
    flip per interchange). Raises ValueError if A is singular (an exactly zero pivot), has an entry that is not finite,
    or is not square, and for an unknown control."""
    return _md.dd_logdet(_f64(ah, "ah"), _f64(al, "al"), bool(par), str(control))


def qd_logdet(a0, a1, a2, a3, par=False, control="none"):
    """(sign, ln|det A|, min |u_kk|, max |u_kk|) of a real square matrix A, by the quad-double LU with partial
    pivoting of qd_solve (the Rust crate's QDLu): A as four (n, n) part arrays, each entry the exact sum of its parts in
    any order, so a float64 matrix a is (a, z, z, z) with z = np.zeros_like(a). The sign and ln|det A| follow the rules
    of dd_logdet, ln|det A| again a float64 sum. The factors are those of a matrix within about n 2^-209 |L| |U| of A
    entrywise, so the sign is that of det A where A is too close to a singular matrix for dd_logdet. par as for
    dd_logdet. The factorization costs about n^3 / 3 quad-double multiply-adds. control: those of dd_logdet, and
    "update_dd" (every trailing update rounded to double-double). Raises ValueError if A is singular (an exactly zero
    pivot), has an entry that is not finite, or is not square, and for an unknown control."""
    return _md.qd_logdet(*_parts(("a0", "a1", "a2", "a3"), a0, a1, a2, a3), bool(par), str(control))


def ruiz_pow2(a, iters=40):
    """Power-of-two row and column scalings of a real matrix A by Ruiz's iteration in the max norm (D. Ruiz, "A scaling
    algorithm to equilibrate both rows and columns norms in matrices", RAL-TR-2001-034, 2001): integer arrays r and c
    with diag(2^r) A diag(2^c) of max norm in [1/2, 2) in every row and column that is not zero, once the iteration has
    converged (at most iters sweeps). Each sweep scales every row by 2^-floor(e/2), e the exponent of its max norm m
    (m = f 2^e, 1/2 <= f < 1, by np.frexp), and then every column the same way: a power of two near 1/sqrt(m), with no
    libm call, so the scalings are the same on every machine. A is a float64 matrix, e.g. the hi parts or the sum of
    the parts of a double- or quad-double one; scale_pow2 applies the scalings to every part exactly. Before an LU,
    for dd_logdet or qd_logdet of the scaled matrix S: ln|det A| = ln|det S| - (sum r + sum c) ln 2, and sign det A =
    sign det S. Returns (r, c) as int64 arrays."""
    B = np.abs(_f64(a, "a"))
    if B.ndim != 2:
        raise ValueError("a must be a matrix")
    r = np.zeros(B.shape[0], dtype=np.int64)
    c = np.zeros(B.shape[1], dtype=np.int64)
    if B.size == 0:
        return r, c
    for _ in range(int(iters)):
        # frexp gives the exponent 0 for zero, inf and nan: such a row or column is left alone; np.intc, as
        # NumPy 1.21 has ldexp loops for C int and long only (long is 32 bits on Windows)
        dr = -(np.frexp(B.max(axis=1))[1].astype(np.intc) // 2)
        B = np.ldexp(B, dr[:, None])
        dc = -(np.frexp(B.max(axis=0))[1].astype(np.intc) // 2)
        B = np.ldexp(B, dc[None, :])
        r += dr
        c += dc
        if not (dr.any() or dc.any()):
            break
    return r, c


def scale_pow2(r, c, *parts):
    """diag(2^r) A diag(2^c) for A given as part arrays (one float64 matrix, or the two, four or eight parts of a
    double-, quad- or octo-double one), each part scaled by the same powers of two (np.ldexp), so that their sum is
    scaled exactly. Raises ValueError if a scaled finite entry is not exact (it would overflow, or lose bits below
    2^-1022), naming the entry. Returns the scaled parts, C-contiguous."""
    r = np.asarray(r, dtype=np.int64)
    c = np.asarray(c, dtype=np.int64)
    rn, cn = r[:, None] < 0, c[None, :] < 0
    e = r[:, None] + c[None, :]
    # an int64 sum that wraps has the sign opposite to its terms', and its exponent is beyond the range of any finite
    # entry; 2^+-4096 overflows or underflows every finite nonzero float64, so the clamp changes no result, and it
    # keeps e in np.intc for ldexp
    wrapped = (rn == cn) & ((e < 0) != rn)
    e = np.where(wrapped, np.where(rn, -4096, 4096), np.clip(e, -4096, 4096)).astype(np.intc)
    out = []
    for q, p in enumerate(parts):
        p = _f64(p, f"part {q}")
        if p.shape != e.shape:
            raise ValueError(f"part {q} has shape {p.shape}, not ({len(r)}, {len(c)})")
        # an overflow or a loss of bits shows in the round trip below, which raises
        with np.errstate(over="ignore", under="ignore"):
            s = np.ldexp(p, e)
            bad = np.isfinite(p) & (np.ldexp(s, -e) != p)
        if bad.any():
            i, j = (int(t) for t in np.argwhere(bad)[0])
            raise ValueError(f"part {q} entry ({i}, {j}) is not scaled exactly by 2^{int(r[i]) + int(c[j])}")
        out.append(np.ascontiguousarray(s))
    return out


__all__ += ["ruiz_pow2", "scale_pow2"]


def qd_add_dd(z0, z1, z2, z3, dh, dl):
    """(z0 + z1 + z2 + z3) + (dh + dl) elementwise in quad-double: a quad-double array (four float64 arrays, each
    element the exact sum of its parts in any order) plus a double-double one. Returns the four parts of the result,
    renormalized."""
    return _md.qd_add_dd(z0, z1, z2, z3, dh, dl)


def qd_axpy(a, x0, x1, x2, x3, y0, y1, y2, y3):
    """y + a x elementwise in quad-double for quad-double arrays x and y (four float64 arrays each, the parts
    normalized) and a float a. Returns the four parts of the result."""
    return _md.qd_axpy(a, x0, x1, x2, x3, y0, y1, y2, y3)


def qd_op(op, a0, a1, a2, a3, b0, b1, b2, b3):
    """(a0 + a1 + a2 + a3) op (b0 + b1 + b2 + b3) elementwise in quad-double, any length: op 0 add, 1 mul, 2 div, 3
    sub, each element's four parts in any order (renormalized first, as qd_add_dd takes them), 8 elements at a time on
    the best SIMD backend and the rest in scalar quad-double, bitwise the same per element on every backend. mul and
    div are the crate's accurate_mul and accurate_div, with a fifth partial-product or quotient term: within 8 u^4 and
    16 u^4 of the result (u = 2^-53), where the default * and / take 16 u^4 and 32 u^4, for about 1.3 times the
    arithmetic. Returns the four parts of the result, normalized."""
    a = _parts(("a0", "a1", "a2", "a3"), a0, a1, a2, a3)
    b = _parts(("b0", "b1", "b2", "b3"), b0, b1, b2, b3)
    return _md.qd_op(int(op), *a, *b)


def qd_add(a0, a1, a2, a3, b0, b1, b2, b3):
    """a + b in quad-double, elementwise (qd_op 0): the four parts"""
    return qd_op(0, a0, a1, a2, a3, b0, b1, b2, b3)


def qd_sub(a0, a1, a2, a3, b0, b1, b2, b3):
    """a - b in quad-double, elementwise (qd_op 3): the four parts"""
    return qd_op(3, a0, a1, a2, a3, b0, b1, b2, b3)


def qd_mul(a0, a1, a2, a3, b0, b1, b2, b3):
    """a b in quad-double, elementwise (qd_op 1): the four parts"""
    return qd_op(1, a0, a1, a2, a3, b0, b1, b2, b3)


def qd_div(a0, a1, a2, a3, b0, b1, b2, b3):
    """a / b in quad-double, elementwise (qd_op 2): the four parts"""
    return qd_op(2, a0, a1, a2, a3, b0, b1, b2, b3)


__all__ += ["qd_op", "qd_add", "qd_sub", "qd_mul", "qd_div"]


def od_solve(a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7):
    """x with A x = b in octo-double, by LU with partial pivoting (the Rust crate's ODLu: getf2 order below n = 24,
    blocked from there with the trailing products by Ozaki scheme II, its updates 8 rows at a time on the best SIMD
    backend, bitwise the same on every backend): A as eight (n, n) part arrays (A = a0 + ... + a7 entrywise), b as
    eight part arrays of shape (n,), or (n, k) for k right-hand sides, the columns of b. Each entry is renormalized
    first, so any eight parts summing to the value will do. The error is about cond(A) 2^-418 relative (partial
    pivoting is backward stable). Returns the eight parts of x, of b's shape. Raises ValueError if A is singular (an
    exactly zero pivot), if A or b has an entry that is not finite, or for mismatched shapes. ODLu(a0, ...,
    a7).solve(b0, ..., b7) gives the same bits and keeps the factors. od_solve_mixed takes about a third of the time
    and errs less where its refinement converges (on the tests' systems, to cond(A) of about 10^60)."""
    a = [_f64(v, f"a{q}") for q, v in enumerate((a0, a1, a2, a3, a4, a5, a6, a7))]
    b = [_f64(v, f"b{q}") for q, v in enumerate((b0, b1, b2, b3, b4, b5, b6, b7))]
    return _md.od_solve(*a, *b)



def od_solve_mixed(a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7, max_steps=10, control="none"):
    """x with A x = b in octo-double, as od_solve takes A and b, by a quad-double LU refined in octo-double (the Rust
    crate's ODMixedLu): A's entries rounded to quad-double and factored (QDLu), then each step forms b - A x in
    octo-double from A's entries and x, solves for the correction with the LU and adds it to x (Moler's iterative
    refinement, each column on its own until one falls back). A step multiplies the error by about cond(A) 2^-209, so a
    well-conditioned solve takes two steps and about a third of od_solve's time, and its x is more accurate than
    od_solve's: the residual's error is far below that of the octo-double LU's factors, each update of which rounds to
    octo-double. Refinement stops when a correction is at most 2^-418 of x or predicts the next one to be (itself times
    its ratio to the one before), when it is more than half the one before or not finite, which is then left out, or
    after max_steps steps. x is od_solve's instead, at about a third more time, where A is singular once rounded to
    quad-double, where the first correction is not finite or the second does not contract, or where, from the second
    step on, the last two corrections predict x still above od_solve's accuracy after max_steps (on the tests' systems,
    from cond(A) of about 10^60). These checks follow the corrections, not cond(A): max_steps=1 falls back only on a
    first correction that is not finite, and max_steps=0 gives the quad-double LU's solution wherever that LU factors.
    After two steps, a correction that does not contract ends the refinement and keeps x. A fall back comes from how
    fast the corrections contract, which A's condition sets and not b, so once a column of b falls back the columns
    after it take od_solve's solve at once, without refinement steps. control: "none", "resid_qd" (each residual in
    quad-double) or "no_fallback" (no fall back to od_solve during refinement; A singular once rounded to quad-double
    still takes it), breakages for the tests' controls. Returns the eight parts of x, of b's shape. Raises ValueError as
    od_solve does. Each column's refinement costs about 1.8 times a solve with od_solve's factors, so that past about 15
    right-hand sides (at n = 100 and 200) od_solve takes less time; ODMixedLu keeps the factors for several solves."""
    a = [_f64(v, f"a{q}") for q, v in enumerate((a0, a1, a2, a3, a4, a5, a6, a7))]
    b = [_f64(v, f"b{q}") for q, v in enumerate((b0, b1, b2, b3, b4, b5, b6, b7))]
    return _md.od_solve_mixed(*a, *b, int(max_steps), str(control))


class ODLu:
    """The octo-double LU of A with partial pivoting, factored once for several solves: ODLu(a0, ..., a7) with A as
    eight (n, n) part arrays, each entry renormalized first. The factorization costs about n^3 / 3 octo-double
    multiply-adds and each solve about n^2. Raises ValueError if A is singular or has an entry that is not finite."""

    def __init__(self, a0, a1, a2, a3, a4, a5, a6, a7):
        """factor A = a0 + ... + a7 (eight (n, n) part arrays)"""
        self._lu = _md.ODLu(*[_f64(v, f"a{q}") for q, v in enumerate((a0, a1, a2, a3, a4, a5, a6, a7))])

    @property
    def n(self):
        """the order of A"""
        return self._lu.n

    def solve(self, b0, b1, b2, b3, b4, b5, b6, b7, transpose=False):
        """x with A x = b in octo-double, or A^T x = b when transpose: b as eight part arrays of shape (n,) or (n, k),
        each entry renormalized first. Returns the eight parts of x, of b's shape. A x = b gives the bits of od_solve
        (8 rows at a time on the SIMD lanes); A^T x = b runs in scalar octo-double. Raises ValueError if b has an
        entry that is not finite or the wrong shape."""
        b = [_f64(v, f"b{q}") for q, v in enumerate((b0, b1, b2, b3, b4, b5, b6, b7))]
        return self._lu.solve(*b, bool(transpose))


class ODMixedLu:
    """The solver of od_solve_mixed, factored once for several solves: ODMixedLu(a0, ..., a7) with A as ODLu takes it.
    A's entries are rounded to quad-double and factored, in about a quarter of ODLu's time; ODLu itself is factored on
    the first solve that falls back to it, and kept, or at once where A is singular once rounded to quad-double. Raises
    ValueError if A has an entry that is not finite, or is singular once rounded to quad-double and in octo-double."""

    def __init__(self, a0, a1, a2, a3, a4, a5, a6, a7):
        """factor A = a0 + ... + a7 (eight (n, n) part arrays)"""
        self._lu = _md.ODMixedLu(*[_f64(v, f"a{q}") for q, v in enumerate((a0, a1, a2, a3, a4, a5, a6, a7))])

    @property
    def n(self):
        """the order of A"""
        return self._lu.n

    def solve(self, b0, b1, b2, b3, b4, b5, b6, b7, transpose=False, max_steps=10):
        """x with A x = b in octo-double, or A^T x = b when transpose, refined as od_solve_mixed refines it: b as eight
        part arrays of shape (n,) or (n, k), each entry renormalized first. A x = b gives the bits of od_solve_mixed;
        A^T x = b forms its residuals from A^T, transposed on the first such solve, and falls back to ODLu's A^T x = b.
        A column of A x = b costs about 1.8 times one of ODLu's solves, so that past about 15 right-hand sides in all
        (at n = 100 and 200) ODLu takes less time, while this x errs less; a column of A^T x = b costs about what ODLu's
        does. Returns the eight parts of x, of b's shape. Raises ValueError if b has an entry that is not finite or the
        wrong shape, or if a solve falls back to ODLu and A is singular in octo-double."""
        b = [_f64(v, f"b{q}") for q, v in enumerate((b0, b1, b2, b3, b4, b5, b6, b7))]
        return self._lu.solve(*b, bool(transpose), int(max_steps))


def od_add_dd(z0, z1, z2, z3, z4, z5, z6, z7, dh, dl):
    """(z0 + ... + z7) + (dh + dl) elementwise in octo-double: an octo-double array (eight float64 arrays, each element
    renormalized first, as od_solve takes its entries) plus a double-double one, e.g. a Newton step applied to a state
    kept in octo-double. 8 elements at a time on the best SIMD backend and the rest in scalar octo-double, bitwise the
    same per element. Returns the eight parts of the result, renormalized."""
    return _md.od_add_dd(z0, z1, z2, z3, z4, z5, z6, z7, dh, dl)


def od_axpy(a, x0, x1, x2, x3, x4, x5, x6, x7, y0, y1, y2, y3, y4, y5, y6, y7):
    """y + a x elementwise in octo-double for octo-double arrays x and y (eight float64 arrays each, the parts
    normalized, e.g. the output of od_add_dd) and a float a: each element times a, then the sum, 8 at a time on the best
    SIMD backend, bitwise the same on every backend. Returns the eight parts of the result."""
    return _md.od_axpy(a, x0, x1, x2, x3, x4, x5, x6, x7, y0, y1, y2, y3, y4, y5, y6, y7)


__all__ += ["od_solve", "od_solve_mixed", "ODLu", "ODMixedLu", "od_add_dd", "od_axpy"]


def _dd_pair(v, name, ndim):
    """v as the (hi, lo) float64 arrays of a double-double array of ndim dimensions: a tuple (hi, lo) of two arrays as
    they are, or any other array of real numbers as float64 values with lo = 0. Raises ValueError for another number of
    dimensions, which the Rust functions' argument conversion would raise as TypeError."""
    if isinstance(v, tuple):
        if len(v) != 2:
            raise ValueError(f"{name} must be a float64 array or a (hi, lo) tuple of two arrays")
        h, l = _f64(v[0], f"{name}[0]"), _f64(v[1], f"{name}[1]")
    else:
        h = _f64(v, name)
        l = np.zeros_like(h)
    if h.ndim != ndim or l.ndim != ndim:
        raise ValueError(f"{name} must be {ndim}-dimensional, not {h.ndim}-dimensional")
    return h, l


InvResult = namedtuple("InvResult", ["x", "steps", "converged", "correction"])
InvResult.__doc__ = """dd_inv's result: x, the (hi, lo) arrays of A^-1; the refinement steps taken; whether the last correction
was at most 2^-104 of x; and that correction, the largest over the columns of max |dx_ij| / max |x_ij|"""

LstsqResult = namedtuple("LstsqResult", ["x", "resid", "r", "cov", "steps", "converged", "correction"])
LstsqResult.__doc__ = """dd_lstsq's result, each array a (hi, lo) pair: x; the residual b - A x; R of A = Q [R; 0] (upper
triangular, its diagonal of either sign); (A^T A)^-1, or None; the most refinement steps of any solve; whether every
solve converged; and the largest last correction"""

EighResult = namedtuple("EighResult", ["w", "v", "sweeps", "converged"])
EighResult.__doc__ = """dd_eigh's result: w, the (hi, lo) arrays of the eigenvalues, ascending; v, those of the eigenvectors as
columns; the Jacobi sweeps taken; and whether the last sweep rotated nothing"""


def dd_inv(a, max_steps=10, control="none"):
    """A^-1 of a square matrix in double-double, the same bits on every machine. A is a float64 array of shape (n, n)
    or a (hi, lo) tuple of two, each entry the exact sum of its parts. The double-double LU with partial pivoting of
    dd_solve (serial) gives a first X, and each refinement step forms I - A X in quad-double, solves for the correction
    with the LU and adds it to X, kept in quad-double (Moler's iterative refinement). A step multiplies the error by
    about cond(A) 2^-104, where the LU alone errs by about cond(A) 2^-104: X is A^-1 rounded to double-double after
    two or three steps at cond(A) = 10^17, and after about ln 2^-104 / ln(cond(A) 2^-104) steps in general, nine at
    10^28. Refinement stops when a correction is at most 2^-104 of X (converged), when it is more than half the one
    before or not finite, which is then left out, or after max_steps steps (0 for the LU's inverse), converged false
    in the last two cases. The sums run in one fixed order, 8 rows at a time on the best SIMD backend with each lane's bits
    the same on every backend, and on no threads. control: "none", or "resid_dd" (each residual in double-double, a
    breakage for tests' controls). Returns an InvResult (x, steps, converged, correction). Raises ValueError if A is
    not square, is singular (an exactly zero pivot), has an entry that is not finite or has an inverse that overflows.
    A tuple is always a (hi, lo) pair: pass a matrix as a list or an array, not as a tuple of rows."""
    ah, al = _dd_pair(a, "a", 2)
    x, steps, conv, corr = _md.dd_inv(ah, al, int(max_steps), str(control))
    return InvResult(x, steps, conv, corr)


def dd_lstsq(a, b, cov=True, max_steps=10, control="none"):
    """The x minimizing |b - A x|_2 in double-double, for an (m, n) matrix A of rank n (m >= n), the same bits on every
    machine. A and b are float64 arrays or (hi, lo) tuples of two, b of length m. Householder QR in double-double
    (LAPACK's reflectors, serial) gives a first solution, which errs by about cond(A) 2^-104 + cond(A)^2 2^-104 |r| /
    (|A| |x|), and Björck's refinement of the augmented system [I A; A^T 0] [r; x] = [b; 0], its residuals in
    quad-double, multiplies that error by about cond(A) 2^-104 per step, so x and r reach double-double in the steps
    dd_inv takes at the same cond(A). With cov, also (A^T A)^-1, the matrix a standard error needs (s^2 (A^T A)^-1 with s^2 = |r|^2 / (m
    - n)): its column j is the x of the augmented system with b = 0 and A^T r = -e_j, refined the same way. R is
    returned as factored: the R of a matrix within about m n 2^-104 |a_j| of each column a_j of A. The stopping rules and max_steps are those of
    dd_inv. control: "none", or "tau_sign" (every reflector with the wrong sign, a breakage for tests' controls).
    Returns a LstsqResult (x, resid, r, cov, steps, converged, correction). Raises ValueError if A has more columns
    than rows or dependent columns (an exactly zero diagonal entry of R), if b's length is not A's rows, for an
    entry that is not finite or for a result that overflows. A tuple is always a (hi, lo) pair, as for dd_inv."""
    ah, al = _dd_pair(a, "a", 2)
    bh, bl = _dd_pair(b, "b", 1)
    out = _md.dd_lstsq(ah, al, bh, bl, bool(cov), int(max_steps), str(control))
    return LstsqResult(*out)


def dd_eigh(a, max_sweeps=60, control="none"):
    """The eigenvalues and eigenvectors of a symmetric matrix in double-double, the same bits on every machine. A is a
    float64 array of shape (n, n) or a (hi, lo) tuple of two; its lower triangle is read, as numpy's eigh reads it.
    Cyclic Jacobi in double-double (row by row over the pairs p < q, Rutishauser's rotations, Demmel and Veselić's
    threshold |a_pq| <= 2^-104 sqrt(|a_pp a_qq|)) gives the eigenvectors, to about n 2^-104 |A| / gap, and each
    eigenvalue is then the quad-double Rayleigh quotient of its eigenvector, to about |A| (n 2^-104 |A| / gap)^2, so
    that small eigenvalues of an ill-conditioned matrix keep their relative accuracy. The eigenvalues are sorted
    ascending (a stable sort), and each eigenvector's entry of largest magnitude is positive. The sweeps stop at the
    first that rotates nothing (converged) or after max_sweeps. control: "none", or "skip_pair" (the last pair never
    rotated, a breakage for tests' controls). Returns an EighResult (w, v, sweeps, converged); a singular A has its
    eigensystem like any other. Raises ValueError if A is not square, has an entry that is not finite or has a result
    that overflows. A tuple is always a (hi, lo) pair, as for dd_inv."""
    ah, al = _dd_pair(a, "a", 2)
    w, v, sweeps, conv = _md.dd_eigh(ah, al, int(max_sweeps), str(control))
    return EighResult(w, v, sweeps, conv)


__all__ += ["dd_inv", "dd_lstsq", "dd_eigh", "InvResult", "LstsqResult", "EighResult"]


def two_sum(a, b):
    """a + b = s + e exactly (Knuth), elementwise"""
    s = a + b
    bb = s - a
    return s, (a - (s - bb)) + (b - bb)


_SPLIT = 134217729.0  # 2^27 + 1
_BIG = 2.0**996  # above it _SPLIT * a overflows


def _split(a):
    """a = hi + lo exactly, hi with at most 26 significant bits (Dekker), elementwise. Operands above 2^996 are split
    at 2^-28 times their value and scaled back (exact), so that _SPLIT * a cannot overflow; below it the result is
    bitwise that of the plain split."""
    a = np.asarray(a, dtype=np.float64)
    big = np.abs(a) > _BIG
    s = np.where(big, a * 2.0**-28, a)
    t = _SPLIT * s
    hi = t - (t - s)
    lo = s - hi
    if big.any():
        hi = np.where(big, hi * 2.0**28, hi)
        lo = np.where(big, lo * 2.0**28, lo)
    return hi, lo


def two_prod(a, b):
    """a b = p + e exactly (Dekker), elementwise, wherever p and the partial products are finite"""
    p = a * b
    ah, al = _split(a)
    bh, bl = _split(b)
    return p, ((ah * bh - p) + ah * bl + al * bh) + al * bl


def dd_add(ah, al, bh, bl):
    """(ah + al) + (bh + bl) in double-double (the accurate sum: both parts' errors kept), elementwise"""
    s, e = two_sum(ah, bh)
    t, f = two_sum(al, bl)
    e = e + t
    h = s + e
    e = e - (h - s)
    e = e + f
    h2 = h + e
    return h2, e - (h2 - h)


def dd_scale(xh, xl, a):
    """a (xh + xl) in double-double, a an f64 scalar"""
    p, e = two_prod(np.full_like(xh, a), xh)
    e = e + a * xl
    h = p + e
    return h, e - (h - p)


def dd_axpy(a, xh, xl, yh, yl):
    """y + a x in double-double, a an f64 scalar"""
    ph, pl = dd_scale(xh, xl, a)
    return dd_add(yh, yl, ph, pl)


def dd_norm(h, l):
    """max |h + l| (0 for empty arrays)"""
    return float(np.max(np.abs(h + l))) if len(h) else 0.0


def parts_from_mp(v, n):
    """n float64 arrays from a sequence of mpmath numbers (anything else mpmath.mpf takes is converted at the working
    precision first): the greedy expansion, part q of each value the float64 nearest (ties to even) to what parts 0,
    ..., q - 1 leave of it, each remainder formed exactly (mpmath's fsub with exact=True), so that neither the working
    precision nor the value's own number of bits changes a part. Each part is then at most half an ulp of the one
    before, and the value is their sum to within half an ulp of the last part. Where a part is exactly half an ulp of
    an odd one before it, a tie that needs a value with more bits than the parts hold, the two are not a double word
    (hi = RN(hi + lo)); the constructors of the Rust types (QD, OD) renormalize them to the same sum. A part below
    2^-1022 (subnormal) can be rounded twice, and one past the float64 range is infinite. Needs mpmath."""
    import mpmath as mp
    from mpmath.libmp import from_float, to_float

    v = [x if isinstance(x, mp.mpf) else mp.mpf(x) for x in v]
    out = [np.zeros(len(v)) for _ in range(n)]
    for i, r in enumerate(v):
        for q in range(n):
            f = to_float(r._mpf_, rnd="n")
            out[q][i] = f
            if f == 0.0 or not np.isfinite(f):
                break
            r = mp.fsub(r, mp.mp.make_mpf(from_float(f)), exact=True)
    return out


def mp_from_parts(*parts):
    """the exact sums of equally long part arrays (two, four, eight or any number), entry by entry, as a list of mpmath
    numbers carrying every bit of the sum whatever the working precision (mpmath's fadd with exact=True); the inverse
    of parts_from_mp. Needs mpmath."""
    import mpmath as mp
    from mpmath.libmp import from_float

    P = [np.asarray(p, dtype=np.float64).ravel() for p in parts]
    if any(len(p) != len(P[0]) for p in P):
        raise ValueError("the part arrays must have the same length")
    out = []
    for i in range(len(P[0]) if P else 0):
        s = mp.mpf(0)
        for p in P:
            s = mp.fadd(s, mp.mp.make_mpf(from_float(float(p[i]))), exact=True)
        out.append(s)
    return out


def dd_from_mp(v):
    """(hi, lo) arrays from a sequence of mpmath numbers: hi the nearest f64, lo the nearest f64 to the rest, formed
    exactly (parts_from_mp(v, 2))"""
    hi, lo = parts_from_mp(v, 2)
    return hi, lo


def qd_from_mp(v):
    """the four part arrays of a quad-double array from a sequence of mpmath numbers (parts_from_mp(v, 4))"""
    return tuple(parts_from_mp(v, 4))


def od_from_mp(v):
    """the eight part arrays of an octo-double array from a sequence of mpmath numbers (parts_from_mp(v, 8))"""
    return tuple(parts_from_mp(v, 8))


__all__ += ["qd_from_mp", "od_from_mp", "parts_from_mp", "mp_from_parts"]


def dd_dot(xh, xl, yh, yl, fast=False):
    """sum_i (xh + xl)_i (yh + yl)_i in double-double, as (hi, lo) floats: the Rust dot product (8 lanes at a time on
    the best SIMD backend, bitwise the same on every backend), barring underflow and overflow. By default every
    product's parts are kept and the sum, to within about 2^-142 sum |x_i y_i| for normalized pairs, is rounded once to
    double-double: hi the float nearest it, lo the float nearest the rest. With fast=True, in about 40% of the time,
    random terms err by at most about (min(n, 64) / 8 + 13 + n^3 2^-71 / 3) 2^-106 of sum |x_i y_i|, the last term below
    1 up to n = 2^24. Chosen terms err by more, such as 31 2^-106 for 64 terms: dd_dot_bound gives a proved bound. Any
    sequences of numbers of one length."""
    return _md.dd_dot(xh, xl, yh, yl, fast)



def dd_dot_bound(n, fast=False):
    """A proved bound on dd_dot's error: a float c, rounded up, with |computed - exact| <= c sum |x_i y_i| for n terms,
    x_i y_i the exact products of the values hi + lo. It holds barring underflow and overflow, for terms whose parts
    meet |lo| <= 2^-53 |hi|, which every normalized pair does and every result of dd_dot, dd_matvec and dd_matmul. If
    you form the sum of the sizes in floating point, round it up.

    By default c is 2^-106 (1 + 2^-37), for n up to 2^24. With fast=True it is 6, 9, 15, 27, 35, 48 and 86 times 2^-106 at
    1, 2, 4, 8, 16, 32 and 64 terms, and at most 88 times up to 2^24. Raises ValueError where no bound is proved. The
    proofs are checked by Lean 4: paper/lean/ExpansionBounds in the repository, FastDotBound.lean (fastDot_53_gen) for
    fast, ExactDotBound.lean (exactDot_53, exactRow_53) for the default, and OzakiDDRound.lean (ozaki_dd) for the
    default matrix products by Ozaki scheme II. That last one takes the scaled entries and their residues as hypotheses,
    which theorems of OzakiDD.lean give: no single theorem runs from the matrices to the result."""
    return _md.dd_dot_bound(n, fast)


def dd_matvec_bound(m, fast=False):
    """The bound of dd_dot_bound for each entry of dd_matvec, A with m columns: for m up to 2^21 by default and up to
    2^24 with fast=True"""
    return _md.dd_matvec_bound(m, fast)


def dd_matmul_bound(n, m, k, fast=False):
    """The bound of dd_dot_bound for each entry of dd_matmul, A (n, m) by B (m, k): |C - A B| <= c (|A| |B|) entry by
    entry, with the limits of dd_matvec_bound on m."""
    return _md.dd_matmul_bound(n, m, k, fast)


__all__ += ["dd_dot_bound", "dd_matvec_bound", "dd_matmul_bound"]


def _dd_div(a, b):
    """a / b for double-double scalars a = (hi, lo), b = (hi, lo): the f64 quotient q, then (a - q b) / b, to about
    2^-104 relative"""
    q = a[0] / b[0]
    p, e = two_prod(np.float64(q), np.float64(b[0]))
    r = (((a[0] - p) - e) + a[1]) - q * b[1]
    q2 = r / b[0]
    h = q + q2
    return float(h), float(q2 - (h - q))


def _norm2(v):
    """|v|_2 by numpy's norm, rescaled by max |v| where that underflows to zero or overflows (its sum of squares is
    not scaled); elsewhere numpy's value, bit for bit"""
    n = float(np.linalg.norm(v))
    if n == 0.0 or n == np.inf:
        m = float(np.max(np.abs(v))) if len(v) else 0.0
        if 0.0 < m < np.inf:
            return m * float(np.linalg.norm(v / m))
    return n


def gcr(apply, precond, bh, bl, max_products=30, step_tol=1e-28, confirm=1, ref=None, verbose=False, coef="dd",
        nu=0.9):
    """x with A x = b, b = bh + bl in double-double: GMRES on A M^-1 (right preconditioning; Saad and Schultz, SIAM J.
    Sci. Stat. Comput. 7 (1986) 856, doi:10.1137/0907058) in its GCR form (Eisenstat, Elman and Schultz, SIAM J.
    Numer. Anal. 20 (1983) 345, doi:10.1137/0720023). apply(uh, ul) returns A u in double-double as (hi, lo) (the
    products must be exact to double-double for the result to be); precond(rh, rl) returns M^-1 r as (hi, lo), M an
    approximation of A such as its f64 LU. Each iteration takes a direction u, forms w = A u (one product),
    orthogonalizes w against the earlier w's (twice), applying the same coefficients to u, and updates x += c u,
    r -= c w with c = w.r. The u, w, x and r are double-double and updated with the same coefficients, so r stays the
    residual b - A x to double-double rounding without recomputing it.
    The direction is the preconditioned residual u = M^-1 r while the last iteration reduced |r| by the factor nu, and
    otherwise u = M^-1 w for the last w, the next Krylov vector of A M^-1 (the adaptive choice of Jiranek and
    Rozloznik, Numer. Algorithms 53 (2010) 93, doi:10.1007/s11075-009-9311-2). The residual alone breaks down where
    GMRES stagnates: there c = 0, r does not change, and its next direction's image lies in the span of the earlier w's.
    The Krylov vector extends the span there, so in exact arithmetic the iterates are GMRES's. nu = inf gives the
    residual directions only.
    coef: the coefficients c and the orthogonalization's in double-double ("dd", the default: c = (w.r) / (w.w) and beta
    = (W.w) / (W.W), the dot products by dd_dot with fast=True and the quotients in double-double, each coefficient
    applied as two f64 updates), or in f64 from the vectors rounded to f64 with |w| = 1 assumed ("f64", fewer
    operations). w is scaled by the f64 1 / |w|, so w.w = 1 only to about 2^-53, and with f64 coefficients each update
    leaves a component of about 2^-53 |r| along its direction in r, which the later directions, orthogonal to it, never
    remove: x then stalls near f64 accuracy relative to b, which a Newton step tolerates and a double-double solve does
    not.
    Stopping is on the change of x, not on the residual (an error along a weak direction of A barely shows in the
    residual): the loop ends after `confirm` iterations in a row with |c u| <= step_tol |x|, each of which reduced |r|
    by the factor nu, or left it at most max(step_tol, n u) |b| with a nonzero step, u the unit roundoff of the
    coefficients (2^-104 with "dd", 2^-52 with "f64"). An iteration in which GMRES stagnates leaves x unchanged without
    having converged, while r at its rounding floor stops falling once x has; an exactly zero step is stagnation even
    below the floor. The loop also ends, converged, when r is exactly zero, and, not converged, after max_products
    products or when a direction's image vanishes. The first iteration's u is M^-1 b, the plain preconditioned solve.
    The default step_tol asks for x to double-double accuracy; inside a Newton iteration, whose steps need far less, a
    step_tol of 1e-10 saves products.
    ref (optional, a double-double vector): the exact solution, for checks: info["errors"] gets |x - ref| / |ref|
    after each iteration.
    Returns (xh, xl, info): info = dict(products, changes, converged, t_prod, t_solve, errors)."""
    if coef not in ("dd", "f64"):
        raise ValueError(f"coef must be 'dd' or 'f64', not {coef!r}")

    def dot(ah, al, bh_, bl_, a64, aa):
        """(a.b) / aa in double-double, aa = a.a (dd), or a64.b in f64"""
        if coef == "dd":
            return _dd_div(dd_dot(ah, al, bh_, bl_, fast=True), aa)
        return float(a64 @ (bh_ + bl_)), 0.0

    def axpy(c, xh_, xl_, yh_, yl_):
        yh_, yl_ = dd_axpy(c[0], xh_, xl_, yh_, yl_)
        return dd_axpy(c[1], xh_, xl_, yh_, yl_) if c[1] != 0.0 else (yh_, yl_)

    n = len(bh)
    xh, xl = np.zeros(n), np.zeros(n)
    rh, rl = np.asarray(bh, dtype=float).copy(), np.asarray(bl, dtype=float).copy()
    U, W, W64, WW = [], [], [], []
    info = {"products": 0, "changes": [], "converged": False, "t_prod": 0.0, "t_solve": 0.0}
    if ref is not None:
        info["errors"] = []
        refv = np.asarray(ref[0]) + np.asarray(ref[1])
    # the residual reached with step_tol, or at most the coefficients' rounding floor, n times their unit roundoff
    rn = _norm2(rh + rl)
    floor = rn * max(step_tol, n * (2.0 ** -104 if coef == "dd" else 2.0 ** -52))
    # whether the last iteration reduced |r| by the factor nu; the first takes the residual
    fell = True
    run = 0
    while True:
        if not (rh.any() or rl.any()):
            info["converged"] = True
            break
        if rn != rn or info["products"] >= max_products:
            break
        sh, sl = (rh, rl) if fell or not W else W[-1]
        t = time.time()
        uh, ul = (np.asarray(a) for a in precond(np.ascontiguousarray(sh), np.ascontiguousarray(sl)))
        info["t_solve"] += time.time() - t
        t = time.time()
        wh, wl = (np.asarray(a) for a in apply(uh, ul))
        info["t_prod"] += time.time() - t
        info["products"] += 1
        for _ in range(2):
            for (Uh, Ul), (Wh, Wl), w64, ww in zip(U, W, W64, WW):
                beta = dot(Wh, Wl, wh, wl, w64, ww)
                nb = (-beta[0], -beta[1])
                wh, wl = axpy(nb, Wh, Wl, wh, wl)
                uh, ul = axpy(nb, Uh, Ul, uh, ul)
        nw = _norm2(wh + wl)
        # a vanished image with r nonzero: not converged
        if not nw > 0:
            break
        wh, wl = dd_scale(wh, wl, 1.0 / nw)
        uh, ul = dd_scale(uh, ul, 1.0 / nw)
        w64 = wh + wl
        ww = dd_dot(wh, wl, wh, wl, fast=True) if coef == "dd" else None
        c = dot(wh, wl, rh, rl, w64, ww)
        xh, xl = axpy(c, uh, ul, xh, xl)
        rh, rl = axpy((-c[0], -c[1]), wh, wl, rh, rl)
        rn1 = _norm2(rh + rl)
        fell = rn1 <= nu * rn
        # at its rounding floor r stops falling without stagnating, but its steps still move x; a zero step is
        # stagnation at any residual, since an error along a weak direction of A barely shows in r
        counts = fell or (rn1 <= floor and c[0] != 0.0)
        rn = rn1
        U.append((uh, ul))
        W.append((wh, wl))
        W64.append(w64)
        WW.append(ww)
        ch = abs(c[0]) * _norm2(uh + ul) / max(_norm2(xh + xl), 1e-300)
        info["changes"].append(ch)
        if ref is not None:
            info["errors"].append(float(np.linalg.norm((xh - ref[0]) + (xl - ref[1])) / np.linalg.norm(refv)))
        if verbose:
            err = f", error {info['errors'][-1]:.1e}" if ref is not None else ""
            print(f"    gcr {len(U)}: change {ch:.1e}{err}", flush=True)
        run = run + 1 if (len(U) > 1 and counts and ch <= step_tol) else 0
        if run >= confirm:
            info["converged"] = True
            break
    return xh, xl, info


from ._dd_array import DDArray  # noqa: E402 (it imports the functions above)

__all__ += ["DDArray"]
