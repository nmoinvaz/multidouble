"""Tests of HessenbergCLu, the LU of a complex double-double block upper Hessenberg matrix with dense borders,
against numpy's dense routines on well conditioned matrices, with the same checks on the two breakages of the
elimination, which must fail them."""
import numpy as np
import pytest

import multidouble as md

SHAPES = [(6, 2, 1), (6, 7, 0), (6, 7, 1), (10, 12, 1), (8, 30, 0), (3, 4, 2)]


def matrix(nb, nblocks, border, seed=11):
    """a complex T of the structure, each block's first diagonal entry tiny so that the elimination needs swaps"""
    rng = np.random.default_rng(seed)
    m, n = nb * nblocks, nb * nblocks + border
    t = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    for b in range(nblocks):
        t[(b + 2) * nb:m, b * nb:(b + 1) * nb] = 0
    t[np.arange(0, m, nb), np.arange(0, m, nb)] *= 1e-25
    return t


def rows_of(t, nb, nblocks, border):
    def rows(g):
        first = max(g - 1, 0) * nb if g < nblocks else 0
        start, count = g * nb, nb if g < nblocks else border
        a = t[start:start + count, first:]
        zero = np.zeros(a.shape)
        return np.ascontiguousarray(a.real), zero, np.ascontiguousarray(a.imag), zero

    return rows


def errors(t, nb, nblocks, border, control="none"):
    """the relative errors of the determinant, a solve and a transposed solve"""
    lu = md.HessenbergCLu(rows_of(t, nb, nblocks, border), nb, nblocks, border, control=control)
    n = len(t)
    assert lu.n == n
    la, arg = lu.logdet()
    sign, ref = np.linalg.slogdet(t)
    assert np.isfinite(sign) and np.isfinite(ref)
    out = [abs(np.exp(la - ref + 1j * arg) - sign)]
    rng = np.random.default_rng(7)
    x = rng.normal(size=n) + 1j * rng.normal(size=n)
    for transpose, a in ((False, t), (True, t.T)):
        b = a @ x
        zero = np.zeros(n)
        xrh, _, xih, _ = lu.solve(b.real, zero, b.imag, zero, transpose=transpose)
        out.append(np.linalg.norm(xrh + 1j * xih - x) / np.linalg.norm(x))
    return out


@pytest.mark.parametrize("nb, nblocks, border", SHAPES)
def test_hessenberg_matches_numpy(nb, nblocks, border):
    assert all(e < 1e-9 for e in errors(matrix(nb, nblocks, border), nb, nblocks, border))


@pytest.mark.parametrize("control", ["skip_update", "no_pivot"])
@pytest.mark.parametrize("nb, nblocks, border", SHAPES)
def test_hessenberg_controls_fail(control, nb, nblocks, border):
    assert all(not e < 1e-9 for e in errors(matrix(nb, nblocks, border), nb, nblocks, border, control))


def test_hessenberg_errors():
    t = matrix(3, 2, 1)
    with pytest.raises(ValueError, match="shape"):
        md.HessenbergCLu(rows_of(t, 3, 2, 1), 3, 3, 1)
    with pytest.raises(ValueError, match="unknown control"):
        md.HessenbergCLu(rows_of(t, 3, 2, 1), 3, 2, 1, control="nothing")
    with pytest.raises(ValueError, match="pivot"):
        md.HessenbergCLu(rows_of(0 * t, 3, 2, 1), 3, 2, 1)
    with pytest.raises(KeyError, match="gone"):
        def rows(g):
            raise KeyError("gone")

        md.HessenbergCLu(rows, 3, 2, 1)
    lu = md.HessenbergCLu(rows_of(t, 3, 2, 1), 3, 2, 1, keep=False)
    zero = np.zeros(lu.n)
    with pytest.raises(ValueError, match="keep"):
        lu.solve(zero, zero, zero, zero)
