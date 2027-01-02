"""The array type DDArray, over the package's functions of (hi, lo) pairs."""

import math
import numbers

import numpy as np

import multidouble as md


def _exact(v, name):
    """v as a float64 array of the same values: a type or an integer that float64 would round is refused"""
    if isinstance(v, np.ma.MaskedArray):
        raise TypeError(f"{name} must not be a masked array")
    a = np.asarray(v)
    if a.dtype.kind in "iu":
        ends = [int(a.max()), int(a.min())] if a.size else []
    elif isinstance(v, (list, tuple)):
        # numpy has rounded the integers of a list that holds a float too
        ends = [int(x) for x in np.asarray(v, dtype=object).flat if isinstance(x, numbers.Integral)]
    else:
        ends = []
    if any(abs(x) > 2**53 for x in ends):
        raise TypeError(f"{name} has integers beyond 2**53, which float64 rounds: give their hi and lo parts")
    if a.dtype.kind not in "biuf" or a.dtype.itemsize > 8:
        raise TypeError(f"{name} must be float64 numbers or integers, not {a.dtype} (dd_from_mp splits mpmath numbers)")
    return a.astype(np.float64, copy=False)


def _normalized(hi, lo):
    """the same sums with hi the float nearest each, and lo zero beside an infinite hi"""
    if np.array_equal(hi + lo, hi) and np.isfinite(hi).all():
        return hi, lo
    with np.errstate(invalid="ignore", over="ignore"):
        s, e = md.two_sum(hi, lo)
    return np.where(np.isfinite(hi), s, hi + lo), np.where(np.isfinite(s), e, 0.0)


def _refuse(name):
    return TypeError(
        f"numpy's {name} has no double-double version and would drop the lo part: work on .hi and .lo, or round with "
        "to_float64()"
    )


class DDArray:
    """An array of double-double numbers of any shape, each the exact sum of an entry of ``hi`` and one of ``lo``, two
    float64 arrays with hi the float nearest the sum.

    DDArray(x) holds x exactly, and DDArray(hi, lo) the exact sums hi + lo. ``+``, ``-``, ``*`` and ``/`` work
    elementwise with another DDArray, a float64 array or a number, and broadcast as numpy does. ``@`` is ``dd_matmul``,
    ``dd_matvec`` or ``dd_dot`` in their default mode, each sum rounded once to double-double; ``matmul`` with
    fast=True takes their faster one. Comparisons are elementwise. Nothing rounds to float64 but ``to_float64`` and
    ``float``: a numpy function called on a DDArray, and numpy's conversion of one, raise TypeError, as does an operand
    with digits that float64 does not hold. Arrays are not changed in place, and slices share memory with their
    array."""

    __slots__ = ("hi", "lo")
    # numpy's operators leave an operation with a DDArray to it, and its functions refuse one
    __array_ufunc__ = None
    __hash__ = None

    def __init__(self, hi, lo=None):
        if isinstance(hi, DDArray):
            if lo is not None:
                raise TypeError("DDArray takes another DDArray alone")
            hi, lo = hi.hi, hi.lo
        else:
            hi = _exact(hi, "hi")
            if lo is None:
                lo = np.zeros_like(hi)
            else:
                lo = _exact(lo, "lo")
                if lo.shape != hi.shape:
                    raise ValueError(f"hi and lo must have one shape, not {hi.shape} and {lo.shape}")
                hi, lo = _normalized(hi, lo)
        self.hi, self.lo = np.asarray(hi), np.asarray(lo)

    @classmethod
    def _of(cls, hi, lo):
        """parts that are normalized already"""
        self = cls.__new__(cls)
        self.hi, self.lo = np.asarray(hi), np.asarray(lo)
        return self

    @classmethod
    def eye(cls, n):
        """the identity matrix of order n"""
        return cls(np.eye(n))

    def __array__(self, *args, **kwargs):
        raise _refuse("conversion to an array")

    def __array_function__(self, func, types, args, kwargs):
        raise _refuse(getattr(func, "__name__", "function"))

    def to_float64(self):
        """the nearest float64 array, a copy"""
        return self.hi.copy()

    def __float__(self):
        if self.size != 1:
            raise TypeError("only a DDArray of one number converts to a float")
        return float(self.hi.item())

    shape = property(lambda self: self.hi.shape)
    ndim = property(lambda self: self.hi.ndim)
    size = property(lambda self: self.hi.size)
    T = property(lambda self: DDArray._of(self.hi.T, self.lo.T))

    def reshape(self, *shape):
        return DDArray._of(self.hi.reshape(*shape), self.lo.reshape(*shape))

    def copy(self):
        return DDArray._of(self.hi.copy(), self.lo.copy())

    def __len__(self):
        return len(self.hi)

    def __getitem__(self, i):
        return DDArray._of(self.hi[i], self.lo[i])

    def __iter__(self):
        return (self[i] for i in range(len(self)))

    def __repr__(self):
        return f"DDArray(hi={self.hi!r}, lo={self.lo!r})"

    @staticmethod
    def _operand(v):
        """v as a DDArray, or None where its own type should handle the operation"""
        if isinstance(v, DDArray):
            return v
        if isinstance(v, (numbers.Real, np.ndarray, np.generic, list, tuple)):
            return DDArray(v)
        return None

    def _with(self, other, swap):
        """both operands, broadcast to one shape"""
        other = DDArray._operand(other)
        if other is None:
            return None
        a, b = (other, self) if swap else (self, other)
        return np.broadcast_arrays(a.hi, a.lo, b.hi, b.lo)

    def _op(self, f, other, swap=False):
        parts = self._with(other, swap)
        if parts is None:
            return NotImplemented
        shape = parts[0].shape
        hi, lo = f(*(np.ravel(p) for p in parts))
        return DDArray._of(hi.reshape(shape), lo.reshape(shape))

    def __add__(self, other):
        return self._op(md.add, other)

    def __radd__(self, other):
        return self._op(md.add, other, True)

    def __sub__(self, other):
        return self._op(md.sub, other)

    def __rsub__(self, other):
        return self._op(md.sub, other, True)

    def __mul__(self, other):
        return self._op(md.mul, other)

    def __rmul__(self, other):
        return self._op(md.mul, other, True)

    def __truediv__(self, other):
        return self._op(md.div, other)

    def __rtruediv__(self, other):
        return self._op(md.div, other, True)

    def __neg__(self):
        return DDArray._of(-self.hi, -self.lo)

    def __pos__(self):
        return self

    def __abs__(self):
        s = np.copysign(1.0, self.hi)
        return DDArray._of(s * self.hi, s * self.lo)

    def _function(self, name):
        hi, lo = md._md.dd_function(name, np.ravel(self.hi), np.ravel(self.lo))
        return DDArray._of(hi.reshape(self.shape), lo.reshape(self.shape))

    # The bounds below are proved, the package's README says by what. They hold for normalized numbers, as a DDArray's.

    def exp(self):
        """e^x elementwise, within 5.465 2^-106 e^x + 2^-1073. Below x = -672 the second term is the larger one, as the
        low part falls below float64's range: at x = -700 only about 63 bits are left. Inf where the result passes
        float64's largest number (x above 709.78), and 0 below -745.2."""
        return self._function("exp")

    def log(self):
        """the natural logarithm elementwise, within 15.351 2^-106 |log x| + 2^-1071 for every positive finite x; -inf
        for 0 and NaN for a negative number"""
        return self._function("log")

    def sin(self):
        """the sine elementwise, within 7.85 2^-106 |sin x| + 2^-1163 for |hi| <= 2^52, also next to the multiples of
        pi, barring underflow inside; NaN beyond 2^52 and for an infinity"""
        return self._function("sin")

    def cos(self):
        """the cosine elementwise, within 7.85 2^-106 |cos x| + 2^-1163 for |hi| <= 2^52, as ``sin``"""
        return self._function("cos")

    def sinh(self):
        """the hyperbolic sine elementwise, within 9.83 2^-106 |sinh x|, also near 0, and odd bit for bit; infinite where
        the result passes float64's largest number (|x| above 710.47)"""
        return self._function("sinh")

    def cosh(self):
        """the hyperbolic cosine elementwise, within 8.96 2^-106 cosh x, and even bit for bit; inf where the result
        passes float64's largest number (|x| above 710.47)"""
        return self._function("cosh")

    def _order(self, other, low, equal):
        """elementwise: whether self is below other by `low`, or equal to it where `equal`. The parts are normalized, so
        the hi parts decide unless they are equal."""
        parts = self._with(other, False)
        if parts is None:
            return NotImplemented
        ah, al, bh, bl = parts
        return low(ah, bh) | (ah == bh) & (low(al, bl) | equal & (al == bl))

    def __lt__(self, other):
        return self._order(other, np.less, False)

    def __le__(self, other):
        return self._order(other, np.less, True)

    def __gt__(self, other):
        return self._order(other, np.greater, False)

    def __ge__(self, other):
        return self._order(other, np.greater, True)

    def __eq__(self, other):
        parts = self._with(other, False)
        return NotImplemented if parts is None else (parts[0] == parts[2]) & (parts[1] == parts[3])

    def __ne__(self, other):
        equal = self.__eq__(other)
        return equal if equal is NotImplemented else ~equal

    def __bool__(self):
        if self.size != 1:
            raise ValueError("the truth of a DDArray of more than one number is ambiguous")
        return bool(self.hi.item())

    def matmul(self, other, fast=False):
        """self @ other, by default with each sum rounded once to double-double, and with fast=True by the faster sums
        of ``dd_dot``. Both have one or two dimensions."""
        b = DDArray._operand(other)
        if b is None:
            raise TypeError(f"cannot multiply a DDArray by {type(other).__name__}")
        if self.ndim not in (1, 2) or b.ndim not in (1, 2):
            raise ValueError("a matrix product takes arrays of one or two dimensions")
        if self.shape[-1] != b.shape[0]:
            raise ValueError(f"shapes {self.shape} and {b.shape} do not fit a matrix product")
        if self.ndim == 1:
            if b.ndim == 1:
                return DDArray(*md.dd_dot(self.hi, self.lo, b.hi, b.lo, fast))
            return b.T.matmul(self, fast)
        f = md.dd_matvec if b.ndim == 1 else md.dd_matmul
        return DDArray(*f(self.hi, self.lo, b.hi, b.lo, fast))

    def __matmul__(self, other):
        return NotImplemented if DDArray._operand(other) is None else self.matmul(other)

    def __rmatmul__(self, other):
        a = DDArray._operand(other)
        return NotImplemented if a is None else a.matmul(self)

    def sum(self, axis=None):
        """the sum of all entries, or along one axis, each rounded once to double-double"""
        a = self.reshape(-1) if axis is None else DDArray._of(np.moveaxis(self.hi, axis, -1), np.moveaxis(self.lo, axis, -1))
        rows = a.reshape(math.prod(a.shape[:-1]), a.shape[-1])
        return (rows @ np.ones(a.shape[-1])).reshape(a.shape[:-1])

    def _running(self, op, axis):
        a = self.reshape(-1) if axis is None else self
        axis = 0 if axis is None else axis
        hi, lo = (np.moveaxis(p, axis, 0) for p in (a.hi, a.lo))
        rows = (hi.shape[0], math.prod(hi.shape[1:]))
        out = md._md.dd_accumulate(op, *(md._f64(p, "a").reshape(rows) for p in (hi, lo)))
        return DDArray._of(*(np.moveaxis(p.reshape(hi.shape), 0, axis) for p in out))

    def cumsum(self, axis=None):
        """the running sums along an axis, or of all entries in order: each the one before ``+`` the next entry, bit for
        bit, so that the roundings of the steps add up. ``sum`` rounds once."""
        return self._running(0, axis)

    def cumprod(self, axis=None):
        """the running products along an axis, or of all entries in order, each the one before ``*`` the next entry"""
        return self._running(1, axis)

    def cummax(self, axis=None):
        """the running maxima along an axis, or of all entries in order, NaN from the first NaN on"""
        return self._running(2, axis)

    @staticmethod
    def maximum(a, b):
        """elementwise the larger of two DDArrays, float64 arrays or numbers, which broadcast; NaN where either is"""
        a, b = DDArray(a), DDArray(b)
        ah, al, bh, bl = np.broadcast_arrays(a.hi, a.lo, b.hi, b.lo)
        first = np.isnan(ah) | (ah > bh) | (ah == bh) & (al >= bl)
        return DDArray._of(np.where(first, ah, bh), np.where(first, al, bl))

    @staticmethod
    def concatenate(arrays, axis=0):
        """the arrays joined along an axis, DDArrays and float64 arrays alike"""
        arrays = [DDArray(a) for a in arrays]
        return DDArray._of(*(np.concatenate([getattr(a, p) for a in arrays], axis) for p in ("hi", "lo")))

    def solve(self, b):
        """x with self x = b for a square matrix and a vector b, by ``dd_solve``: refined, and so x rounded to
        double-double while the condition number times 2^-104 stays well below one. ``DDLu`` takes several b."""
        b = DDArray(b)
        return DDArray(*md.dd_solve(self.hi, self.lo, b.hi, b.lo))
