"""`clu_pivots` of one pivot from first principles, to check the baseline's `linalg.clu_one_pivot` hash.

For each complex value z = x + i y of examples/fingerprint.rs's `clu_one_pivot_item` (the same splitmix64 inputs), the
six numbers `clu_pivots` returns for the 1 x 1 matrix are formed from mpmath at 400 bits, each rounded once to nearest
f64: the modulus m = |z| (its parts are the sums x + 0 and y + y_lo of the two f64 parts), ln m of the f64 m, and the
phase atan2(y, x) with the values of the C standard for a zero part (x or y of +-0 gives +-0, +-pi/2 or +-pi, by y's
sign). They are (ln m, arg z reduced to (-pi, pi], m, m, ln m, arg z), the reduced phase being the sum of the phases
from a zero start taken modulo 2 pi as `clu_logdet` takes it. Their SHA-256 over the words' little-endian bytes must be
the baseline's. Exits 1 if it is not. --selftest puts one phase one ulp off and requires that the hash differ.

usage: python3 scripts/clu_one_pivot.py [--selftest]   (needs mpmath)
"""
import hashlib
import json
import math
import struct
import sys
from pathlib import Path

import mpmath
from mpmath.libmp import round_nearest, to_float

ROOT = Path(__file__).resolve().parent.parent
mpmath.mp.prec = 400
MASK = (1 << 64) - 1


class Rng:
    """splitmix64 as examples/fingerprint.rs's `Rng`"""

    def __init__(self, seed):
        self.s = seed

    def next_u64(self):
        self.s = (self.s + 0x9E3779B97F4A7C15) & MASK
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        return z ^ (z >> 31)

    def sym(self):
        return float(self.next_u64() >> 11) * 2.0**-52 - 1.0


def values():
    """the (x, y, y_lo) of `clu_one_pivot_item`, in its order"""
    r = Rng(11)
    zs = [
        (1.0, 0.0, 0.0),
        (-1.0, 0.0, 0.0),
        (-1.0, -0.0, 0.0),
        (-1.0, 0.0, -0.0),
        (-1.0, -0.0, -0.0),
        (0.0, 1.0, 0.0),
        (-0.0, -1.0, 0.0),
        (3.0, 4.0, 0.0),
        (5.0, 12.0, 0.0),
        (-8.0, 15.0, 0.0),
        (7.0, -24.0, 0.0),
        (1.7976931348623157e308 / 2.0, 1.7976931348623157e308 / 4.0, 0.0),
        (2.0**-1022, 0.0, 0.0),
    ]
    for _ in range(1500):
        e = r.next_u64() % 121 - 60
        f = r.next_u64() % 121 - 60
        a = (1.0 + abs(r.sym())) * 2.0**e * math.copysign(1.0, r.sym())
        b = (1.0 + abs(r.sym())) * 2.0**f * math.copysign(1.0, r.sym())
        zs.append((a, b, 0.0))
    for _ in range(300):
        m = 1.0 + (float(r.next_u64() >> 40) - 2.0**23) * 2.0**-52
        t = r.sym()
        d = 1.0 + t * t
        zs.append(((1.0 - t * t) / d * m, 2.0 * t / d * m, 0.0))
    return zs


def rn(x):
    """an mpf rounded once to nearest even f64"""
    return to_float(x._mpf_, rnd=round_nearest)


def reduced(a):
    """a modulo 2 pi in (-pi, pi], in f64 as `clu_logdet` forms it (Rust's rem_euclid, then one subtraction)"""
    r = math.fmod(a, 2.0 * math.pi)
    if r < 0.0:
        r += 2.0 * math.pi
    return r - 2.0 * math.pi if r > math.pi else r


def one(x, y, yl):
    re, im = x + 0.0, y + yl
    m = rn(mpmath.sqrt(mpmath.mpf(re) ** 2 + mpmath.mpf(im) ** 2))
    ln = rn(mpmath.log(mpmath.mpf(m)))
    if im == 0.0:
        arg = math.copysign(rn(mpmath.pi), im) if math.copysign(1.0, re) < 0 else im
    elif re == 0.0:
        arg = math.copysign(rn(mpmath.pi / 2), im)
    else:
        arg = rn(mpmath.atan2(mpmath.mpf(im), mpmath.mpf(re)))
    return [0.0 + ln, reduced(0.0 + arg), m, m, ln, arg]


def bits(v):
    return struct.unpack(">Q", struct.pack(">d", v))[0]


def digest(planted=False):
    words = [bits(v) for z in values() for v in one(*z)]
    if planted:
        words[1] += 1
    return hashlib.sha256(b"".join(w.to_bytes(8, "little") for w in words)).hexdigest()


def main():
    base = json.loads((ROOT / "tests" / "data" / "bitid_baseline.json").read_text())["items"]["linalg.clu_one_pivot"]
    ok = True
    for planted in [False, True] if "--selftest" in sys.argv else [False]:
        h = digest(planted)
        print(f"{'planted' if planted else 'values '}: sha256 {h[:16]} {'==' if h == base else '!='} baseline {base[:16]}")
        ok &= (h != base) if planted else (h == base)
    sys.exit(0 if ok else 1)


main()
