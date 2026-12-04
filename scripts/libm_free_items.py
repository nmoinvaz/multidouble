"""The fingerprint's `real.f64_exp_ln` and `dd.pow2_near` from first principles, to check the baseline's hashes.

For the inputs of examples/fingerprint.rs's `real_f64_inputs` and `pow2_near_inputs` (the same splitmix64 numbers),
e^x and ln y are formed by mpmath at 400 bits and rounded once to nearest f64, a subnormal by one rounding to the grid
of 2^-1074, and the nearest power of two to x in the logarithm is 2^round(log2 x), which no f64 x makes a tie. The
crate forms them without libm, as `DD::exp` and `DD::ln` rounded once and from x's bits, so each hash must be the
baseline's: every value correctly rounded or exact. Exits 1 if one is not. --selftest puts one value one ulp off in
each item and requires that its hash differ.

usage: python3 scripts/libm_free_items.py [--selftest]   (needs mpmath)
"""
import hashlib
import json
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


def from_bits(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


def bits(v):
    return struct.unpack("<Q", struct.pack("<d", v))[0]


def any_positive(r):
    while True:
        b = r.next_u64() >> 1
        if b != 0 and b >> 52 != 0x7FF:
            return from_bits(b)


def real_f64_inputs():
    r = Rng(9)
    xs = [0.0, -0.0, 1.0, -1.0, 0.5, 709.78, -708.0, -745.0, 1e-300, -1e-300]
    xs += [r.sym() * 709.0 for _ in range(1500)]
    for _ in range(300):
        s = r.sym()
        xs.append(s * 2.0 ** -(r.next_u64() % 61))
    xs += [-708.0 - 37.0 * (r.sym() + 1.0) / 2.0 for _ in range(300)]
    ys = [1.0, 2.0, 0.5, 10.0, 2.718281828459045, 2.0**-1022, 1.7976931348623157e308, 5e-324]
    ys += [any_positive(r) for _ in range(1500)]
    ys += [1.0 + (float(r.next_u64() >> 40) - 2.0**23) * 2.0**-52 for _ in range(300)]
    return xs, ys


def pow2_near_inputs():
    r = Rng(10)
    s2 = bits(2.0**0.5)
    assert s2 == 0x3FF6A09E667F3BCD
    xs = [from_bits(b) * 2.0 ** (50 * e) for e in range(-20, 21) for b in range(s2 - 4, s2 + 5)]
    for _ in range(1000):
        s = 1.0 + abs(r.sym())
        xs.append(s * 2.0 ** (r.next_u64() % 2001 - 1000))
    return xs


def rn(v):
    """an mpf rounded once to nearest even f64, a subnormal to the grid of 2^-1074 (to_float would round it twice)"""
    if v != 0 and abs(v) < mpmath.mpf(2) ** -1022:
        return float(mpmath.nint(v * mpmath.mpf(2) ** 1074)) * 2.0**-1074
    return to_float(v._mpf_, rnd=round_nearest)


def real_words():
    xs, ys = real_f64_inputs()
    return [bits(rn(mpmath.exp(mpmath.mpf(x)))) for x in xs] + [bits(rn(mpmath.log(mpmath.mpf(y)))) for y in ys]


def pow2_near_words():
    return [bits(2.0 ** int(mpmath.nint(mpmath.log(mpmath.mpf(x), 2)))) for x in pow2_near_inputs()]


def digest(words, planted=False):
    if planted:
        words = [words[0] + 1] + words[1:]
    return hashlib.sha256(b"".join(w.to_bytes(8, "little") for w in words)).hexdigest()


def main():
    base = json.loads((ROOT / "tests" / "data" / "bitid_baseline.json").read_text())["items"]
    ok = True
    for item, words in (("real.f64_exp_ln", real_words()), ("dd.pow2_near", pow2_near_words())):
        for planted in [False, True] if "--selftest" in sys.argv else [False]:
            h = digest(words, planted)
            want = base.get(item, "<missing>")
            tag = "planted" if planted else "values "
            print(f"{item} {tag}: sha256 {h[:16]} {'==' if h == want else '!='} baseline {want[:16]}")
            ok &= (h != want) if planted else (h == want)
    sys.exit(0 if ok else 1)


main()
