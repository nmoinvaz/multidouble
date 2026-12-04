"""The f64 FFT's twiddle tables of src/series.rs from first principles, to check the digests that pin them.

Each part of exp(-2 pi i k / L), k < L / 2, for L = 2^m, m = 0 to 13, is the real value at 400 bits (mpmath) rounded
once to nearest f64, as (cos, sin) in the order of the tables; the angles 0 and pi/2 are exact, with the zeros that
`twiddles` gives (the sine of 0 is -0.0, the cosine of pi/2 is +0.0). Their FNV-1a digest over the 64-bit words must be
the one tests/series.rs pins in `fft_twiddles_are_pinned`, and their SHA-256 over the words' little-endian bytes the
`series.fft_twiddles` hash of tests/data/bitid_baseline.json. Exits 1 if either differs. --selftest puts one entry one
ulp off and requires that both differ.

usage: python3 scripts/fft_twiddles.py [--selftest]   (needs mpmath)
"""
import hashlib
import json
import re
import struct
import sys
from pathlib import Path

import mpmath

ROOT = Path(__file__).resolve().parent.parent
MMAX = 13
mpmath.mp.prec = 400


def twiddles(m):
    """the table of length L = 2^m: float() rounds an mpf to nearest, ties to even"""
    n = 1 << m
    out = []
    for k in range(n // 2):
        if 4 * k % n == 0:
            out.append([(1.0, -0.0), (0.0, -1.0)][4 * k // n])
        else:
            a = 2 * mpmath.pi * k / n
            out.append((float(mpmath.cos(a)), float(-mpmath.sin(a))))
    return out


def words(tables, planted=False):
    """the bits of every part, in table order; planted: the cosine at the angle pi/4 of the longest table one ulp up"""
    w = [struct.unpack(">Q", struct.pack(">d", x))[0] for t in tables for pair in t for x in pair]
    if planted:
        first_of_top = sum(len(t) * 2 for t in tables[:-1])
        w[first_of_top + 2 * (1 << (MMAX - 3))] += 1
    return w


def fnv(ws):
    h = 0xCBF29CE484222325
    for x in ws:
        h = (h ^ x) * 0x100000001B3 % (1 << 64)
    return h


def sha256(ws):
    return hashlib.sha256(b"".join(x.to_bytes(8, "little") for x in ws)).hexdigest()


def stored():
    """(the pin of fft_twiddles_are_pinned, the baseline's series.fft_twiddles hash)"""
    src = (ROOT / "tests" / "series.rs").read_text()
    pin = re.search(r"fn fft_twiddles_are_pinned.*?&\[(0x[0-9a-f_]+)\]", src, re.S).group(1)
    base = json.loads((ROOT / "tests" / "data" / "bitid_baseline.json").read_text())["items"]["series.fft_twiddles"]
    return int(pin.replace("_", ""), 16), base


def main():
    tables = [twiddles(m) for m in range(MMAX + 1)]
    pin, base = stored()
    ok = True
    for planted in ([False, True] if "--selftest" in sys.argv else [False]):
        ws = words(tables, planted)
        same = (fnv(ws) == pin, sha256(ws) == base)
        print(f"{'planted' if planted else 'tables '}: {len(ws)} words, fnv {fnv(ws):#018x} "
              f"{'==' if same[0] else '!='} pin {pin:#018x}, sha256 {sha256(ws)[:16]} "
              f"{'==' if same[1] else '!='} baseline {base[:16]}")
        # the planted tables must differ from both; the real ones must equal both
        ok &= (not any(same)) if planted else all(same)
    sys.exit(0 if ok else 1)


main()
