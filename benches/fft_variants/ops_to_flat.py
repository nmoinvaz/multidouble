#!/usr/bin/env python3
"""Convert the npz of D 50000 operands (I1119-dh610/ops_ks27918/) to the flat file `--ops` of the fft_variants bench.

usage: ops_to_flat.py IN.npz OUT.bin        convert, print each array's shape
       ops_to_flat.py --selftest DIR        write a synthetic npz and its flat file into DIR, check the flat file

The npz holds x, y [terms][np][8] float64 (coefficient, part, lane), the two blocks of equal length; s, frame_x, frame_y
[8] int32; start_x, start_y, o, n (the square's output count, not the blocks' length); spread (the larger of the two
blocks' spreads), spread_x, spread_y, cfg_spread, prec. The flat layout is documented in ops.rs. Standard library only.
"""
import array
import ast
import struct
import sys
import zipfile
from pathlib import Path

MAGIC = b"I1120OPS"
LN = 8
CODES = {"<f8": ("d", 8), "<i4": ("i", 4), "<i8": ("q", 8), "|i1": ("b", 1)}
PREC_BITS = {"dd": 106, "qd": 212, "od": 424}


def read_npy(buf):
    """(shape, values[]) of one .npy file; arrays of 0 dimensions have shape ()"""
    if buf[:6] != b"\x93NUMPY":
        raise ValueError("not an npy file")
    major = buf[6]
    if major == 1:
        (hl,), off = struct.unpack("<H", buf[8:10]), 10
    elif major in (2, 3):
        (hl,), off = struct.unpack("<I", buf[8:12]), 12
    else:
        raise ValueError(f"npy version {major}")
    hdr = ast.literal_eval(buf[off:off + hl].decode("latin1"))
    shape, descr = tuple(hdr["shape"]), hdr["descr"]
    if hdr["fortran_order"]:
        raise ValueError("fortran order")
    n = 1
    for d in shape:
        n *= d
    body = buf[off + hl:]
    if descr.startswith("<U"):
        w = int(descr[2:]) * 4
        return shape, [body[i * w:(i + 1) * w].decode("utf-32-le").rstrip("\0 ") for i in range(n)]
    if descr not in CODES:
        raise ValueError(f"dtype {descr}")
    code, size = CODES[descr]
    a = array.array(code)
    a.frombytes(body[:n * size])
    if sys.byteorder != "little":
        a.byteswap()
    return shape, list(a)


def load_npz(path):
    out = {}
    with zipfile.ZipFile(path) as z:
        for name in z.namelist():
            key = name[:-4] if name.endswith(".npy") else name
            out[key] = read_npy(z.read(name))
    return out


def scalar(d, key):
    shape, v = d[key]
    if len(v) != 1:
        raise ValueError(f"{key} has {len(v)} values")
    return v[0]


def prec_bits(v):
    """the npz's prec: bits, a limb count (2, 4, 8) or a name"""
    if isinstance(v, str):
        return PREC_BITS[v.lower()]
    return {2: 106, 4: 212, 8: 424}.get(v, v)


def flat(d):
    xs, ys = d["x"], d["y"]
    n, np_, ln = xs[0]
    if ln != LN or ys[0] != xs[0]:
        raise ValueError(f"x {xs[0]}, y {ys[0]}")
    head = [1, n, np_, prec_bits(scalar(d, "prec")), scalar(d, "spread"), scalar(d, "start_x"), scalar(d, "start_y"),
            scalar(d, "o")]
    out = MAGIC + struct.pack("<8q", *head)
    for key in ("s", "frame_x", "frame_y"):
        shape, v = d[key]
        if shape != (LN,):
            raise ValueError(f"{key} {shape}")
        out += struct.pack("<8i", *v)
    out += struct.pack(f"<{n * np_ * LN}d", *xs[1]) + struct.pack(f"<{n * np_ * LN}d", *ys[1])
    return out


def npy(shape, descr, values):
    hdr = repr({"descr": descr, "fortran_order": False, "shape": shape})
    hdr = hdr + " " * (63 - (10 + len(hdr)) % 64) + "\n"
    if descr.startswith("<U"):
        body = b"".join(v.ljust(int(descr[2:])).encode("utf-32-le") for v in values)
    else:
        body = array.array(CODES[descr][0], values).tobytes()
    return b"\x93NUMPY\x01\x00" + struct.pack("<H", len(hdr)) + hdr.encode("latin1") + body


def selftest(dirp):
    n, np_ = 4, 8
    xv = [float(i + 1) * (1 if i % 3 else -1) for i in range(n * np_ * LN)]
    yv = [v * 0.5 for v in xv]
    arrays = {
        "x": npy((n, np_, LN), "<f8", xv), "y": npy((n, np_, LN), "<f8", yv),
        "s": npy((LN,), "<i4", [0] * LN), "frame_x": npy((LN,), "<i4", [10 + i for i in range(LN)]),
        "frame_y": npy((LN,), "<i4", [20 + i for i in range(LN)]),
        "start_x": npy((), "<i8", [8192]), "start_y": npy((), "<i8", [16384]), "o": npy((), "<i8", [24576]),
        "n": npy((), "<i8", [2 * n - 1]), "spread": npy((), "<i8", [57]), "spread_x": npy((), "<i8", [50]),
        "spread_y": npy((), "<i8", [57]), "cfg_spread": npy((), "<i8", [32]), "prec": npy((), "<U2", ["od"]),
    }
    d = Path(dirp)
    d.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(d / "ops_selftest.npz", "w") as z:
        for k, v in arrays.items():
            z.writestr(k + ".npy", v)
    b = flat(load_npz(d / "ops_selftest.npz"))
    (d / "ops_selftest.bin").write_bytes(b)
    head = 8 + 64 + 3 * 4 * LN
    assert b[:8] == MAGIC and len(b) == head + 2 * 8 * n * np_ * LN
    assert struct.unpack("<8q", b[8:72]) == (1, n, np_, 424, 57, 8192, 16384, 24576)
    assert struct.unpack("<8i", b[72 + 32:72 + 64]) == tuple(10 + i for i in range(LN))
    assert struct.unpack("<d", b[head:head + 8])[0] == xv[0] and struct.unpack("<d", b[-8:])[0] == yv[-1]
    # a control: blocks of different lengths are refused
    arrays["y"] = npy((n - 1, np_, LN), "<f8", yv[:(n - 1) * np_ * LN])
    with zipfile.ZipFile(d / "ops_bad.npz", "w") as z:
        for k, v in arrays.items():
            z.writestr(k + ".npy", v)
    try:
        flat(load_npz(d / "ops_bad.npz"))
    except ValueError:
        print("selftest ok")
    else:
        raise SystemExit("selftest: the control did not fail")


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--selftest":
        return selftest(sys.argv[2])
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    d = load_npz(sys.argv[1])
    for k, (shape, v) in sorted(d.items()):
        print(f"{k}: shape {shape}" + (f" = {v[0]}" if len(v) == 1 else ""))
    Path(sys.argv[2]).write_bytes(flat(d))


if __name__ == "__main__":
    main()
