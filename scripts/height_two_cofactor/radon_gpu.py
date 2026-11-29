"""CUDA operator on 43 little-endian limbs per cofactor residue."""

from pathlib import Path
import sys, time
from workspace import WORKSPACE as w, SOURCE, SCRIPTS

sys.path.insert(0, str(SCRIPTS))
from check_low_tap_frobenius import cuda_packages
from check_degree_1229 import COFACTOR

cp, np = cuda_packages()
f = np.load(w / "model.npz")
q = 1024
N = 524800
d = 43
m = len(f["pull"])
C = COFACTOR
digits = [(C >> (22 * i)) & ((1 << 22) - 1) for i in range(d)]
den = sum(digits[-1 - i] * 2 ** (-22 * i) for i in range(3))
src = (SOURCE / "circle.cu").read_text()
src += (
    (SOURCE / "csparse.cu")
    .read_text()
    .replace("MOD_WORDS", ",".join(map(str, digits)))
    .replace("DIVISOR", str(den))
)
mod = cp.RawModule(code=src)
one, tr, two, lines, row, layout, secs, lins = [
    mod.get_function(x)
    for x in (
        "first",
        "transpose",
        "second",
        "lines",
        "sparsec",
        "layout",
        "second_permute",
        "lines_flat",
    )
]
s0 = cp.empty(q * q * d, "u4")
s1 = cp.empty_like(s0)
s2 = cp.empty_like(s0)
s3 = cp.empty_like(s0)
tt = cp.empty((d, N + 1), "u4")
lo, hi = map(np.int32, f["poles"])
ss = f["source"][f["selected"]]
comp = f["compact"][f["selected"]]
dualh = f["dual"]
ix, dual, dualt, source, child, pull, compact, diag = [
    cp.asarray(v.astype("i4").copy())
    for v in (
        f["ix"],
        dualh,
        dualh.T,
        ss,
        f["children"].ravel(),
        f["pull"],
        comp.ravel(),
        f["diag"],
    )
]
rng = np.random.default_rng(297)
cpu = rng.integers(0, 1 << 22, (N + 1, d), "u4")
cpu[:, -1] %= digits[-1]
cpu[-1] = 0
old = cp.asarray(cpu)
now = cp.zeros_like(old)


def step(a, b):
    layout(
        ((d + 31) // 32, (N + 32) // 32), (32, 8), (a, tt, np.int32(d), np.int32(N + 1))
    )
    one((q, d), (q,), (ix, tt, s0))
    tr((32, 32, d), (32, 8), (s0, s1))
    secs((q, d), (q,), (s1, dualt))
    tr((32, 32, d), (32, 8), (s1, s0))
    lins((q, d), (q,), (s0,))
    layout(
        ((q * q + 31) // 32, (d + 31) // 32),
        (32, 8),
        (s0, s3, np.int32(q * q), np.int32(d)),
    )
    row(
        ((N + 3) // 4,),
        (128,),
        (np.int32(m), a, b, s3, source, child, pull, compact, diag, lo, hi),
    )


def take(a, i):
    return sum(int(c) << (22 * b) for b, c in enumerate(a[i]))
