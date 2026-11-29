"""Full independent finite-field and relation verification on a completed inverse."""

import argparse, gzip, json, math, os, subprocess, sys, time
from pathlib import Path
import numpy as np
from workspace import WORKSPACE as w, SCRIPTS

sys.path.insert(0, str(SCRIPTS))
from check_degree_1229 import COFACTOR
from check_1229_height_two import (
    CERTIFICATE,
    binary_polynomial,
    bits,
    quadratic_constants,
    scalar,
)
from check_factor_base import DATA

r = w / "cofactor"
f = np.load(w / "model.npz")
q = 1024
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--prime-control", action="store_true")
args = parser.parse_args()
prime = args.prime_control
M = 36871 if prime else COFACTOR
if prime:
    z = np.fromfile(w / "logs36871.bin", "<i4").tolist()
else:
    with np.load(r / "logs-C.npz") as ck:
        assert str(ck["kind"]) == "checked" and int(ck["j"]) == 524800
        flat = ck["value"]
        assert flat.shape == (524801, 43)
        assert np.all(flat[-1] == 0)
        z = [sum(int(v) << (22 * j) for j, v in enumerate(a)) for a in flat[:-1]]
assert len(z) == 524800 and z[0] == 1 and all(0 <= t < M for t in z)
archive = json.load(gzip.open(CERTIFICATE, "rt"))
(row,) = [
    l
    for l in json.loads(
        (DATA / "degree-1229-height-two-sparse-pencils.json").read_text()
    )
    if (l["u"], l["v"], l["root"], l["j"]) == (6, 246, "seroussi", 643)
]
k, R = quadratic_constants()
T = R.gen()
theta = scalar(archive["constant_generator_in_quadratic_extension"], k)
embed = [binary_polynomial(s, R)(theta) for s in range(q)]
enc = {bits(p): i for i, p in enumerate(embed)}
ix = f["ix"]


def val(s):
    index = ix[q * enc[bits(s + s**q)] + enc[bits(s ** (q + 1))]]
    assert index >= 0
    return z[index]


a = embed[row["a"]]
b = scalar(row["b"], k) / a
c = embed[row["c"]] / a
point = (b ** (q + 1) + c) ** (q // 2)
unit = k.gen() ** (q - 1)
assert unit ** (q + 1) == 1 and all(unit ** ((q + 1) // p) != 1 for p in (5, 41))
S = 0
for j in range(q + 1):
    S += val(b**q + point)
    point *= unit
h = T * T + T + embed[246]
D = (T + b) * embed[6] + (b**q * T + c) * h
P = R([embed[t] for t in row["p"]])
common = D.gcd(P)
U = (D // common).monic()
assert (
    common.degree() == 2 and common * R([v**q for v in common]) == P and U.degree() == 1
)
poles = sum(j * val(t) for t, j in h.roots())
res = 2 * sum(j * val(t) for t, j in U.roots())
e = (2 * S + 2 * q * poles - q * res) * pow(2 * q, -1, M) % M
if prime:
    assert e == 27433
print("quartic relative exponent", e, "gcd", math.gcd(e, M), flush=True)
file = r / ("control" if prime else "C-logs")
with file.open("wb") as fp:
    for x in z:
        fp.write(x.to_bytes(120, "little"))
table = w / "post-table.bin"
with table.open("wb") as fp:
    for key in ("labels", "children", "source", "compact"):
        fp.write(np.asarray(f[key], dtype="<i4").tobytes())
(field,) = [m for m in archive["models"] if (m["u"], m["v"]) == (6, 246)]
data = [
    M,
    int(field["binary_modulus_hex"], 16),
    int(field["constant_generator_hex"], 16),
    *row["p"],
    e,
]
subprocess.run(
    [w / "post", table, file], input=" ".join(map(str, data)), text=True, check=True
)
receipt = {
    k: str(val)
    for k, val in [
        ("modulus", M),
        ("source", S % M),
        ("poles", poles % M),
        ("U", res % M),
        ("exponent", e),
        ("gcd", math.gcd(e, M)),
    ]
}
(r / ("prime-control.json" if prime else "verified-quartic.json")).write_text(
    json.dumps(receipt, indent=2) + "\n"
)
