"""Transfer complete factor-base logs to the native binary (12,55) model.

native_logarithms() returns {binary mask P: log_g(P(t))}, t=1/(g+1).
Multiply by 20/deg(P) to obtain the log of the coefficient norm. With
--backend, the existing NTL field verifier checks all values in both fields.
"""

import argparse
import hashlib
import json
import struct
import sys
from array import array
from collections import Counter
from functools import cache
from math import gcd
from pathlib import Path

from check_1229_complete_factor_base_logs import full_logarithms, native_powers
from check_degree_1229 import GROUP, N
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of


@cache
def shifted_power(d):
    # (1+X)^d, including at d=0. The loop runs over binary submasks.
    result = 0
    j = d
    while True:
        result |= 1 << j
        if not j:
            return result
        j = (j-1) & d


def reciprocal_translate(mask):
    """(X+1)^deg(P) P(1/(X+1)), as a binary mask."""
    degree = mask.bit_length()-1
    result = 0
    while mask:
        bit = mask & -mask
        result ^= shifted_power(degree - (bit.bit_length()-1))
        mask ^= bit
    return result


def native_logarithms(base=None):
    if base is None:
        base = full_logarithms()
    logs = {}
    for mask in base:
        numerator = reciprocal_translate(mask)
        exponent = 0 if numerator == 1 else base[numerator]
        logs[mask] = (exponent - (mask.bit_length()-1)*base[3]) % GROUP
    return logs


def native_field(generator_mask):
    # t^N F_g(1+1/t)
    degree = generator_mask.bit_length()-1
    return sum_xor(shifted_power(i) << (degree-i)
                   for i in range(degree+1) if generator_mask >> i & 1)


def sum_xor(values):
    result = 0
    for value in values:
        result ^= value
    return result


def evaluate_mask(mask, basis):
    return sum_xor(basis[i] for i in range(mask.bit_length()) if mask >> i & 1)


def check_model():
    x = polynomial(2)
    mod_g = int(json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())["modulus_hex"], 16)
    mod_t = native_field(mod_g)
    ft = polynomial(mod_t)
    assert ft.degree() == N and irreducible(ft)
    u, d = polynomial(12), polynomial(55)
    assert (x*d**1024 + u**1024) % ft == 0
    expected = [1, 2, 14, 20, 64, 135, 154, 243, 642, 1229, 2617]
    factors = (x*d**1024 + u**1024).factor()[1]
    assert sorted((p.degree(), e) for p, e in factors) == [(v, 1) for v in expected]
    assert irreducible(d)
    def homogeneous(mask, a, b, height):
        return sum((a**i * b**(height-i) for i in range(height+1) if mask >> i & 1), polynomial(0))

    # m(R_new)=(U+D)/U and m(T)=(T+1)/T.
    assert (u+d)*homogeneous(10, x+1, x, 5) == u*homogeneous(37, x+1, x, 5)
    # At q=256 the native chart is the reciprocal of the existing (103,4).
    one = polynomial(1)
    assert polynomial(16)*homogeneous(103, one, x, 6) == polynomial(115)*homogeneous(4, one, x, 6)
    return mod_g, mod_t


def check_circle_rows(prefix, norms):
    """Check the optional native circle export (.labels, .source, .compact)."""
    def integers(raw):
        words = array("I")
        words.frombytes(raw)
        if words.itemsize != 4:
            raise RuntimeError("expected 32-bit unsigned integer arrays")
        if sys.byteorder == "big":
            words.byteswap()
        return words

    labels = integers(prefix.with_suffix(".labels").read_bytes())
    if len(labels) != len(norms) or set(labels) != norms.keys():
        raise ValueError("incomplete circle label set")
    values = [norms[p] for p in labels]
    compact = prefix.with_suffix(".compact").read_bytes()
    if len(compact) != 93298*6*4:
        raise ValueError("unexpected number of sextics")
    with prefix.with_suffix(".source").open("rb") as source:
        for i, roots in enumerate(struct.iter_unpack("<6I", compact)):
            points = integers(source.read(1025*4))
            if len(points) != 1025:
                raise ValueError(f"incomplete circle {i}")
            lhs = sum(map(values.__getitem__, points))
            rhs = sum(values[j] for j in roots if j != 0xffffffff)
            if (lhs - 1024*(rhs - 5*norms[55])) % GROUP:
                raise ArithmeticError(f"incorrect full circle identity {i}")
        if source.read(1):
            raise ValueError("unexpected trailing circle data")
    print("Verified all 93,298 native split circles modulo the full group order.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="TSV columns: mask, log P(t), log of the coefficient norm")
    parser.add_argument("--backend", type=Path, help="compiled scripts/census_1229_factor_base.cpp")
    parser.add_argument("--circle-prefix", type=Path, help="optional native circle exporter prefix")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs <= 0:
        parser.error("--jobs must be positive")
    mod_g, mod_t = check_model()
    logs = native_logarithms()
    assert len(logs) == 52488
    norm = {p: e*(20//(p.bit_length()-1)) % GROUP for p, e in logs.items()}
    indices = Counter(gcd(e, GROUP) for e in logs.values())
    exceptions = {p: gcd(e, GROUP) for p, e in logs.items() if gcd(e, GROUP) != 1}
    assert exceptions == {0x1282d3: 36871, 0x161019: 46703, 0x1efa5b: 46703}
    assert gcd(logs[2], GROUP) == 1
    assert all(gcd(norm[p], GROUP) == gcd(e, GROUP) for p, e in logs.items())
    h = hashlib.sha256()
    for p, e in sorted(logs.items()):
        h.update(p.to_bytes(4, "little") + e.to_bytes(154, "little"))
    assert h.hexdigest() == "6b5dca877f7149248f590652cfc3070614ae2a651fe582c5157ab7b166cecca2"
    print("ordinary log digest", h.hexdigest(), "indices", dict(indices), flush=True)
    if args.export:
        with args.export.open("w") as f:
            for p, e in sorted(logs.items()):
                print(p, e, norm[p], sep="\t", file=f)
    if args.circle_prefix:
        check_circle_rows(args.circle_prefix, norm)
    if args.backend:
        # Check in the original generator coordinates using independently evaluated powers of t.
        fg = polynomial(mod_g)
        t = polynomial(3).pow_mod(GROUP-1, fg)
        values = [polynomial(1)]
        for _ in range(20):
            values.append(values[-1] * t % fg)
        basis = [mask_of(v) for v in values]
        # Include the extra norm powers at every proper subdegree (111 labels).
        rows = dict(logs)
        for p, e in norm.items():
            rows[mask_of(polynomial(p)**(20//(p.bit_length()-1)))] = e
        assert len(rows) == 52599
        native_powers(args.backend, mod_g, ((evaluate_mask(p, basis), e) for p, e in rows.items()), args.jobs)
        # In the original native model the indeterminate itself is t.
        inverse_log = pow(logs[2], -1, GROUP)
        native_powers(args.backend, mod_t, ((p, e*inverse_log % GROUP) for p, e in rows.items()), args.jobs)


if __name__ == "__main__":
    main()
