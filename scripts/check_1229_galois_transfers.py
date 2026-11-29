"""Check all binary rational quotients by subgroups of PGL(2,2) on the known-order catalogue.

The input is the 1,304,685 minimal polynomials from check_1229_two_sided_maps.py.
A split-orbit product reduces each search to four auxiliary-field evaluations.
Every surviving candidate is checked by exact polynomial composition.
"""

import argparse
import hashlib
import json
from collections import Counter
from functools import cache
from pathlib import Path

import numpy as np
from check_1229_rational_transfers import mapped_root
from check_1229_sparse_frobenius import CONTROL, support_table
from check_1229_subgroup_traces import minimal_polynomial
from check_1229_two_sided_maps import (
    REFERENCE_COUNT,
    REFERENCE_DIGEST,
    BinaryField,
    evaluate_reference_bytes,
)
from check_degree_1229 import N
from check_factor_base import polynomial
from period_coordinate import mask_of

PGL = tuple((a, b) for a in (1, 2, 3) for b in (1, 2, 3) if a != b)


def multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
    return result


@cache
def homogeneous(mask, degree, a, b):
    """B^degree times the value of the polynomial mask at A/B."""
    powers_a, powers_b = [1], [1]
    for _ in range(degree):
        powers_a.append(multiply(powers_a[-1], a))
        powers_b.append(multiply(powers_b[-1], b))
    result = 0
    for i in range(degree + 1):
        if mask >> i & 1:
            result ^= multiply(powers_a[i], powers_b[degree - i])
    return result


def quotients():
    result = []
    for d in (2, 3, 6):
        limit = 1 << (d + 1)
        for a in range(1, limit):
            for b in range(1, limit):
                if max(a, b).bit_length() != d + 1 or not (a | b) & 0xAAAA:
                    continue
                if polynomial(a).gcd(polynomial(b)) != 1:
                    continue
                group = tuple(
                    (u, v)
                    for u, v in PGL
                    if multiply(b, homogeneous(a, d, u, v))
                    == multiply(a, homogeneous(b, d, u, v))
                )
                if len(group) == d:
                    result.append((a, b, group))
    if Counter(len(g) for _, _, g in result) != {2: 18, 3: 6, 6: 6}:
        raise ArithmeticError("incomplete quotient list")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("references", type=Path)
    args = parser.parse_args()
    with args.references.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != REFERENCE_DIGEST:
            raise ValueError("incorrect reference table")
    rows = np.memmap(
        args.references, dtype=np.uint8, mode="r", shape=(REFERENCE_COUNT, 154)
    )
    model = int(json.loads(CONTROL.read_text())["modulus_hex"], 16)
    if int.from_bytes(rows[0].tobytes(), "little") != model:
        raise ArithmeticError("incorrect first reference polynomial")
    maps = quotients()
    planted = [
        minimal_polynomial(mask_of(mapped_root(a, b, polynomial(model))), model)
        for a, b, _ in maps
    ]
    taps = support_table()
    taps = np.concatenate([taps, N - taps[::-1]], axis=1)
    ns = taps.shape[1]
    dense = [[i for i in range(N + 1) if mask >> i & 1] for mask in planted]

    field = BinaryField(16, 0x1100B)
    probes = field.exp[[1, 3, 5, 7]]

    def apply(a, b):
        numerator = field.evaluate(a, probes)
        denominator = field.evaluate(b, probes)
        if np.any(numerator == 0) or np.any(denominator == 0):
            raise ArithmeticError("the chosen probe is a zero or pole")
        return (field.log[numerator] - field.log[denominator]) % field.order, field.log[
            denominator
        ]

    # At each probe, recover log((ct+d)^n h(M(t))) for each binary Mobius M.
    values = {}
    for u, v in PGL:
        logs, den = apply(u, v)
        evaluation = np.zeros(154 * 8, dtype=np.uint64)
        for j in logs:
            evaluation = (evaluation << 16) | field.exp[
                j * np.arange(154 * 8) % field.order
            ].astype(np.uint64)
        packed = evaluate_reference_bytes(rows, evaluation)
        columns = []
        for i in range(4):
            val = (packed >> (16 * (3 - i))) & 65535
            if np.any(val == 0):
                raise ArithmeticError(
                    "a reference polynomial vanishes at a small-field probe"
                )
            columns.append((field.log[val] + N * den[i]) % field.order)
        values[u, v] = columns

    indices = {}
    for group in {g for _, _, g in maps}:
        key = np.zeros(REFERENCE_COUNT, dtype=np.uint64)
        for i in range(4):
            val = sum(values[m][i] for m in group) % field.order
            key = (key << 16) | field.exp[val].astype(np.uint64)
        ids = np.argsort(key)
        indices[group] = key[ids], ids

    controls = set()
    real = []
    raw = 0
    for j, (a, b, group) in enumerate(maps):
        logs, den = apply(a, b)
        keys = np.zeros(ns + len(planted), dtype=np.uint64)
        for t, d in zip(logs, den, strict=True):
            power = field.exp[t * np.arange(N + 1) % field.order]
            v = 1 ^ power[N] ^ power[taps[0]] ^ power[taps[1]] ^ power[taps[2]]
            fvals = np.append(
                v, [np.bitwise_xor.reduce(power[terms]) for terms in dense]
            )
            if np.any(fvals == 0):
                raise ArithmeticError("a target vanishes in the auxiliary field")
            exponent = (field.log[fvals] + N * d) % field.order
            keys = (keys << 16) | field.exp[exponent].astype(np.uint64)
        ordered, ids = indices[group]
        lo = np.searchsorted(ordered, keys)
        hi = np.searchsorted(ordered, keys, side="right")
        for i in np.flatnonzero(lo < hi):
            f = polynomial(
                1 + (1 << N) + sum(1 << int(t) for t in taps[:, i])
                if i < ns
                else planted[i - ns]
            )
            for idx in ids[lo[i] : hi[i]]:
                raw += 1
                h = polynomial(int.from_bytes(rows[idx].tobytes(), "little"))
                if f.compose_mod(mapped_root(a, b, h), h) == 0:
                    if i < ns:
                        real.append((a, b, int(idx), tuple(map(int, taps[:, i]))))
                    elif i == ns + j and idx == 0:
                        controls.add(j)
    if real:
        raise ArithmeticError(f"unexpected exact sparse images: {real}")
    if len(controls) != len(maps):
        raise ArithmeticError("failed a planted quotient image")
    print(
        f"{len(maps)} maps on {REFERENCE_COUNT} known-order elements, {len(controls)} "
        f"positive controls, {raw} resultant candidates including controls."
    )
    print("Exact sparse images:", real)


if __name__ == "__main__":
    main()
