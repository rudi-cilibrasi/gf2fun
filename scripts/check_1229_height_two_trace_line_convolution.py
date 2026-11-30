"""Compute every trace-line norm logarithm by exact cyclic convolution.

Requires gmpy2, python-flint, NumPy and SymPy. With --cofactor FILE.h2log
the two 943-bit convolutions use about 2 GiB. The optional --export directory
receives the little-endian fixed-width residue columns in Singer-power order.
"""

import argparse
import gzip
import hashlib
import json
from math import gcd
from pathlib import Path

import gmpy2
import numpy as np
from check_1229_height_two_trace_line_descent import (
    COFACTOR,
    DATA,
    LAMBDA,
    MU,
    PRIMES,
    ROWS,
    CubicConstants,
    Q,
    T,
    circle_logs,
    circle_table,
    cofactor_exponents,
    model,
    require,
)

LENGTH = Q**2 + Q + 1
GENERATOR = 1065229304


def orbit(field):
    # Successive doubling computes all powers in increasing exponent order.
    basis = np.ones(1, dtype=np.int32)
    multiplier = GENERATOR
    while len(basis) < LENGTH:
        basis = np.concatenate((basis, field.mul(basis, multiplier)))[:LENGTH]
        multiplier = field.mul(multiplier, multiplier)
    require(
        len(np.unique(basis)) == LENGTH
        and field.mul(basis[-1], GENERATOR) == 1
        and field.norm(GENERATOR) == 1,
        "wrong Singer generator",
    )
    differences = np.flatnonzero((1 ^ basis ^ field.mul(basis, field.frob(basis))) == 0)
    require(len(differences) == Q + 1, "wrong trace line")
    places = field.place(field.mul(field.inv(1896), basis))
    params = field.mul(1896, basis)
    indices = np.flatnonzero(
        (params < field.frob(params)) & (params < field.frob(field.frob(params)))
    )
    return differences, places, indices, params[indices]


def convolution(series, differences, indices, modulus):
    width = (modulus.bit_length() + 11 + 7) // 8
    require(1 << (8 * width) > (Q + 1) * (modulus - 1), "possible coefficient carry")
    dense = gmpy2.mpz.from_bytes(
        b"".join(x.to_bytes(width, "little") for x in series), "little"
    )
    for side in (0, 1):
        digits = np.zeros((LENGTH, width), dtype=np.uint8)
        digits[((-differences) % LENGTH) if side == 0 else differences, 0] = 1
        indicator = gmpy2.mpz.from_bytes(digits.tobytes(), "little")
        del digits
        product = memoryview((dense * indicator).to_bytes(2 * LENGTH * width, "little"))

        def coefficient(j, digits=product):
            return int.from_bytes(digits[j * width : (j + 1) * width], "little")

        yield (
            side,
            [
                coefficient(int(j)) + coefficient(int(j) + LENGTH)
                for j in (-indices) % LENGTH
            ],
        )
        del product


def check(args):
    receipt = json.loads(ROWS.read_text())["cyclic_convolutions"]
    field = CubicConstants()
    differences, places, indices, params = orbit(field)
    geometry = model()
    irreducible, partners = [], []
    for side in (0, 1):
        a, b, c = field.compact(params, side)
        m, n = field.mul(b, field.inv(a)), field.mul(c, field.inv(a))
        value = field.mul(n, field.inv(field.mul(m, m)))
        ir = field.trace(value)
        irreducible.append(ir)
        split = np.flatnonzero(~ir)
        first = field.mul(m[split], field.lift(value[split]))
        pivots = {}
        for y in (first, first ^ m[split]):
            good = field.norm(y) == 161
            pivots.update(
                zip(split[good].tolist(), field.place(y[good]).tolist(), strict=True)
            )
        partners.append(pivots)
    require(sum(map(len, partners)) == 691, "incorrect cubic pivots")
    moduli = list(PRIMES[:2])
    logs = [
        np.frombuffer(gzip.decompress((DATA / name).read_bytes()), dtype="<u2")
        for name in (
            "degree-1229-height-two-radon-36871.bin.gz",
            "degree-1229-height-two-46703.bin.gz",
        )
    ]
    if args.cofactor:
        moduli.append(COFACTOR)
        logs.append(cofactor_exponents(args.cofactor))
    small_failures = set()
    combined = set()
    for modulus, raw in zip(moduli, logs, strict=True):
        keys, values = circle_logs(raw, modulus, geometry)
        known = circle_table(field, keys, values)
        if modulus == COFACTOR:
            combined.update(int(x) for x in raw)
            combined.update(known.values())

        def linear(t, raw=raw, modulus=modulus):
            return int(raw[field.squares[t]]) * pow(2, -1, modulus) % modulus

        mu = linear(MU)
        chart_t = int(field.table[LAMBDA ^ field.table[MU, T], field.reciprocal[1 ^ T]])
        series = ((known[int(key)] - 3 * mu) % modulus for key in places)
        iq = pow(Q, -1, modulus)
        for side, sums in convolution(series, differences, indices, modulus):
            correction = (
                3 * (linear(chart_t) - mu)
                + 3 * (linear(LAMBDA) - mu) * (side == 0)
                + 6 * mu
            )
            exponents = [(v * iq + correction) % modulus for v in sums]
            if modulus == COFACTOR:
                combined.update(exponents)
                combined.update(
                    (exponents[j] - known[p]) % COFACTOR
                    for j, p in partners[side].items()
                )
            else:
                zeros = {(side, j) for j, v in enumerate(exponents) if v == 0}
                require(
                    zeros.isdisjoint(small_failures),
                    "collision between the two small primes",
                )
                small_failures.update(zeros)
            for i in (0, 1, 173, 4242, 100001, 300000):
                source = field.line(params[i], side)
                total = sum(known[int(key)] - 3 * mu for key in source)
                require(
                    (total * iq + correction) % modulus == exponents[i],
                    "incorrect direct line sum",
                )
            flags = irreducible[side]
            failures = [
                sum(
                    gcd(v, modulus) > 1
                    for v, tag in zip(exponents, flags, strict=True)
                    if tag == wanted
                )
                for wanted in (True, False)
            ]
            width = (modulus.bit_length() + 7) // 8
            data = b"".join(v.to_bytes(width, "little") for v in exponents)
            digest = hashlib.sha256(data).hexdigest()
            require(
                [digest, *failures] == receipt[str(modulus)][side],
                "incorrect all-line census",
            )
            print(
                f"{modulus.bit_length()} bits, source {side}: {int(sum(flags))} sextics, "
                f"{len(flags) - int(sum(flags))} pairs; nonunits {failures}; {digest}.",
                flush=True,
            )
            if args.export:
                args.export.mkdir(exist_ok=True, parents=True)
                (args.export / f"trace-line-{modulus}-{side}.bin").write_bytes(data)

    if args.cofactor:
        require(
            len(combined) == 1575092
            and not any(COFACTOR - v in combined for v in combined),
            "collision among signed catalogue entries",
        )
        print(
            "The 1,575,092 combined cofactor exponents are distinct, including up to sign."
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cofactor", type=Path)
    parser.add_argument("--export", type=Path)
    check(parser.parse_args())
