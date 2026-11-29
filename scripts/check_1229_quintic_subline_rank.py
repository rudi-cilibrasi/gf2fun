"""Rebuild the two complete subline matrices and certify their ranks modulo 2^1229-1.

Supply the compiled check_1229_quintic_subline_relations.cpp executable.
The default moment generator uses CuPy with CUDA. Pass --cpu to use Python integers.
NumPy and python-flint 0.9.0 are required for both modes.
"""

import argparse
import gzip
import hashlib
import json
from collections import Counter
from math import gcd, prod
from pathlib import Path

import numpy as np

from check_1229_quintic_subline_relations import Constants, MODELS, Q, model_rows
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA
from phase2_minpoly import half_gcd_minpoly
from solve_2047_ore_circles import Matrix, integer, words


def orbit_indices(constants):
    labels = [-1] * (Q * Q)
    count = 0
    for c, label in enumerate(labels):
        if label >= 0:
            continue
        while labels[c] < 0:
            labels[c] = count
            c = constants.fourth[c]
        count += 1
    if count != 8230:
        raise ArithmeticError("incorrect number of fourth-power orbits")
    return labels


def signed_minor(backend, constants, top, bottom, columns):
    index = orbit_indices(constants)
    n = len(columns)
    positions = {column: j for j, column in enumerate(columns)}
    if len(positions) != n or any(not 0 <= column < 8230 for column in columns):
        raise ValueError("invalid minor columns")
    rows = sorted((row for row in model_rows(backend, top, bottom) if not row.residual_degree),
                  key=lambda row: (row.kind, row.b, row.s))
    if len(rows) != n:
        raise ArithmeticError("the selected minor must use every smooth row")
    poles = ((0, 3), (1, 1)) if top == 2935 else ((0, 1), (1, 4))
    ptr, entries = [0], []
    for row in rows:
        terms = Counter(index[c] for c in constants.source(row.kind, row.b, row.s))
        for c, multiplicity in poles:
            terms[index[c]] += Q * multiplicity
        for c, multiplicity in row.factors:
            terms[index[c]] -= Q * multiplicity
        for c, weight in sorted(terms.items()):
            if c in positions and weight:
                if not -32768 <= weight <= 32767:
                    raise ArithmeticError("signed coefficient exceeds its encoding")
                entries.append(((weight & 65535) << 16) | positions[c])
        ptr.append(len(entries))
    return np.array(ptr, dtype=np.uint32), np.array(entries, dtype=np.uint32)


def moments(ptr, entries, top, cpu):
    n = len(ptr) - 1
    rng = np.random.default_rng(122900 + top)
    diagonal, u, v = (rng.integers(1, 1024, n, dtype=np.uint32) for _ in range(3))
    ds, us, vs = (array.tolist() for array in (diagonal, u, v))
    determinant = prod(ds) % GROUP
    if gcd(determinant, GROUP) != 1:
        raise ArithmeticError("nonunit diagonal preconditioner")
    weights = (entries >> 16).astype(np.int16).tolist()
    positions = (entries & 65535).tolist()
    offsets = ptr.tolist()

    def step(old):
        return [d * sum(weights[j] * old[positions[j]] for j in range(lo, hi)) % GROUP
                for d, lo, hi in zip(ds, offsets, offsets[1:])]

    def project(vector):
        return sum(a * b for a, b in zip(us, vector)) % GROUP

    if cpu:
        seq = []
        for _ in range(2 * n):
            seq.append(project(vs))
            vs = step(vs)
    else:
        matrix = Matrix(ptr, entries, diagonal, u, words(vs), 2 * n, bits=1229)
        for i in range(2 * n):
            matrix.project(i)
            matrix.multiply()
            if i < 2:
                expected = project(vs)
                vs = step(vs)
                if (integer(matrix.seq[i].get()) % GROUP != expected or
                        [integer(row) % GROUP for row in matrix.value.get()] != vs):
                    raise ArithmeticError("CUDA disagrees with the Python integer calculation")
        seq = [integer(row) % GROUP for row in matrix.seq.get()]
        vs = step([integer(row) % GROUP for row in matrix.value.get()])
        matrix.multiply()
        if vs != [integer(row) % GROUP for row in matrix.value.get()]:
            raise ArithmeticError("final CUDA product disagrees with Python integers")
    return seq, determinant


def residue_hash(values, modulus):
    width = (modulus.bit_length() + 7) // 8
    h = hashlib.sha256()
    for value in values:
        h.update(value.to_bytes(width, "little"))
    return h.hexdigest()


def verify(backend, constants, top, bottom, record, cpu):
    ptr, entries = signed_minor(backend, constants, top, bottom, record["columns"])
    seq, diagonal = moments(ptr, entries, top, cpu)
    n = len(ptr) - 1
    if residue_hash(seq, GROUP) != record["moments_sha256"]:
        raise ArithmeticError("incorrect sequence for the signed minor")
    moduli = (*PRIMES, COFACTOR)
    if prod(moduli) != GROUP or any(gcd(m, GROUP // m) != 1 for m in moduli):
        raise ArithmeticError("invalid Chinese remainder decomposition")
    recovered = 0
    for modulus in moduli:
        coeffs = half_gcd_minpoly([x % modulus for x in seq], modulus, certify_rank=True)
        if len(coeffs) != n + 1 or gcd(coeffs[0], modulus) != 1:
            raise ArithmeticError("the minor lacks a full-degree unit recurrence")
        saved = record["components"][str(modulus)]
        if (coeffs[0] != int(saved["constant"]) or
                residue_hash(coeffs, modulus) != saved["coeff_sha256"]):
            raise ArithmeticError("incorrect recurrence for the selected minor")
        q = GROUP // modulus
        recovered += coeffs[0] * q * pow(q, -1, modulus)
    det = (-1)**n * recovered * pow(diagonal, -1, GROUP) % GROUP
    if gcd(det, GROUP) != 1 or det != int(record["minor_determinant"]):
        raise ArithmeticError("incorrect signed minor determinant")
    print(f"Model {(top, bottom)} has a unit minor of size {n} and {8230-n} free coordinates.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--cpu", action="store_true", help="generate all moments with Python integers")
    parser.add_argument("--model", type=int, choices=[a for a, _ in MODELS])
    args = parser.parse_args()
    with gzip.open(DATA / "degree-1229-quintic-subline-rank.json.gz", "rt") as source:
        records = json.load(source)
    constants = Constants()
    for top, bottom in MODELS:
        if args.model is None or top == args.model:
            verify(args.backend, constants, top, bottom, records[str(top)], args.cpu)


if __name__ == "__main__":
    main()
