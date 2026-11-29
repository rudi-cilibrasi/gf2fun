"""Check low-degree binary rational maps between degree-1229 sparse root orbits.

Compile the companion C++ with -O3 -std=c++17 -fopenmp. Run this file with
numpy and python-flint and pass the executable path. The exact final test is
polynomial composition in the source field. Pass --degree 7 for the full sparse
classification. With --references PATH and --degree 5, the source is the
known-order catalogue produced by check_1229_two_sided_maps.py.
"""

import argparse
import hashlib
import json
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from check_1229_power_images import SOURCE, TARGET
from check_1229_sparse_frobenius import CONTROL, support_table
from check_1229_subgroup_traces import minimal_polynomial
from check_degree_1229 import N
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of

REFERENCE_COUNT = 1_304_685
REFERENCE_DIGEST = "959f06fe99ebf3a0f5a97a353a64ba4df4f81f36ac5b089f86c24430e302270e"


def reciprocal(mask):
    return int(f"{mask:0{N + 1}b}"[::-1], 2)


def canonical(a, b):
    width = max(a, b).bit_length()
    ra, rb = (int(f"{i:0{width}b}"[::-1], 2) for i in (a, b))
    return min((a, b), (b, a), (ra, rb), (rb, ra))


def mapped_root(a, b, f):
    common, inv, _ = polynomial(b).xgcd(f)
    if common != 1:
        raise ArithmeticError("rational map denominator vanishes")
    return (polynomial(a) * inv) % f


def catalogue(bound, stream, references):
    rows = [tuple(map(int, t)) for t in support_table().T]
    oriented = [t for s in rows for t in (s, tuple(N - i for i in reversed(s)))]
    sparse_masks = [1 + (1 << N) + sum(1 << i for i in s) for s in oriented]
    model = int(json.loads(CONTROL.read_text())["modulus_hex"], 16)
    explicit = json.loads((DATA / "degree-1229-explicit-primitive.json").read_text())
    dense = [model, int(explicit["minimal_polynomial_hex"], 16)]
    expected = []
    for d in range(1, bound + 1):
        a, b = (1, (1 << d) | 3)
        i = 2 * (d - 1)
        source = model if references else sparse_masks[i]
        f = polynomial(source)
        mask = minimal_polynomial(mask_of(mapped_root(a, b, f)), source)
        if mask.bit_length() != N + 1 or mask.bit_count() <= 5:
            raise ArithmeticError("invalid dense positive control")
        expected.append(
            (a, b, 0 if references else i, len(sparse_masks) + 2 * len(dense))
        )
        dense.append(mask)
    controls = [t for s in dense for t in (s, reciprocal(s))]
    if len(set(controls)) != len(controls):
        raise ArithmeticError("coincident dense controls")
    print(len(oriented), len(controls), file=stream)
    for taps in oriented:
        print(*taps, file=stream)
    for mask in controls:
        terms = [i for i in range(N + 1) if mask >> i & 1]
        print(len(terms), *terms, file=stream)
    return sparse_masks + controls, len(oriented), set(expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--degree", type=int, default=5, choices=range(1, 8))
    parser.add_argument(
        "--references",
        type=Path,
        help="use the complete known-order catalogue as the source",
    )
    args = parser.parse_args()
    ref_rows = None
    if args.references:
        if args.degree > 5:
            parser.error("the dense reference search supports --degree through 5")
        import numpy as np

        with args.references.open("rb") as inp:
            if hashlib.file_digest(inp, "sha256").hexdigest() != REFERENCE_DIGEST:
                raise ValueError("incorrect reference minimal polynomials")
        ref_rows = np.memmap(
            args.references, dtype=np.uint8, mode="r", shape=(REFERENCE_COUNT, 154)
        )
    limit = 1 << (args.degree + 1)
    reduced = Counter()
    expected_maps = set()
    for a in range(1, limit):
        for b in range(1, limit):
            if (a | b) & 0xAAAA and polynomial(a).gcd(polynomial(b)) == 1:
                reduced[max(a, b).bit_length() - 1] += 1
                expected_maps.add(
                    min((a, b), (b, a)) if args.references else canonical(a, b)
                )
    if not args.references:
        expected_maps.remove((1, 2))
    with tempfile.TemporaryFile(mode="w+") as stream:
        masks, sparse, expected_hits = catalogue(args.degree, stream, args.references)
        stream.seek(0)
        command = [args.backend.resolve(), str(args.degree)]
        if args.references:
            command.append(args.references.resolve())
        run = subprocess.run(
            command, stdin=stream, text=True, stdout=subprocess.PIPE, check=True
        )
    maps = set()
    exact = set()
    raw = 0
    for line in run.stdout.splitlines():
        tag, *values = line.split()
        a, b, *rest = map(int, values)
        if tag == "map" and not rest and (a, b) not in maps:
            maps.add((a, b))
        elif tag == "hit" and (a, b) in maps and len(rest) == 2:
            i, j = rest
            raw += 1
            source = (
                masks[i]
                if ref_rows is None
                else int.from_bytes(ref_rows[i].tobytes(), "little")
            )
            f = polynomial(source)
            if polynomial(masks[j]).compose_mod(mapped_root(a, b, f), f) == 0:
                exact.add((a, b, i, j))
                if j < sparse or (ref_rows is None and i < sparse):
                    print("exact", a, b, i, j)
        else:
            raise ValueError("invalid map or candidate record")
    if maps != expected_maps or not expected_hits <= exact:
        raise ArithmeticError(
            f"incomplete map or control coverage: {expected_hits - exact}"
        )
    if args.references:
        direct = sorted((a, b, i, j) for a, b, i, j in exact if j < sparse)
        print(
            f"{len(maps)} classes up to output inversion on {REFERENCE_COUNT} known-order elements; "
            f"{raw} resultant candidates, {len(exact)} exact including controls."
        )
        print("Exact sparse images:", direct)
        if direct:
            raise ArithmeticError("a sparse image of a known-order element was found")
        return
    sparse_hits = sorted(
        (a, b, i, j) for a, b, i, j in exact if i < sparse and j < sparse
    )
    certified_hits = sorted(
        (a, b, i, j)
        for a, b, i, j in exact
        if (i < sparse <= j < sparse + 4)
        or (j < sparse <= i < sparse + 4)
    )
    print(
        f"{dict(sorted(reduced.items()))} separable maps, {len(maps)} nontrivial classes; "
        f"{raw} resultant survivors, {len(exact)} exact including controls."
    )
    print("Sparse to sparse:", sparse_hits)
    print("Sparse to or from either certified primitive polynomial:", certified_hits)
    expected_sparse = []
    if args.degree == 7:
        source = 1 + (1 << N) + sum(1 << t for t in SOURCE)
        target = 1 + (1 << N) + sum(1 << t for t in TARGET)
        expected_sparse = sorted(
            (1, 128, masks.index(x), masks.index(reciprocal(y)))
            for x, y in ((source, target), (reciprocal(source), reciprocal(target)))
        )
    if sparse_hits != expected_sparse or certified_hits:
        raise ArithmeticError("the sparse transfer classification changed")


if __name__ == "__main__":
    main()
