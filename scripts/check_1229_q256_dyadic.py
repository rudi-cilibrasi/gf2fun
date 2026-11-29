"""Verify the two sparse-root reductions and their degree-halving pencils.

Compile the backend with c++ -O2 -std=c++17 scripts/check_1229_q256_dyadic.cpp
-lntl -lgmp -o /tmp/check-dyadic. Pass /tmp/check-dyadic to this script.
"""

import argparse
import gzip
import json
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def check(backend, expand=False, third=False, multiply=False):
    if multiply:
        with tempfile.TemporaryDirectory() as directory:
            verified_cases(backend, True, True, Path(directory))
            # Each file contains sorted, eight-byte big-endian coefficient masks.
            with (Path(directory) / "seroussi").open("rb") as left, (Path(directory) / "product").open("rb") as right:
                a, b = left.read(8), right.read(8)
                while a and b:
                    if a == b:
                        raise ArithmeticError("degree-64 factor shared between the roots")
                    if a < b:
                        a = left.read(8)
                    else:
                        b = right.read(8)
            print("The two sets of 36,038,100 degree-64 factors are disjoint.", flush=True)
    else:
        verified_cases(backend, expand, third, None)


def verified_cases(backend, expand, third, directory):
    model = next(r for r in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
                 if r["q"] == 256)
    modulus = polynomial(int(model["modulus_hex"], 16))
    x = polynomial(2)
    y = x.pow_mod(256, modulus)
    if modulus.degree() != 1229 or modulus.factor()[1] != [(modulus, 1)]:
        raise ArithmeticError("invalid binary field")
    if (y**6+y**5+y**2+y+1+x*y**2) % modulus:
        raise ArithmeticError("invalid Frobenius model")
    with gzip.open(DATA / "degree-1229-q256-dyadic.json.gz", "rt") as source:
        cases = json.load(source)
    taps = {"product": (27, 50, 77), "seroussi": (2, 6, 15)}
    if set(cases) != set(taps):
        raise ValueError("missing candidate")
    for name, case in cases.items():
        root = polynomial(int(model["sparse_root_hex"][name], 16))
        if (root.pow_mod(1229, modulus) + sum((root.pow_mod(i, modulus) for i in taps[name]), polynomial(1))) % modulus:
            raise ArithmeticError("incorrect pentanomial root")
        j, shift = case["shift"]
        start = root.pow_mod(1 << j, modulus) * x.pow_mod(shift, modulus) % modulus
        factors = start.factor()[1]
        degrees = sorted(f.degree() for f, e in factors for _ in range(e))
        expected = [1, 3, 3, 3, 192, 1024] if name == "seroussi" else [12, 192, 1024]
        if degrees != expected:
            raise ArithmeticError("incorrect starting factorization")
        parents = {format(mask_of(f), "x") for f, _ in factors if f.degree() > 12}
        check_levels(backend, modulus, x, parents, case)
        denominator = polynomial(int(case["two_factor_denominator"], 16))
        numerator = root * denominator % modulus
        if any(f.degree() != degree or f.factor()[1] != [(f, 1)]
               for f, degree in [(denominator, 256), (numerator, 1024)]):
            raise ArithmeticError("incorrect two-factor ratio")
        if denominator_space_dimension(root, modulus) != 47:
            raise ArithmeticError("unexpected dimension for the three-factor ratio search")
        ratio = case["ratio"]
        denominator = polynomial(int(ratio["denominator"], 16))
        candidate = root * denominator % modulus
        factors = candidate.factor()[1]
        if (denominator.degree() != 512 or denominator.factor()[1] != [(denominator, 1)]
                or sorted((f.degree(), e) for f, e in factors) != [(256, 1), (512, 1)]):
            raise ArithmeticError("incorrect three-factor ratio")
        parents = {format(mask_of(f), "x") for f, _ in factors} | {ratio["denominator"]}
        if len(parents) != 3:
            raise ArithmeticError("repeated ratio input")
        check_levels(backend, modulus, x, parents, ratio, root if expand or third else None, third,
                     directory / name if directory is not None else None)
        if third:
            print(f"{name} verified all 137,288 third-level pencils.", flush=True)
        print(f"{name} verified with starting degrees {degrees} and the independent "
              "three-factor ratio of degrees 256, 512 and 512.", flush=True)


def denominator_space_dimension(root, modulus):
    # Images of 1,T,...,T^512 under the linear part of the six boundary
    # conditions and the coefficient conditions in degrees above 768.
    value, reduction = mask_of(root), mask_of(modulus)
    pivots = {}
    for i in range(513):
        row = ((value >> 769) << 6 | (i == 512) | ((value >> 768 & 1) << 1)
               | ((i == 0) << 2) | ((value & 1) << 3) | (1 << 4)
               | ((value.bit_count() & 1) << 5))
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
        value <<= 1
        if value.bit_length() == reduction.bit_length():
            value ^= reduction
    return 513 - len(pivots)


def check_levels(backend, modulus, x, parents, tables, root=None, third=False, mask_path=None):
    if parents != set(tables["first"]):
        raise ArithmeticError("incomplete first level")
    needed = set()
    weights = Counter()
    offset = 0
    for parent, edges in tables["first"].items():
        f = polynomial(int(parent, 16))
        source, residual = polynomial(1), polynomial(1)
        counts = Counter()
        sign = -1 if parent == tables.get("denominator") else 1
        offset += sign*256**2*f.degree()
        for key, source_power, residual_power in edges:
            child = polynomial(int(key, 16))
            if child.degree()*2 != f.degree() or min(source_power, residual_power) < 0:
                raise ArithmeticError("invalid child degree or multiplicity")
            counts["source"] += source_power
            counts["residual"] += residual_power
            source = source * child.pow_mod(source_power, modulus) % modulus
            residual = residual * child.pow_mod(residual_power, modulus) % modulus
            needed.add(key)
            weights[key] += sign*(source_power-256*residual_power)
        if counts != {"source": 257, "residual": 5}:
            raise ArithmeticError("incorrect first-level edge counts")
        if (f * residual).pow_mod(256, modulus) != x.pow_mod(256*f.degree(), modulus)*source % modulus:
            raise ArithmeticError("first-level field identity failed")
    if len(needed) != 262*len(parents) or needed != set(tables["second"]):
        raise ArithmeticError("incomplete second level")
    lines = [" ".join(str(int(s, 16)) for s in [parent, *matrix])
             for parent, matrix in tables["second"].items()]
    args = [backend]
    if root is not None:
        if mask_path is not None:
            args.extend(["--multiply-third", mask_path])
        else:
            args.append("--third" if third else "--expand")
        lines = [f"{mask_of(modulus)} {mask_of(root)} {offset}"] + [
            f"{line} {weights[parent]}" for line, parent in zip(lines, tables["second"])]
    if third:
        seeds = tables["third_indices"]
        if len(seeds) != 137288 or any(type(s) is not int or not 0 < s <= 8192 for s in seeds):
            raise ValueError("invalid third-level certificates")
        lines.extend(["0", *map(str, seeds)])
    checked = subprocess.run(args, input="\n".join(lines)+"\n", text=True,
                             stdout=subprocess.PIPE, check=True)
    if int(checked.stdout) != len(needed):
        raise ArithmeticError("incomplete backend replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--expand", action="store_true", help="multiply the complete final expressions in the original field")
    parser.add_argument("--third", action="store_true", help="expand both roots and check every degree-128 reduction")
    parser.add_argument("--multiply-third", action="store_true", help="multiply the final expressions and compare their degree-64 masks")
    args = parser.parse_args()
    check(args.backend.resolve(), args.expand, args.third, args.multiply_third)
