"""Prove primitivity of the model-21149 norm by powering and an exact character bound.

Pass the NTL executable compiled from degree_1229_quaternary_logs.cpp.
The two archived projected logarithm tables supply candidate exponents.
"""
import argparse
import csv
import gzip
import json
import subprocess
from collections import Counter
from fractions import Fraction
from math import gcd, prod
from pathlib import Path

from flint import fmpz

from check_1229_quaternary_pencils import Constants
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, polynomial


INDEX_FLOOR = 3 * 10**20
COUNTS = {512: {1: 4, 3: 20, 9: 29120}, 1024: {2: 6, 5: 204, 10: 8851}}


def moment(counts):
    weights = [(i+3)*(80-i) for i in range(78)]
    result = Fraction()
    for j in range(1, len(weights)):
        b = sum(d*n for d, n in counts.items() if j % d == 0)
        cross = sum(x*y for x, y in zip(weights, weights[j:]))
        result += Fraction(cross, 2**j) * (1+b - Fraction(4**j-b, INDEX_FLOOR-1))
    return 2*result / sum(w*w for w in weights)


def verify_field_subset(backend, model, q):
    field = Constants(q)
    wanted = COUNTS[q]
    done = Counter()
    selected = []
    previous = -1
    with gzip.open(DATA/f"degree-1229-q{q}-quaternary-logs.csv.gz", "rt", newline="") as stream:
        table = csv.DictReader(stream)
        if table.fieldnames != ["mask", "exponent"]:
            raise ValueError("incorrect logarithm table header")
        for row in table:
            label = int(row["mask"], 0)
            if not previous < label < field.size or int(field.key[label]) != label:
                raise ArithmeticError("unordered, duplicate or noncanonical orbit label")
            previous = label
            conjugate = int(field.fourth[label])
            degree = 1
            while conjugate != label:
                conjugate = int(field.fourth[conjugate])
                degree += 1
            if degree in wanted and done[degree] < wanted[degree]:
                selected.append(f"{label} {int(row['exponent'])}")
                done[degree] += 1
    if done != wanted:
        raise ArithmeticError("missing quaternary places")
    modulus = int(model["binary_modulus_hex"], 16)
    constant = int(model["constant_generator_hex"], 16)
    header = f"{modulus} {constant} {KNOWN} {COFACTOR}"
    subprocess.run([str(backend), "--q", str(q)], input="\n".join([header, *selected, ""]),
                   text=True, check=True)
    print(f"q={q}: checked {sum(done.values())} distinct places with degrees {dict(sorted(done.items()))}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    args = parser.parse_args()
    model = next(r for r in json.loads((DATA/"degree-1229-quaternary-models.json").read_text())
                 if r["id"] == 21149)
    if (model["q"] != 512 or model["numerator"] != [1, 3, 1, 2, 2]
            or model["denominator"] != [0, 1, 1, 0, 0]):
        raise ArithmeticError("incorrect model")
    if (prod(PRIMES) != KNOWN or not all(fmpz(p).is_prime() for p in PRIMES)
            or len(set(PRIMES)) != 4 or gcd(KNOWN, COFACTOR) != 1 or KNOWN*COFACTOR != GROUP
            or gcd(90, GROUP) != 1):
        raise ArithmeticError("invalid group decomposition or norm powers")
    field = polynomial(int(model["binary_modulus_hex"], 16))
    x = polynomial(2)
    a = x*x.pow_mod(1 << N, field) % field
    if a.pow_mod(GROUP, field) != 1 or any(a.pow_mod(GROUP//p, field) == 1 for p in PRIMES):
        raise ArithmeticError("the norm failed a known prime-index test")
    counts = COUNTS[512] | COUNTS[1024]
    bound = moment(counts)
    expected = Fraction(1096765186673342475736066365156992146236266887532227,
                        893858264255559754889044690052481467483693252608)
    if bound != expected or bound <= N-2 or moment(counts | {10: counts[10]-1}) > N-2:
        raise ArithmeticError("incorrect exact moment bound")
    ceiling = 2*(1+sum((Fraction(d*n, 2**d-1) for d, n in COUNTS[512].items()), Fraction()))
    if ceiling != Fraction(538030, 511) or ceiling >= N-2:
        raise ArithmeticError("incorrect degree-nine moment ceiling")
    for q in COUNTS:
        verify_field_subset(args.backend.resolve(), model, q)
    print(f"Exact four-ary character bound {bound} > {N-2}. The norm has order 2^{N}-1.")


if __name__ == "__main__":
    main()
