"""Count primitive pairs and certify a largest compatible subset of the 42 norm orbits.

Compile check_1229_quaternary_norm_pairs.cpp with NTL and GMP, and pass the
executable as the positional argument. --list-failures prints all indices,
relative Frobenius shifts, primes and signs before counting the pairs.
"""

import argparse
from collections import Counter
import hashlib
from itertools import combinations
import json
from math import comb, gcd
from pathlib import Path
import subprocess

from check_degree_1229 import COFACTOR, KNOWN, N, PRIMES
from check_factor_base import DATA


SUBSET = (0x13a, 0x152, 0x157b, 0x15b2, 0x16ff, 0x1797, 0x17b6, 0x18ba,
          0x18fb, 0x1a46, 0x1acf, 0x1cbb, 0x1d9e, 0x1f8a)
QUOTIENT_MATCHING = (0, 1, 3, 4, 7, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 26, 30, 33, 34, 35, 41)
QUOTIENT_COVER = ((0, 1, 2, 3, 5, 7, 8, 12, 15, 16, 21, 25, 26, 29, 30, 41), (4, 10, 12, 14, 17))
EXPECTED_HASH = "235ef1024ce2013bfdb852d7e55ecd5a8640f3431201a7c56a20fc080d8674e1"


def field_failures(backend, masks, logs):
    models = json.loads((DATA / "degree-1229-quaternary-models.json").read_text())
    model = next(row for row in models if row["id"] == 21149)
    modulus = int(model["binary_modulus_hex"], 16)
    omega = int(model["constant_generator_hex"], 16)
    rows = [f"{modulus} {omega} {KNOWN} {COFACTOR}"]
    rows.extend(f"{mask} {log}" for mask, log in zip(masks, logs))
    rows.extend(map(str, PRIMES))
    run = subprocess.run([backend.resolve()], input="\n".join(rows)+"\n", capture_output=True,
                         text=True, check=True)
    failures = sorted(tuple(map(int, row.split())) for row in run.stdout.splitlines())
    record = "".join(" ".join(map(str, row))+"\n" for row in failures)
    if hashlib.sha256(record.encode()).hexdigest() != EXPECTED_HASH:
        raise ArithmeticError("unexpected prime-index failure list")
    return failures


def prime_classes(failures, count, prime_index):
    classes = [{i} for i in range(count)]
    for i, j, _, k, _ in failures:
        if k == prime_index:
            combined = classes[i] | classes[j]
            for index in combined:
                classes[index] = combined
    return {frozenset(members) for members in classes}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--list-failures", action="store_true")
    args = parser.parse_args()
    receipt = json.loads((DATA / "degree-1229-quaternary-fibre-logs.json").read_text())["actual"]
    masks = [int(row["mask"], 16) for row in receipt]
    logs = [int(row["exponent"]) for row in receipt]
    if len(masks) != 42 or masks != sorted(set(masks)) or any(gcd(e, COFACTOR) != 1 for e in logs):
        raise ArithmeticError("invalid list of primitive projected norms")
    powers = [pow(e, N, COFACTOR) for e in logs]
    if any(gcd(a+sign*b, COFACTOR) != 1 for a, b in combinations(powers, 2) for sign in (1, -1)):
        raise ArithmeticError("two signed cofactor orbits can intersect at a prime")
    failures = field_failures(args.backend, masks, logs)
    counts = Counter((k, sign) for _, _, _, k, sign in failures)
    if counts != {(0, 1): 32, (0, -1): 27, (1, 1): 26, (1, -1): 22}:
        raise ArithmeticError("incorrect exception counts")
    if len({(i, j, shift) for i, j, shift, _, _ in failures}) != len(failures):
        raise ArithmeticError("a pair fails at multiple signs or primes")
    if args.list_failures:
        for i, j, shift, k, sign in failures:
            print(i, j, shift, PRIMES[k], sign)
    selected = {masks.index(mask) for mask in SUBSET}
    if any(i in selected and j in selected for i, j, _, _, _ in failures):
        raise ArithmeticError("two selected orbits conflict")
    classes = prime_classes(failures, len(masks), 0)
    if len(classes) != len(selected) or not all(len(members & selected) == 1 for members in classes):
        raise ArithmeticError("the first-prime upper bound is not attained")
    quotients = [row for row in failures if row[-1] == -1]
    matching = set(QUOTIENT_MATCHING)
    if any(i in matching and j in matching for i, j, _, _, _ in quotients):
        raise ArithmeticError("two unsigned matching edges share a projection")
    cover = []
    for k, representatives in enumerate(QUOTIENT_COVER):
        classes_at_prime = prime_classes(quotients, len(masks), k)
        cover.extend(members for members in classes_at_prime if members.intersection(representatives))
    if set().union(*cover) != set(range(len(masks))) or len(cover) != len(matching):
        raise ArithmeticError("the unsigned matching and vertex cover do not certify optimality")
    size = N*len(masks)
    total = comb(size, 2)
    both = total-N*len(failures)
    product, ratio = (total - N*sum(counts[k, sign] for k in range(len(PRIMES)))
                      for sign in (1, -1))
    assert (total, product, ratio, both) == (1332183153, 1332111871, 1332122932, 1332051650)
    signed_total = comb(2*size, 2)
    signed_product = signed_total-size-2*N*len(failures)
    signed_ratio = signed_total-2*N*len(failures)
    assert (signed_product, signed_ratio, 4*both) == (5328469606, 5328521224, 5328206600)
    print(f"{size:,} inputs; {product:,} primitive products and {ratio:,} primitive quotients.")
    print(f"Both are primitive for {both:,} of {total:,} unordered distinct pairs.")
    print(f"{len(classes)} signed Frobenius classes at {PRIMES[0]:,}; "
          f"sharp simultaneous maximum {N*len(selected):,}.")
    print(f"Among the original inputs the sharp quotient-only maximum is {N*len(matching):,}.")
    print(f"After adjoining inverses, the sharp quotient-only maximum is {2*N*len(selected):,}.")


if __name__ == "__main__":
    main()
