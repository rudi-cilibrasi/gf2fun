"""Check projected-order exclusions for the eleven exceptional pairs and a 19-tap pencil.

Compile scripts/check_1229_order_interval_relations.cpp with NTL and OpenMP.
Give the executable as the positional argument. Its 'log' mode reports actual
field matches at centered exponents after scanning every fingerprint collision.
"""
import argparse
import csv
import json
import re
import subprocess
from collections import Counter
from math import gcd
from pathlib import Path

from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, irreducible, modulus, polynomial
from period_coordinate import mask_of


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def model_inputs(family):
    if family == "exceptions":
        with (DATA / "degree-1229-order-exceptions.csv").open() as handle:
            inputs = [(tuple(int(row[k]) for k in ("a", "b", "c")), int(row["missing_mask"]))
                      for row in csv.DictReader(handle)]
        require(Counter(mask for _, mask in inputs) == {1: 5, 2: 6}, "wrong missing-prime census")
        per_tap = Counter((taps[0], mask) for taps, mask in inputs)
        survivors = 0
        with (DATA / "degree-1229-pentanomial-census.csv").open() as handle:
            for a, row in zip(range(1, N//2+1), csv.DictReader(handle), strict=True):
                full = int(row["all_five"])
                missing = int(row["missing_p1"]), int(row["missing_p2"])
                require(int(row["smallest_tap"]) == a and missing == (per_tap[a, 1], per_tap[a, 2])
                        and int(row["irreducibles"]) == full+sum(missing)
                        and all(int(row[key]) == 0 for key in ("missing_both", "other", "divides_known_part")),
                        f"exceptional inputs do not account for census row {a}")
                survivors += full
        require(survivors == 319572, "incorrect number of full-test survivors")
    else:
        archive = json.loads((DATA / "degree-1229-pencil-roots.json").read_text())
        require(archive["fixed_taps"] == [263, 483], "wrong pencil")
        inputs = [(tuple(sorted([*archive["fixed_taps"], row["tap"]])), 0) for row in archive["roots"]]
        require(len(inputs) == 19, "incomplete pencil")
    require(len({taps for taps, _ in inputs}) == len(inputs), "repeated pentanomial")
    return inputs


def search(backend, field, base, target, bits, planted=None):
    b = bits // 2
    source = f"{mask_of(field)} {mask_of(base)} {mask_of(target)}\n"
    result = subprocess.run([backend, str(b), str(bits-b), "log"], input=source,
                            text=True, capture_output=True, check=True)
    lines = result.stdout.splitlines()
    match = re.fullmatch(r"(\d+) baby interval, (\d+) retained baby steps, (\d+) giant steps, "
                         r"(\d+) Bloom positives, (\d+) equal fingerprints, (\d+) field matches\.", lines[0])
    require(match is not None, "missing interval census")
    babies, retained, giants, positives, equal, exact = map(int, match.groups())
    require((babies, retained, giants) == (1 << b, 1 << b, 1 << (bits-b))
            and exact <= equal <= positives <= giants, "incorrect interval dimensions")
    expected = [] if planted is None else [f"centered logarithm {planted}"]
    require(lines[1:] == expected and exact == len(expected),
            f"unexpected centered field matches: {lines[1:]}")
    return positives, equal


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--family", choices=["exceptions", "pencil", "both"], default="both")
    args = parser.parse_args()
    backend = args.backend.resolve()
    prime_floor = int(json.loads((DATA / "degree-1229-prime-pair-front.json").read_text())["floor"])
    windows = json.loads((DATA / "degree-1229-small-factor-floor.json").read_text())["windows"]
    q_floor = windows[-1]["effective"][1]
    require(q_floor == 124724492279140068 and KNOWN*COFACTOR == GROUP and gcd(KNOWN, COFACTOR) == 1,
            "incorrect cofactor shape data")
    require(KNOWN*prime_floor > 1 << 354, "incorrect bound for the full-test survivors")
    with (DATA / "degree-1229-exception-order-relations.csv").open() as handle:
        census = list(csv.DictReader(handle))
    families = ("exceptions", "pencil") if args.family == "both" else (args.family,)
    planted = False
    for family in families:
        root_bits = 341 if family == "exceptions" else 356
        intervals = 0
        root_bounds = []
        observed_rows = []
        for taps, missing in model_inputs(family):
            field = modulus(N, taps)
            require(irreducible(field), f"reducible pentanomial {taps}")
            x = polynomial(2)
            s = x.pow_mod(KNOWN, field)
            observed = sum(1 << i for i, p in enumerate(PRIMES) if x.pow_mod(GROUP//p, field) == 1)
            require(observed == missing and s != 1, f"wrong components at {taps}")
            known_order = KNOWN // (PRIMES[missing.bit_length()-1] if missing else 1)
            high_p = (1 << root_bits) // known_order
            # A projected order in this interval is a prime p, and p=1+2458*t*q.
            # q>q_floor implies t<=3, while t=2 gives p=5 mod 8.
            require(prime_floor < high_p < min(prime_floor**2, 2**73, 1+4*2458*q_floor),
                    "the small-prime shape reduction is inapplicable")
            # Keep the actual padded coverage of each progression. The only
            # other possibilities are composite d, a larger p, and t >= 4.
            possible_orders = [prime_floor**2, 2**73+1, 1+4*2458*(q_floor+1)]
            for t, residue, stride in ((1, 7, 12), (3, 1, 4)):
                # At t=1, q=3 mod 4 and q=1 mod 3. At t=3, q=1 mod 4.
                low = max(q_floor, (prime_floor-1)//(2458*t)) + 1
                first = low + (residue-low) % stride
                high = (high_p-1)//(2458*t)
                if high < first:
                    possible_orders.append(1+2458*t*first)
                    continue
                count = (high-first)//stride + 1
                bits = (count-1).bit_length()
                possible_orders.append(1+2458*t*(first+stride*(1 << bits)))
                center = first + stride*(1 << (bits-1))
                base = s.pow_mod(2458*t*stride, field)
                target = s.pow_mod((-1-2458*t*center) % COFACTOR, field)
                for q in (first, first+stride*(count-1)):
                    j = (q-center)//stride
                    require(-(1 << (bits-1)) <= j < (1 << (bits-1)) and q == center+stride*j,
                            "progression endpoint lies outside the interval")
                    endpoint = target*s.pow_mod(1+2458*t*q, field) % field
                    require(base.pow_mod(j % COFACTOR, field) == endpoint,
                            "incorrect signed field equation at an endpoint")
                if not planted:
                    for exponent in (-(1 << 19), 400123, (1 << 19)-1):
                        control = base.pow_mod(exponent % COFACTOR, field)
                        search(backend, field, base, control, 20, exponent)
                    planted = True
                positives, equal = search(backend, field, base, target, bits)
                intervals += 1
                observed_rows.append((*taps, t, count, bits//2, bits-bits//2, positives, equal))
                print(f"{taps} t={t} checked {count} admissible positions; "
                      f"{positives} Bloom positives, {equal} equal fingerprints, zero field matches.", flush=True)
            root_bounds.append(known_order*min(possible_orders))
        coefficient = 4 if family == "exceptions" else 3
        common_part = KNOWN // 46703 if family == "exceptions" else KNOWN
        sharp_floor = common_part*(1+coefficient*2458*q_floor)
        require(min(root_bounds) > sharp_floor > 1 << root_bits, "incorrect aggregate order bound")
        columns = ("a", "b", "c", "t", "positions", "baby_bits", "giant_bits", "bloom_positives", "equal_fingerprints")
        expected_rows = [tuple(int(row[key]) for key in columns) for row in census if row["family"] == family]
        require(observed_rows == expected_rows, "interval census differs from the recorded results")
        print(f"{family}: {len(model_inputs(family))} reciprocal pairs exceed 2^{root_bits} "
              f"after {intervals} interval checks.", flush=True)


if __name__ == "__main__":
    main()
