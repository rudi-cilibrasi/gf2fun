"""Verify calibrated native one-place equations and balanced binary pencils for both sparse roots.

Build with g++ -O3 -std=c++17 scripts/check_1229_native_sparse_targets.cpp -lntl -lgmp -o native-targets,
then run this driver with ./native-targets using python-flint.
The input archive contains ordinary binary masks in the native coordinate t.
"""
import argparse
import gzip
import json
import subprocess
from collections import Counter
from math import gcd
from pathlib import Path

from check_1229_native_norm_transfer import native_field, native_logarithms
from check_degree_1229 import GROUP, PRIMES
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import CANDIDATES, coordinate, mask_of


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify(record, backend):
    old = next(row for row in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
               if row["q"] == 1024)
    expressions = json.loads((DATA / "degree-1229-quadratic-frobenius.json").read_text())["sparse_in_period_hex"]
    old_mask = int(old["modulus_hex"], 16)
    field_mask = int(record["field"], 16)
    require(native_field(old_mask) == field_mask, "incorrect transformed generator modulus")
    field = polynomial(field_mask)
    period = coordinate(field)
    require(mask_of(period) == int(record["period"], 16), "incorrect native Gauss period")
    logs = native_logarithms()
    t = polynomial(2)
    generator = 1 + t.xgcd(field)[1] % field
    for key, exponent in record["extra"].items():
        mask, e = int(key), int(exponent, 16)
        require(mask == 11 and mask not in logs and 0 <= e < GROUP and
                pow(generator, e, field) == polynomial(mask), "incorrect supplementary scalar log")
        logs[mask] = e
    require(gcd(logs[2], GROUP) == 1, "native coordinate is not primitive")
    values = [field_mask, old_mask, *(GROUP // p for p in PRIMES)]
    for name in ("seroussi", "product"):
        root = record["roots"][name]
        r = polynomial(int(root["root"], 16))
        from_period = polynomial(int(expressions[name], 16)).compose_mod(period, field)
        require(r == from_period and modulus(1229, CANDIDATES[name]).compose_mod(r, field) == 0,
                "incorrect native sparse root")
        rows = root["places"]
        values.extend([mask_of(r), int(old["sparse_root_hex"][name], 16), len(rows)])
        intercepts = []
        profile = Counter()
        for row in rows:
            mask = int(row["prime"], 16)
            j, e = row["j"], int(row["exp"], 16)
            require(0 <= j < 1229 and 0 < e < GROUP and gcd(e, GROUP) == 1, "invalid Frobenius or exponent")
            positive, negative = polynomial(1), polynomial(1)
            total = 0
            factors = row["factors"]
            require(factors == sorted(factors) and len({k for k, m in factors}) == len(factors),
                    "repeated or unordered scalar factor")
            for k, m in factors:
                require(k in logs and m != 0, "uncalibrated scalar factor")
                total += m * logs[k]
                if m > 0:
                    positive *= polynomial(k) ** m
                else:
                    negative *= polynomial(k) ** (-m)
            require(total % GROUP == e, "incorrect scalar log")
            intercept = e * pow(2, -j, GROUP) % GROUP
            require(all(gcd(intercept - other, GROUP) == 1 for other in intercepts),
                    "a pair of normalized offsets has nonunit difference")
            intercepts.append(intercept)
            profile[(mask.bit_length()-1)//20] += 1
            values.extend((j, mask, mask_of(positive), mask_of(negative), e))
        require(len(root["balanced"]) == 2, "two balanced equations required")
        for pair in root["balanced"]:
            require(len(pair["lines"]) == 2, "two pencil indices required")
            values.extend((int(pair["numerator"], 16), int(pair["denominator"], 16), *pair["lines"]))
        expected = {'seroussi': {58: 1, 59: 18, 60: 100}, 'product': {59: 24, 60: 70}}
        require(dict(profile) == expected[name], "incorrect single-place census")
        print(f"{name} has {len(rows)} primitive offsets with unit pairwise differences and "
              f"relative-degree profile {dict(sorted(profile.items()))}.", flush=True)
    subprocess.run([backend.resolve()], input="\n".join(map(str, values))+"\n", text=True, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--receipt", type=Path, default=DATA / "degree-1229-native-sparse-targets.json.gz")
    args = parser.parse_args()
    with gzip.open(args.receipt, "rt") as stream:
        verify(json.load(stream), args.backend)
