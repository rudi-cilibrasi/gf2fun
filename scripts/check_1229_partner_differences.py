"""Compare certified octic-partner offset differences with projected pentanomial roots.

Build with c++ -O3 -march=native -fopenmp scripts/check_1229_partner_differences.cpp
-lntl -o /tmp/partner-differences. Obtain offsets.csv from the --combined
--export-laws option of check_1229_bivariate_partners.py. Run with
uv run --no-project --with numpy --with python-flint==0.9.0 python
scripts/check_1229_partner_differences.py /tmp/partner-differences offsets.csv.
An optional --cache path stores the reproducible sparse trace table between runs.
Add --individuals to compare the 336 field values and 335 nonzero offsets for
all positive odd target multipliers through 1229.
Use --all-shifts for the multiplier-one census of every one-sided Frobenius shift
of the 56,280 offset differences and all 335 ratios with the fixed octic denominator.
"""

import argparse
import csv
import hashlib
import json
import subprocess
import tempfile
from itertools import combinations
from math import gcd
from pathlib import Path

from check_1229_factor_base_orders import read_table
from check_1229_sparse_frobenius import support_table
from check_1229_subspace_partners import OCTIC
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, modulus, polynomial


CACHE_DIGEST = "aaa3a3c076228105ee8055d2dca5a9f0069ae4f0552c24b3a01a6da6784dffee"
LAW_DIGEST = "30a64b2bb4c5b751d94b1754bd4aa6a9ae6682e31a9364f7e8e70b3c4a48cea5"
JOBS = [(0, 63), *((t, 3) for t in (1, 2, 4, 5, 10, 20))]


def read_offsets(path):
    with path.open(newline="") as stream:
        data = csv.DictReader(stream)
        if data.fieldnames != ["mask", "slope", "offset"]:
            raise ValueError("expected mask,slope,offset from the combined verifier")
        rows = [tuple(int(row[k]) for k in data.fieldnames) for row in data]
    offsets = sorted(b for _, _, b in rows)
    digest = hashlib.sha256("".join(f"{p},{s},{b}\n" for p,s,b in sorted(rows)).encode()).hexdigest()
    if (len({p for p, _, _ in rows}) != 336 or (OCTIC, 0, 0) not in rows
            or digest != LAW_DIGEST or any(gcd(a-b, COFACTOR) != 1 for a, b in combinations(offsets, 2))):
        raise ValueError("the exported offsets differ from the certified 336-element family")
    # For every prime p dividing C, 2 has order 1229 modulo p. Its powers
    # exhaust the 1229th roots of unity in the prime field.
    powered = [pow(a, N, COFACTOR) for a in offsets]
    product = 1
    for a, b in combinations(powered, 2):
        product = product*(a-b) % COFACTOR
    if gcd(product, COFACTOR) != 1:
        raise ArithmeticError("some one-sided Frobenius difference is a nonunit")
    return sorted(((p, b) for p, _, b in rows), key=lambda row: row[1])


def write_controls(stream, field):
    roots = json.loads((DATA / "degree-1229-pencil-roots.json").read_text())["roots"]
    print(len(roots), file=stream)
    for i, row in enumerate(roots):
        taps = tuple(sorted((263, 483, row["tap"])))
        mask = int(row["root_hex"], 16)
        if modulus(N, taps).compose_mod(polynomial(mask), field) != 0:
            raise ArithmeticError("incorrect pencil root coordinate")
        reciprocal = tuple(N-d for d in reversed(taps))
        exponent = 1+2*(i%4)
        print(mask, *min(taps, reciprocal), exponent if taps < reciprocal else -exponent, file=stream)


def check_digest(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != CACHE_DIGEST:
        raise ArithmeticError("the projected sparse trace cache differs from the complete census")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("offsets", type=Path)
    parser.add_argument("--cache", type=Path, help="keep or reuse the 20 MB sparse trace cache")
    parser.add_argument("--individuals", action="store_true", help="test the individual values and offsets through multiplier 1229")
    parser.add_argument("--all-shifts", action="store_true", help="compare all 1229 one-sided shifts at target multiplier one")
    args = parser.parse_args()
    if args.individuals and args.all_shifts:
        parser.error("choose --individuals or --all-shifts for this replay")
    offsets = read_offsets(args.offsets)
    field_mask, _ = read_table()
    supports = support_table().T
    if any(gcd(e, GROUP) != 1 for e in range(1, (1230 if args.individuals else 64), 2)):
        raise ArithmeticError("a tested multiplier can change the order")
    with tempfile.TemporaryDirectory() as session, tempfile.TemporaryFile(mode="w+") as stream:
        cache = args.cache or Path(session) / "sparse-traces.bin"
        print(KNOWN, len(supports), file=stream)
        for a, b, c in supports:
            print(a, b, c, file=stream)
        if not cache.exists():
            stream.seek(0)
            with tempfile.TemporaryDirectory(dir=cache.parent) as staging:
                output = Path(staging) / "sparse-traces.bin"
                subprocess.run([args.backend.resolve(), "build", output], stdin=stream, check=True)
                check_digest(output)
                output.replace(cache)
        else:
            check_digest(cache)
        stream.seek(0, 2)
        print(field_mask, COFACTOR, len(offsets), file=stream)
        for mask, beta in offsets:
            print(mask, beta, file=stream)
        print(*PRIMES, file=stream)
        write_controls(stream, polynomial(field_mask))
        print(len(JOBS), file=stream)
        for frobenius, limit in JOBS:
            print(frobenius, limit, file=stream)
        print(1229 if args.individuals else 0, file=stream)
        stream.seek(0)
        mode = "all-shifts" if args.all_shifts else "compare"
        subprocess.run([args.backend.resolve(), mode, cache], stdin=stream, check=True)


if __name__ == "__main__":
    main()
