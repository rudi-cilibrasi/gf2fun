"""Check the full numerical contributions to every conjugate of two sparse roots.

Pass the executable built from check_1229_quaternary_fibre_logs.cpp. An
existing text stream from its conjugates mode can be used with --conjugates.
The SHA-256 of the canonical sparse factorizations is checked in both cases.
"""
import argparse
import json
from collections import defaultdict
from itertools import combinations
from pathlib import Path

from flint import fmpz

from check_1229_quartic_norm_logs import supplements
from check_1229_quaternary_fibre_logs import (
    RECEIPT, ROOTS, catalogue, require, run_backend, sparse_rows_digest, unpack_factors,
)
from check_degree_1229 import COFACTOR, GROUP, N, PRIMES
from check_factor_base import DATA, polynomial


def conjugates(backend, jobs, model, path):
    if path:
        lines = path.read_text().splitlines()
    else:
        source = [model["relative_modulus_packed_hex"], *(model["sparse_root_hex"][s] for s in ROOTS)]
        lines = run_backend(backend, "conjugates", "".join(f"{int(s, 16)}\n" for s in source), jobs)
    rows = {}
    for line in lines:
        typ, j, *v = map(int, line.split())
        require(typ in (0, 1) and 0 <= j < N and (typ, j) not in rows, "invalid conjugate index")
        rows[typ, j] = unpack_factors(v)
    require(len(rows) == 2*N, "incomplete conjugate list")
    return rows


def count_residuals(rows, typ, logs, root, anchor, field):
    # For each u below, the normalized unknown product is precisely root / anchor^u.
    offsets = defaultdict(list)
    single = set()
    for j in range(N):
        factors = rows[typ, j]
        e = sum(m*logs[p] for p, m in factors.items() if p in logs)
        u = e*pow(2, (-j-1) % N, GROUP) % GROUP
        offsets[u].append(j)
        missing = [m for p, m in factors.items() if p not in logs]
        if len(missing) == 1:
            single.add(u)

    residues = {fmpz(u % COFACTOR) for u in offsets}
    require(len(residues) == len(offsets), "distinct offsets coincide modulo the cofactor")
    cofactor = fmpz(COFACTOR)
    product = fmpz(1)
    for x, y in combinations(residues, 2):
        product = product * (x-y) % cofactor
    require(product.gcd(cofactor) == 1, "two offsets share a prime projection in the cofactor")
    excluded = set()
    for p in PRIMES:
        a = anchor.pow_mod(GROUP//p, field)
        r = root.pow_mod(GROUP//p, field)
        excluded.update(u for u in offsets if a.pow_mod(u % p, field) == r)
    return len(offsets), len(offsets[0]), len(excluded), len(single-excluded)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--conjugates", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    receipt = json.loads(RECEIPT.read_text())
    model = next(row for row in json.loads((DATA/"degree-1229-quaternary-models.json").read_text())
                 if row["id"] == 21149)
    logs, _ = catalogue(receipt, args.backend.resolve(), args.jobs, supplements, extensions=(9,))
    require(len(logs) == 53517, "wrong size of the degree-nine fibre catalogue")
    rows = conjugates(args.backend.resolve(), args.jobs, model, args.conjugates)
    require(sparse_rows_digest(rows) == receipt["sparse_rows_sha256"], "wrong sparse factorizations")
    field = polynomial(int(model["binary_modulus_hex"], 16))
    anchor = polynomial(2).pow_mod((1 << N)+1, field)
    for typ, name in enumerate(ROOTS):
        root = polynomial(int(model["sparse_root_hex"][name], 16))
        count, zero, excluded, single = count_residuals(rows, typ, logs, root, anchor, field)
        print(f"{name}: {count} distinct residuals, {zero} zero-offset rows, "
              f"{excluded} failures at known primes, at least {count-excluded-13} primitive. "
              f"{single} surviving residuals have a one-factor presentation.", flush=True)


if __name__ == "__main__":
    main()
