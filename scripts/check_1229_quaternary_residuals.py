"""Verify primitive residual counts after deleting known factors of actual sparse conjugates.

Compile check_1229_quaternary_residuals.cpp with NTL and GMP and pass its
executable as the positional argument. --regenerate takes the upstream
check_1229_quaternary_fibre_logs.cpp backend to refactor all 2,458 conjugates.
--log-table accepts the CSV produced by that upstream verifier's --export-logs.
"""

import argparse
from collections import Counter, defaultdict
import csv
from itertools import product
import gzip
import json
from math import gcd
import os
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx

from check_1229_quaternary_fibre_logs import (
    C, CANDIDATES, DATA, DEGREE, GROUP, K, NORM, PRIMES, RECEIPT, ROOTS, absolute_value,
    degree, polynomial, require, run_backend, sparse_rows_digest, unpack_factors,
)


def read_archive(receipt):
    with gzip.open(DATA / "degree-1229-quaternary-residuals.json.gz", "rt") as source:
        archive = json.load(source)
    logs = {int(mask, 16): int(e) for mask, e in archive["logs"]}
    require(len(logs) == len(archive["logs"]) == 774, "invalid norm logarithm table")
    rows = {}
    for index, factors in enumerate(archive["conjugates"]):
        terms = {int(mask, 16): m for mask, m in factors}
        require(len(terms) == len(factors) and all(m >= 1 for m in terms.values()),
                "invalid factor multiplicities")
        rows[divmod(index, DEGREE)] = terms
    require(len(rows) == 2*DEGREE and sparse_rows_digest(rows) == receipt["sparse_rows_sha256"],
            "conjugates differ from the complete upstream factor census")
    new = {int(row["mask"], 16) for row in receipt["actual"]}
    # The two original tables contain all irreducibles whose degree divides 9 or 10.
    used = {p for factors in rows.values() for p in factors
            if 9 % degree(p) == 0 or 10 % degree(p) == 0 or p in new}
    require(used == logs.keys(), "incorrect classification of known conjugate factors")
    return logs, rows, new


def check_projections(backend, model, logs, rows, jobs):
    ids = {p: i for i, p in enumerate(sorted(logs))}
    parts = [[int(model[key], 16) for key in ("binary_modulus_hex", "constant_generator_hex")]
             + [K, C, *PRIMES],
             [len(ids), *(int(model["sparse_root_hex"][name], 16) for name in ROOTS)]]
    parts.extend([p, logs[p]] for p in ids)
    for (t, j), factors in sorted(rows.items()):
        removed = [(ids[p], factors[p]) for p in sorted(factors) if p in logs]
        parts.append([t, j, len(removed), *(v for term in removed for v in term)])
    payload = "".join(" ".join(map(str, part))+"\n" for part in parts)
    run = subprocess.run([backend.resolve()], input=payload, capture_output=True, text=True,
                         env=dict(os.environ, OMP_NUM_THREADS=str(jobs)), check=True)
    return {tuple(map(int, line.split())) for line in run.stdout.splitlines()}


def check_discriminant(offsets):
    """For monic F with these roots, the product of F'(u) is its signed discriminant."""
    points = sorted(offsets | {0})
    ring = fmpz_mod_poly_ctx(C)
    polys = [ring([-u, 1]) for u in points]
    while len(polys) > 1:
        parents = [polys[i]*polys[i+1] for i in range(0, len(polys)-1, 2)]
        if len(polys) % 2:
            parents.append(polys[-1])
        polys = parents
    values = polys[0].derivative().multipoint_evaluate(points)
    disc = 1
    for v in values:
        disc = disc*int(v) % C
    require(gcd(disc, C) == 1, "distinct normalized offsets collide modulo a prime of C")


def degree_threshold(rows, nonzero):
    # Equal offsets supply only one class. Keep the best representative of each.
    minima = {}
    for u, d in rows:
        if nonzero and u == 0:
            continue
        minima[u] = min(minima.get(u, d), d)
    return sorted(minima.values())[13]


def analyze(t, logs, rows, new, failures):
    offsets, intact, single, partial = [], [], [], Counter()
    single_any, deletions = [], []
    small = defaultdict(list)
    known_failures = set()
    for j in range(DEGREE):
        factors = rows[t, j]
        ks = sorted(p for p in factors if p in logs)
        new_here = new.intersection(ks)
        require(len(new_here) <= 1 and all(factors[p] == 1 for p in new_here),
                "a row has several new-factor deletions")
        remaining = {p: m for p, m in factors.items() if p not in logs}
        d = max(map(degree, remaining))
        require(all(degree(p) <= d for p in ks), "a retained known factor increases the degree bound")
        count = sum(remaining.values())
        require(len(remaining) > 2 or len(remaining) == count, "repeated factor in a short row")
        z = pow(2, -j-1, C)
        ns = [factors[p] for p in ks]
        for i, exponents in enumerate(product(*(range(m+1) for m in ns))):
            u = z*sum(e*logs[p] for e, p in zip(exponents, ks)) % C
            bad = any((t, j, i, k) in failures for k in range(len(PRIMES)))
            if i and not bad:
                deletions.append((u, d))
            if sum(exponents) == 1:
                single_any.append((u, bad))
            if i:
                require(u != 0, "nonempty deletion has zero offset")
                partial[u] += 1
                if bad:
                    known_failures.add((j, i))
            else:
                require(not bad, "sparse root misses a known prime")
            if sum(exponents) == 1 and any(e and p in new for e, p in zip(exponents, ks)):
                require(not bad, "one-new-factor deletion loses a known prime")
                single.append(u)
            if list(exponents) == ns:
                require(not bad, "complete deletion loses a known prime")
                offsets.append(u)
                intact.append((u, d))
                if count <= 2:
                    small["short"].append((u, d))
                if count == 2:
                    small["pair"].append((u, d))
    check_discriminant(set(partial))
    count = Counter(offsets)
    nonzero = len(count)-1
    require(count[0] + nonzero == DEGREE and len(set(single)) == len(single) == 70,
            "repeated complete or single-new nonzero offset")
    small_counts = tuple((len(small[key]), sum(u == 0 for u, _ in small[key])) for key in ("short", "pair"))
    thresholds = tuple(degree_threshold(group, nonzero_only)
                       for group in (intact, small["pair"]) for nonzero_only in (False, True))
    require(len(single_any) == len({u for u, _ in single_any}), "repeated single-deletion offset")
    require((len(single_any), sum(bad for _, bad in single_any)) == ((2670, 1), (2624, 0))[t],
            "wrong census of single deletions")
    require(degree_threshold(deletions, True) == (300, 309)[t], "wrong partial-deletion degree threshold")
    return (count[0], nonzero, small_counts, thresholds, sum(partial.values()), len(partial),
            Counter(partial.values()), len(known_failures))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--regenerate", type=Path, help="regenerate the complete factor census with NTL")
    parser.add_argument("--log-table", type=Path, help="cross-check the upstream combined CSV export")
    args = parser.parse_args()
    require(args.jobs >= 1, "invalid thread count")
    receipt = json.loads(RECEIPT.read_text())
    model = next(row for row in json.loads((DATA/"degree-1229-quaternary-models.json").read_text())
                 if row["id"] == 21149)
    modulus = polynomial(int(model["binary_modulus_hex"], 16))
    for name in ROOTS:
        r = polynomial(int(model["sparse_root_hex"][name], 16))
        taps = (*CANDIDATES[name], DEGREE)
        require(1 + sum((r.pow_mod(i, modulus) for i in taps), polynomial(0)) == 0,
                "incorrect sparse root in the absolute field model")
    # Independent FLINT computation at the one exceptional deletion.
    root = polynomial(int(model["sparse_root_hex"]["product"], 16))
    omega = polynomial(int(model["constant_generator_hex"], 16))
    removed = absolute_value(0x1f, omega, modulus).pow_mod(NORM, modulus)
    residual = (root.pow_mod(1 << 807, modulus)*removed.pow_mod(GROUP-1, modulus)) % modulus
    require([p for p in PRIMES if residual.pow_mod(GROUP//p, modulus) == 1] == [36871],
            "FLINT disagrees with the exceptional deletion")
    logs, rows, new = read_archive(receipt)
    if args.regenerate:
        source = [model["relative_modulus_packed_hex"], *(model["sparse_root_hex"][name] for name in ROOTS)]
        lines = run_backend(args.regenerate.resolve(), "conjugates",
                            "".join(f"{int(v, 16)}\n" for v in source), args.jobs)
        rebuilt = {}
        for line in lines:
            typ, j, *values = map(int, line.split())
            rebuilt[typ, j] = unpack_factors(values)
        require(len(lines) == len(rows) and rebuilt == rows, "refactored conjugates differ")
    if args.log_table:
        with args.log_table.open(newline="") as source:
            used = {p: int(row["exponent"]) for row in csv.DictReader(source)
                    if (p := int(row["mask"], 0)) in logs}
        require(used == logs, "upstream logarithms differ")
    failures = check_projections(args.backend, model, logs, rows, args.jobs)
    require(failures == {(0, 806, 2, 0)}, "unexpected prime-index failure")
    special = sorted(rows[0, 806].keys() & logs.keys())
    require(special == [0x1f, 0x462b3] and all(rows[0, 806][p] == 1 for p in special),
            "wrong deletion at the exceptional row")
    print("Prime-index failures (root, conjugate, submultiset index, prime index):", sorted(failures))
    expected = [
        (117, 1112, ((63, 5), (54, 4)), (341, 341, 970, 978), 11159, 11066, {1: 10973, 2: 93}),
        (131, 1098, ((65, 8), (58, 7)), (348, 350, 891, 911), 10850, 10757, {1: 10664, 2: 93}),
    ]
    for t, name in enumerate(ROOTS):
        result = analyze(t, logs, rows, new, failures)
        require(result[:-1] == expected[t], "unexpected partition of deletion choices")
        zero, nz, small, thresholds, total, distinct, weights, bad = result
        print(f"{name}: complete-deletion primitive count in [{nz-12}, {nz}] for an imprimitive root, "
              f"[{DEGREE-13}, {DEGREE}] for a primitive root.")
        print(f"  At least {small[0][0]-small[0][1]-12} of {small[0][0]} one/two-factor products and "
              f"{small[1][0]-small[1][1]-12} of {small[1][0]} two-factor products are primitive.")
        print(f"  Fourteen-offset degree thresholds including/excluding zero: {thresholds}.")
        print(f"  {total} nonempty deletions, {distinct} offsets, {weights[2]} double classes, "
              f"{bad} known-prime failures; at least {total-26-bad} primitive products.")
        print("  At least 57 of the 70 one-new-factor deletions are primitive (58 for an imprimitive root).")


if __name__ == "__main__":
    main()
