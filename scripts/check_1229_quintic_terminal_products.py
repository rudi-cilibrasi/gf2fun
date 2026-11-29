"""Reconstruct and order-check 580 compact products containing Seroussi quintic terminal factors."""

import argparse
import gzip
import hashlib
import json
import subprocess
from collections import Counter
from math import gcd
from pathlib import Path

from check_1229_factor_base_orders import read_table
from check_1229_hermitian_descent import H0, H1, T, element, coefficient_norm
from check_1229_quintic_quadratic_frontier import DIRECT, PENCILS
from check_1229_seroussi_quintic_pencil import require
from check_degree_1229 import COFACTOR, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of

PRODUCTS = DATA / "degree-1229-quintic-terminal-products.json.gz"
EXPECTED = {
    "quartic": {(): 22, (40,): 106, (60,): 116, (80,): 115, (40, 40): 51},
    "direct": {(): 7, (40,): 40, (60,): 56, (80,): 46, (40, 40): 21},
}


def check_membership(path, upstream, targets):
    with gzip.open(upstream, "rt") as inp:
        expected = json.load(inp)["signed_sha256"]
    require(hashlib.sha256(path.read_bytes()).hexdigest() == expected, "wrong signed frontier export")
    found = set()
    with path.open() as src:
        for line in src:
            m, e = map(int, line.split())
            if m in targets and e:
                found.add(m)
    require(found == targets, "one or more target places absent from frontier")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("backend", type=Path, help="compiled scripts/census_1229_factor_base.cpp")
    ap.add_argument(
        "--quartic-frontier", type=Path, help="verify membership against the quartic-source signed export"
    )
    ap.add_argument(
        "--direct-frontier", type=Path, help="verify membership against the direct-source signed export"
    )
    args = ap.parse_args()
    field, _ = read_table()
    with gzip.open(PRODUCTS, "rt") as src:
        data = json.load(src)
    require(set(data) == set(EXPECTED), "wrong frontier names")
    targets = set()
    products = {}
    for name, expected in EXPECTED.items():
        local_targets = set()
        shapes = Counter()
        for phex, mat, decimal_log in data[name]:
            p = int(phex, 16)
            require(p.bit_length() == 41 and p not in targets, "repeated or wrong-degree target")
            local_targets.add(p)
            targets.add(p)
            a, b, d = map(element, mat)
            require(
                a == a.frobenius(10) and d == d.frobenius(10) and a * d != b * b.frobenius(10),
                "invalid nondegenerate Hermitian matrix",
            )
            compact = (a * T + b) * H0 + (b.frobenius(10) * T + d) * H1
            factors = {
                mask_of(f): int(e) for f, e in coefficient_norm(compact).factor()[1] if 20 % f.degree()
            }
            require(
                p in factors and all(e == 1 for e in factors.values()),
                "target or nonlinear multiplicity differs",
            )
            shapes[tuple(sorted(m.bit_length() - 1 for m in factors if m != p))] += 1
            B = polynomial(1)
            for m in factors:
                B *= polynomial(m)
            mask = mask_of(B)
            e = int(decimal_log)
            require(
                mask not in products and 0 <= e < COFACTOR and gcd(e, COFACTOR) == 1,
                "invalid residue or exponent",
            )
            products[mask] = e
        require(shapes == expected, "wrong partner-degree counts")
        export, archive = (
            (args.quartic_frontier, PENCILS) if name == "quartic" else (args.direct_frontier, DIRECT)
        )
        if export:
            check_membership(export, archive, local_targets)
        print(name, len(local_targets), "partner degrees", dict(sorted(shapes.items())), flush=True)
    require(len(products) == len(set(products.values())) == 580, "duplicate projected values")
    text = [" ".join(map(str, (field, *PRIMES)))]
    text.extend(f"{p} {e}" for p, e in products.items())
    proc = subprocess.run(
        [str(args.backend.resolve()), "--residues"],
        input="\n".join(text) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    rows = [tuple(map(int, line.split())) for line in proc.stdout.splitlines()]
    require(
        [p for p, _, _ in rows] == list(products) and all(flag == 0 for _, _, flag in rows),
        "product log or full order failed",
    )
    print("Verified 580 distinct projected logarithms and 580 full-order field values.")


if __name__ == "__main__":
    main()
