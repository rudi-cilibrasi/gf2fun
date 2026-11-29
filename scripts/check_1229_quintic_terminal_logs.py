"""Recover the known contribution to one quintic factor of the Seroussi root.

Pass the decimal mask/exponent file exported by
check_1229_quintic_quadratic_frontier.py.
"""

import argparse
import hashlib
import json
from collections import defaultdict
from math import gcd
from pathlib import Path

from check_1229_factor_base_orders import read_logs
from check_1229_power_images import split_log_table
from check_1229_terminal_census import RECORD, TABLES, catalogue
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial


def verify(frontier, receipts):
    receipt = receipts[hashlib.sha256(frontier.read_bytes()).hexdigest()]
    with frontier.open() as stream:
        terms = dict(tuple(map(int, line.split())) for line in stream)

    modulus, logs = split_log_table()
    logs.update(read_logs(DATA / "degree-1229-linearized-logs.csv.gz"))
    hits = set()
    for _, path, count, digest in TABLES:
        hits.update(mask for mask, _, _ in RECORD.iter_unpack(catalogue(path, count, digest))
                    if mask in terms)
    terminal = {int(mask, 16): int(e) for mask, e in receipt["catalogue_hits"].items()}
    if hits != set(terminal):
        raise ArithmeticError("terminal catalogue intersection differs")

    field = polynomial(modulus)
    base = polynomial(2).pow_mod(KNOWN, field)
    for mask, e in terminal.items():
        value = polynomial(mask)
        if (not 0 <= e < COFACTOR or gcd(e, COFACTOR) != 1
                or value.pow_mod(KNOWN, field) != base.pow_mod(e, field)
                or any(value.pow_mod(GROUP // p, field) == 1 for p in PRIMES)):
            raise ArithmeticError(f"projected logarithm or full-order test failed for {mask:#x}")
    logs.update(terminal)
    known = terms.keys() & logs.keys()
    remaining = terms.keys() - known
    if (len(known) != receipt["known_masks"] or len(remaining) != receipt["remaining_quadratics"]
            or any(p.bit_length() != 41 for p in remaining)):
        raise ArithmeticError("incorrect unresolved factors")
    offset = sum(terms[m] * logs[m] for m in known) % COFACTOR
    if offset != int(receipt["known_contribution_mod_C"]):
        raise ArithmeticError("incorrect aggregate logarithm")

    # Verify the aggregate in the degree-1229 field independently of the log sum.
    products = defaultdict(lambda: polynomial(1))
    for mask in known:
        e = terms[mask]
        products[e] = products[e] * polynomial(mask) % field
    left, right = polynomial(1), polynomial(1)
    for e, product in products.items():
        factor = product.pow_mod(abs(e), field)
        if e > 0:
            right = right * factor % field
        else:
            left = left * factor % field
    if base.pow_mod(offset, field) * left.pow_mod(KNOWN, field) % field != right.pow_mod(KNOWN, field):
        raise ArithmeticError("known factors do not give the claimed projected field value")
    print(f"Verified {len(terminal)} primitive terminal values and the sum of {len(known):,} known logarithms.")
    print(f"The remaining {len(remaining):,} binary masks all have degree 40.")
    value = right * left.xgcd(field)[1] % field
    return {p: terms[p] for p in remaining}, offset, value, field


def compare(first, second):
    unknown_a, log_a, value_a, field = first
    unknown_b, log_b, value_b, other = second
    if field != other or unknown_a == unknown_b:
        raise ValueError("comparison requires the two independent quintic equations")
    for name, e, value in (("first known product", log_a, value_a),
                           ("second known product", log_b, value_b),
                           ("quotient", log_a - log_b, value_a * value_b.xgcd(field)[1] % field)):
        if gcd(e, COFACTOR) != 1 or any(value.pow_mod(GROUP // p, field) == 1 for p in PRIMES):
            raise ArithmeticError(f"{name} failed an order test")
        print(f"The {name} has exact order 2^1229-1.")
    shared = unknown_a.keys() & unknown_b.keys()
    cancel = sum(unknown_a[p] == unknown_b[p] for p in shared)
    remaining = len(unknown_a.keys() | unknown_b.keys()) - cancel
    print(f"{cancel:,} of {len(shared):,} shared factors cancel, leaving {remaining:,} masks in the quotient.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frontier", type=Path)
    parser.add_argument("--compare", type=Path, help="also verify the other signed frontier and the quotient of the known products")
    args = parser.parse_args()
    records = json.loads((DATA / "degree-1229-quintic-terminal-logs.json").read_text())
    receipts = {row["frontier_sha256"]: row for row in records.values()}
    first = verify(args.frontier, receipts)
    if args.compare:
        compare(first, verify(args.compare, receipts))
