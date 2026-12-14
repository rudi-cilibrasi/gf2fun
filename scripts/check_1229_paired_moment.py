"""Test the 3206-input period criterion with signed pairs of unknown irreducibles."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

from check_1229_coset_moment import L, cross
from check_1229_floor_71 import FLOOR, audit
from check_1229_period_3260 import CERT as EXTENSIONS, extend
from check_1229_period_flow import require, schedule
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import DATA, irreducible_counts, modulus
from check_period_relations import (checked_period_logs, closure, extend_dickson,
                                    read_relations, small_irreducibles)
from period_coordinate import CANDIDATES, DEGREE, coordinate

CERT = DATA / "degree-1229-paired-moment.json"
DEGREES = range(15, 65)
SUMS = range(30, 65)


def quotient(counts, weights, pairs):
    """Sum loops and the directed translations for each unlisted polynomial."""
    all_counts = irreducible_counts(64)
    missing = {d: all_counts[d]-counts[d] for d in DEGREES}
    require(min(missing.values()) >= 0, "invalid counts")
    kernel = [0]+[1+sum(d*n for d, n in counts.items() if k % d == 0)
                  for k in range(1, L+1)]
    u = weights[0]
    v = dict(zip(DEGREES, weights[1:1+len(DEGREES)], strict=True))
    w = dict(zip(SUMS, weights[1+len(DEGREES):], strict=True))
    # Each pair has two possible first members.
    sizes = Counter()
    blocks = [(1, u)]+[(2*missing[d], v[d]) for d in DEGREES]
    if pairs:
        for d in DEGREES:
            for e in DEGREES:
                if d+e in SUMS:
                    sizes[d+e] += 2*missing[d]*(missing[e]-(e == d))
        blocks.extend((sizes[s], w[s]) for s in SUMS)
    total = [sum(n*x[i] for n, x in blocks) for i in range(L+1)]
    norm = sum(n*cross(x, x, 0) for n, x in blocks)
    numerator = sum(n*sum(2*kernel[k]*cross(x, x, k) for k in range(1, L+1))
                    for n, x in blocks)
    for d in DEGREES:
        factor = 2*d*missing[d]
        numerator += factor*(cross(u, v[d], d)+cross(v[d], u, d))
        if pairs:
            for e in DEGREES:
                if d+e in SUMS:
                    choices = 2*(missing[e]-(e == d))
                    numerator += factor*choices*(cross(v[e], w[d+e], d)+cross(w[d+e], v[e], d))
    penalty = sum(2*(1+(1 << k))*cross(total, total, k) for k in range(1, L+1))
    return Fraction(FLOOR*numerator-penalty, FLOOR*norm)


def verify(record, masks, pivots):
    inputs = set(record["inputs"])
    require(len(inputs) == 3206 and inputs <= masks and set(record["block"]) <= masks,
            "invalid input list")
    rows = schedule(record, pivots, omitted=513, discarded=204)
    require(len(closure(rows, inputs)) == 6502, "wrong initial coverage")
    extend(json.loads(EXTENSIONS.read_text()), masks, rows)
    covered = closure(rows, inputs)
    require(len(covered) == 6944, "wrong extended coverage")
    counts = Counter(x.bit_length()-1 for x in covered)
    weights = record["weights"]
    require(all(len(row) == L+1 and all(type(x) is int and x >= 0 for x in row)
                for row in weights), "invalid weights")
    single = quotient(counts, weights, False)
    double = quotient(counts, weights, True)
    print("Without pairs and with pairs", float(single), float(double))
    require(single < Fraction(1226305, 1000) and double > Fraction(12270037, 10000),
            "moment comparison failed")
    return rows, covered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, nargs="+")
    parser.add_argument("--taps", type=int, nargs=3, default=CANDIDATES["product"])
    parser.add_argument("--projected", action="store_true")
    args = parser.parse_args()
    record = json.loads(CERT.read_text())
    audit()
    small = small_irreducibles()
    pivots = read_relations(small)
    masks = extend_dickson(small, pivots)
    rows, covered = verify(record, masks, pivots)
    if args.logs:
        f = modulus(DEGREE, args.taps)
        check_known_order(f)
        logs, given = checked_period_logs("period", args.logs, rows, masks, f, coordinate(f),
                                          KNOWN if args.projected else 1)
        require(covered <= logs.keys(), "submission does not cover the certified list")
        print(given, "supplied,", len(logs), "verified. Full order proved for taps", args.taps)


if __name__ == "__main__":
    main()
