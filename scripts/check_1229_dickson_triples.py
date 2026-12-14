"""Verify four Dickson triples and the 3201-input criterion without new weights."""
import argparse
import gzip
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

from check_1229_directed_moment import quotient
from check_1229_order_358 import CERT, FLOOR, audit, verify
from check_1229_period_flow import require
from check_1229_period_images import scaled_sums
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import modulus
from check_period_relations import (checked_period_logs, closure, extend_dickson,
                                    read_relations, small_irreducibles)
from period_coordinate import CANDIDATES, DEGREE, coordinate

TRIPLES = [(281, (35, 44, 61)), (645, (23, 38, 42)),
           (695, (7, 32, 46)), (518, (71, 81, 109))]


def shorten(record, rows, masks, previous):
    inputs = set(record["inputs"])-{9917}
    covered = closure(rows, inputs)
    require(len(inputs) == 3201 and previous-covered == {9917, 91046861}, "wrong losses")
    for i, (pair, pivot) in enumerate(zip(TRIPLES, (22124483, 42243345, 121045047, 115448245),
                                          strict=True)):
        added = scaled_sums([pair], masks, rows, covered, constant=False, limit=155)
        require(added == {pivot}, "unexpected pivot")
        if i >= 2:
            known = closure(rows, inputs)
            require(len(known) == 6945+i, "incorrect closure size")
            counts = Counter(p.bit_length()-1 for p in known)
            score, = quotient(counts, record["weights"], floors=(FLOOR,))
            print(i+1, "triples,", len(known), "masks, score", float(score))
            lower = 12269992 if i == 2 else 12270047
            require(Fraction(lower, 10000) < score < Fraction(lower+1, 10000), "wrong score")
    return known


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, nargs="+")
    parser.add_argument("--taps", type=int, nargs=3, default=CANDIDATES["product"])
    parser.add_argument("--projected", action="store_true")
    args = parser.parse_args()
    with gzip.open(CERT) as f:
        record = json.load(f)
    audit(record["windows"])
    small = small_irreducibles()
    pivots = read_relations(small)
    masks = extend_dickson(small, pivots)
    rows, previous = verify(record, masks, pivots)
    covered = shorten(record, rows, masks, previous)
    if args.logs:
        f = modulus(DEGREE, args.taps)
        check_known_order(f)
        logs, given = checked_period_logs("period", args.logs, rows, masks, f, coordinate(f),
                                          KNOWN if args.projected else 1)
        require(covered <= logs.keys(), "incomplete submission")
        print(given, "supplied,", len(logs), "verified. Full order proved for taps", args.taps)


if __name__ == "__main__":
    main()
