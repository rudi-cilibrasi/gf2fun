"""Verify the 3260-mask Gauss-period test and its integral flow bound."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

from check_1229_floor_71 import FLOOR, audit
from check_1229_period_flow import dual, require, schedule, score
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import DATA, irreducible, modulus, polynomial
from check_period_relations import (ORDER, checked_period_logs, closure, extend_dickson,
                                    insert, read_relations, small_irreducibles)
from period_coordinate import CANDIDATES, DEGREE, coordinate, frobenius_indices, mask_of

CERT = DATA / "degree-1229-period-3260.json"


def extend(record, masks, rows):
    """Factor only the requested Dickson compositions and check every new rule."""
    indices = frobenius_indices(DEGREE)
    x = polynomial(2)
    dickson = [polynomial(0), x]
    for _ in range(2, 48):
        dickson.append(x*dickson[-1]+dickson[-2])
    sizes = Counter()
    require({int(k): len(v) for k, v in record["extensions"].items()}
            == {3: 384, 5: 55, 37: 2, 47: 1}, "wrong extension counts")
    for name, sources in record["extensions"].items():
        k = int(name)
        for source in sources:
            require(source in masks, "unknown source")
            composed = polynomial(source)(dickson[k])
            product = polynomial(1)
            row = {}
            for f, e in composed.factor()[1]:
                product *= f**e
                row[mask_of(f)] = e
            y = max(row)
            require(product == composed and row.keys()-masks == {y} and y > source
                    and irreducible(polynomial(y)), "invalid extension")
            row[source] = row.get(source, 0) - (1 << indices[k])
            require(insert(row, rows, ORDER, fixed_x=False) and y in rows, "missing pivot")
            sizes[y.bit_length()-1] += 1
            masks.add(y)
    require(sizes == {18: 1, 23: 1, 33: 62, 36: 168, 39: 210}, "wrong degree counts")


def verify(record, masks, pivots):
    weights = record["weights"]
    supplied = set(record["inputs"])
    require(len(weights) == 160 and len(supplied) == 3260 and supplied <= masks
            and set(record["block"]) <= masks, "invalid inputs")
    rows = schedule(record, pivots, omitted=426, discarded=171)
    require(len(closure(rows, supplied)) == 6589, "incorrect initial coverage")
    extend(record, masks, rows)
    covered = closure(rows, supplied)
    value = score(covered, weights, FLOOR)
    require(len(covered) == 7031 and len(masks) == 23412 and len(rows) == 11300
            and value > Fraction(12270061, 10000), "insufficient coverage")
    print("3260 supplied, 7031 covered, score", float(value))
    dual(masks, rows, weights, floor=FLOOR, path=CERT.with_suffix(".bin.gz"), limit=3259)
    return rows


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
    rows = verify(record, masks, pivots)
    if args.logs:
        f = modulus(DEGREE, args.taps)
        check_known_order(f)
        logs, given = checked_period_logs("period", args.logs, rows, masks, f, coordinate(f),
                                          KNOWN if args.projected else 1)
        actual = score(logs, record["weights"], FLOOR)
        print(given, "supplied,", len(logs), "verified, score", float(actual))
        if actual > DEGREE-2:
            print("Full order proved for taps", args.taps)


if __name__ == "__main__":
    main()
