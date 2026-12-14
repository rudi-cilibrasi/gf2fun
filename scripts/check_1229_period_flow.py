"""Check a period-log schedule, its exact moment and a lower bound by integral flow."""
import argparse
import gzip
import json
import struct
from collections import Counter
from fractions import Fraction
from math import ceil
from pathlib import Path

from check_1229_floor_70 import DATA as ARCHIVE, FLOOR, audit
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import DATA, modulus, moment_bound
from check_period_relations import (ORDER, checked_period_logs, closure, extend_dickson,
                                    insert, read_relations, small_irreducibles)
from period_coordinate import CANDIDATES, DEGREE, coordinate

CERT = DATA / "degree-1229-period-flow.json"
FLOW = CERT.with_suffix(".bin.gz")
SCALE, PRICE = 10**6, 241690


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def schedule(record, pivots, *, omitted=419, discarded=168):
    block, omit = set(record["block"]), set(record["omit"])
    require(len(block) == 1097 and all(x.bit_length() == 16 for x in block)
            and omit < block and len(omit) == omitted, "invalid degree-15 block")
    tag = 1 << 33
    rows = {}
    for p in sorted(block & pivots.keys()):
        row = {x+tag if x in omit else x: a for x, a in pivots[p].items()}
        require(insert(row, rows, ORDER, fixed_x=False), "nonunit or dependent pivot")
    result = {x: r for x, r in pivots.items() if x not in block}
    result.update((x, r) for x, r in rows.items() if x < tag)
    require(len(rows) == 436 and len(result) == 11029-discarded
            and all(max(r) == x and r[x] == 1 for x, r in result.items()), "bad schedule")
    return result


def score(masks, weights, floor=FLOOR):
    return moment_bound(Counter(x.bit_length()-1 for x in masks), floor, len(weights)-1, weights=weights)


def network(masks, rows, weights, floor=FLOOR):
    index = {x: 2*i for i, x in enumerate(sorted(masks))}
    source = 2*len(masks)
    base = score([], weights, floor)
    costs = {d: ceil(SCALE*(score([1 << d], weights, floor)-base))
             for d in {x.bit_length()-1 for x in masks}}
    for x, i in index.items():
        yield source, i, costs[x.bit_length()-1]
        yield i, i+1, PRICE
        if x in rows:
            for y in sorted(rows[x].keys()-{x}):
                yield i+1, index[y], 10**8
        else:
            yield i+1, source+1, 10**8


def dual(masks, rows, weights, *, floor=FLOOR, path=FLOW, limit=3263):
    source = 2*len(masks)
    balance = [0]*(source+2)
    total = 0
    with gzip.open(path, "rb") as stream:
        values = struct.iter_unpack("<I", stream.read())
    for (u, v, cap), (amount,) in zip(network(masks, rows, weights, floor), values, strict=True):
        require(amount <= cap, "flow exceeds capacity")
        balance[u] -= amount
        balance[v] += amount
        if u == source:
            total += cap
    require(not any(balance[:source]) and balance[-1] == -balance[source], "unbalanced flow")
    bound = score([], weights, floor) + Fraction(total-balance[-1]+limit*PRICE, SCALE)
    print(total, balance[-1], float(bound))
    require(bound < 1227, "flow bound too weak")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, nargs="+")
    parser.add_argument("--taps", type=int, nargs=3, default=CANDIDATES["product"])
    parser.add_argument("--projected", action="store_true")
    args = parser.parse_args()
    record = json.loads(CERT.read_text())
    weights, supplied = record["weights"], set(record["inputs"])
    require(len(weights) == 158, "invalid moment length")
    audit(json.loads(ARCHIVE.read_text()))
    small = small_irreducibles()
    pivots = read_relations(small)
    masks = extend_dickson(small, pivots)
    rows = schedule(record, pivots)
    require(set(record["block"]) <= masks and len(masks) == 22970
            and len(supplied) == 3264 and supplied <= masks, "invalid masks")
    covered = closure(rows, supplied)
    value = score(covered, weights)
    require(len(covered) == 6602 and value > Fraction(12270415, 10000), "insufficient score")
    print("3264 supplied, 6602 covered, score", float(value))
    dual(masks, rows, weights)
    if args.logs:
        f = modulus(DEGREE, args.taps)
        check_known_order(f)
        logs, given = checked_period_logs("period", args.logs, rows, masks, f, coordinate(f),
                                          KNOWN if args.projected else 1)
        actual = score(logs, weights)
        print(given, "supplied,", len(logs), "verified, score", float(actual))
        if actual > DEGREE-2:
            print("Full order proved for taps", args.taps)


if __name__ == "__main__":
    main()
