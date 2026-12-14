"""Audit six more P-1 intervals and the directed period moment for 3204 inputs."""
import argparse
import gzip
import json
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from functools import partial
from pathlib import Path

from check_1229_coset_moment import L, cross
from check_1229_floor_71 import END as PREVIOUS, FLOOR as OLD, audit as prior_audit
from check_1229_period_3260 import CERT as EXTENSIONS, extend
from check_1229_period_flow import require, schedule
from check_1229_power_grid import END as GRID
from check_1229_selective_floor import check_partial, replay
from check_1229_semismooth import COFACTOR, STEP, later_base
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import DATA, irreducible_counts, modulus
from check_period_relations import (checked_period_logs, closure, extend_dickson,
                                    read_relations, small_irreducibles)
from period_coordinate import CANDIDATES, DEGREE, coordinate

CERT = DATA / "degree-1229-directed-moment.json.gz"
EDGES = tuple((9622+377*i)*10**14 for i in range(7))
END = 1188414522842765436
FLOOR = 2921122897147517441689
DEGREES = range(15, 71)
SUMS = range(30, 71)


def audit(rows):
    prior_audit()
    require(len(rows) == 6, "missing window")
    base = later_base(10**15)
    end = PREVIOUS
    for i, row in enumerate(rows):
        lo, hi = check_partial(row, base, *EDGES[i:i+2])
        require(lo <= end+1 and end < hi, "gap in prime coverage")
        require(Counter(p for _, p in row["excluded"]) == {3: 44, 5: 11}
                and len(row["selected"]) == 33 and row["parameters"][0] == 2119382265,
                "wrong wheel or block counts")
        end = hi
    require(end == END < 3*GRID and FLOOR == 1+STEP*END < 2**75, "invalid new bound")
    require((KNOWN*FLOOR)**100 > 2**35778, "order bound")
    for b, k in ((74, 8), (77, 11), (80, 12), (87, 13)):
        require((FLOOR+1)**(k-1)*2**(b*(14-k)) > COFACTOR, "factor count bound")
    print("Verified 198 additional products. Prime floor", FLOOR)


def quotient(counts, weights, *, floors=(OLD, FLOOR)):
    total_counts = irreducible_counts(70)
    m = {d: total_counts[d]-counts[d] for d in DEGREES}
    require(min(m.values()) >= 0, "negative missing count")
    sizes = {(0, 0): 1}
    for sign in (1, -1):
        for d in DEGREES:
            sizes[sign, d] = m[d]
    for sign in (2, -2, 0):
        for j in SUMS:
            pairs = sum(m[d]*(m[j-d]-(2*d == j)) for d in range(15, j-14))
            require(pairs % 2 == 0, "nonintegral unordered pair count")
            sizes[sign, j] = pairs if sign == 0 else pairs//2
    vectors = dict(zip(sizes, weights, strict=True))
    require(all(len(x) == L+1 and all(type(i) is int and i >= 0 for i in x)
                for x in weights), "invalid weight")
    total = [sum(n*vectors[k][i] for k, n in sizes.items()) for i in range(L+1)]
    norm = sum(n*cross(vectors[k], vectors[k], 0) for k, n in sizes.items())
    require(norm > 0, "zero norm")
    kernel = [0]+[1+sum(d*n for d, n in counts.items() if k % d == 0)
                  for k in range(1, L+1)]
    loops = sum(n*sum(2*kernel[k]*cross(vectors[j], vectors[j], k) for k in range(1, L+1))
                for j, n in sizes.items())
    edges = 0
    for d in DEGREES:
        def link(a, b):
            return cross(vectors[a], vectors[b], d)
        edges += 2*d*m[d]*(link((0, 0), (1, d))+link((-1, d), (0, 0)))
        for e in range(15, 71-d):
            j = d+e
            edges += 2*d*m[d]*(m[e]-(d == e))*(
                link((1, e), (2, j))+link((-2, j), (-1, e))+
                link((-1, e), (0, j))+link((0, j), (1, e)))
    penalty = sum(2*(1+(1 << k))*cross(total, total, k) for k in range(1, L+1))
    return tuple(Fraction(J*(loops+edges)-penalty, J*norm) for J in floors)


def verify(record, masks, pivots):
    inputs = set(record["inputs"])
    require(len(inputs) == 3204 and inputs <= masks and set(record["block"]) <= masks,
            "invalid input list")
    rows = schedule(record, pivots, omitted=516, discarded=205)
    require(len(closure(rows, inputs)) == 6499, "wrong initial coverage")
    extend(json.loads(EXTENSIONS.read_text()), masks, rows)
    covered = closure(rows, inputs)
    require(len(covered) == 6941, "wrong extended coverage")
    counts = Counter(x.bit_length()-1 for x in covered)
    old, new = quotient(counts, record["weights"])
    print("3204 inputs, 6941 covered. Old and new scores", float(old), float(new))
    require(old < Fraction(1226779, 1000) and
            Fraction(12273455, 10000) < new < Fraction(12273456, 10000), "score outside bounds")
    return rows, covered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="repeat the six new GMP-ECM runs")
    parser.add_argument("--ecm", type=Path, default=Path("ecm"))
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--logs", type=Path, nargs="+")
    parser.add_argument("--taps", type=int, nargs=3, default=CANDIDATES["product"])
    parser.add_argument("--projected", action="store_true")
    args = parser.parse_args()
    with gzip.open(CERT) as f:
        record = json.load(f)
    audit(record["windows"])
    if args.replay:
        work = partial(replay, args=args, base=later_base(10**15), archive=record["windows"],
                       full_count=0, edges=EDGES)
        with ThreadPoolExecutor(args.workers) as pool:
            list(pool.map(work, range(6)))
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
