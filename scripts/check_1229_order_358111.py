"""Check the order bound 2^358.111 and the 3201-input criterion in degree 1229."""
import argparse
import gzip
import json
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from functools import partial
from pathlib import Path

from check_1229_order_358 import (CERT as PRIOR, END as PREVIOUS, FLOOR as OLD,
                                  audit as prior_audit, quotient)
from check_1229_period_3260 import CERT as EXTENSIONS, extend
from check_1229_period_flow import require, schedule
from check_1229_period_images import CERT as IMAGES, images
from check_1229_power_grid import END as GRID
from check_1229_selective_floor import check_partial, replay
from check_1229_semismooth import COFACTOR, STEP, later_base
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import DATA, modulus
from check_period_relations import (checked_period_logs, closure, extend_dickson,
                                    read_relations, small_irreducibles)
from period_coordinate import CANDIDATES, DEGREE, coordinate

CERT = DATA / "degree-1229-order-358111.json.gz"
EDGES = tuple((9622+377*i)*10**14 for i in range(12, 15))
END = 1490014525841830206
FLOOR = 3662455704519218646349


def audit(rows):
    with gzip.open(PRIOR) as f:
        prior_audit(json.load(f)["windows"])
    require(len(rows) == 2, "missing interval")
    base = later_base(10**15)
    end = PREVIOUS
    for i, row in enumerate(rows):
        lo, hi = check_partial(row, base, *EDGES[i:i+2])
        require(lo <= end+1 and end < hi, "interval gap")
        require(Counter(p for _, p in row["excluded"]) == {3: 44, 5: 11}
                and len(row["selected"]) == 33 and row["parameters"][0] == 2119382265,
                "unexpected wheel or counts")
        end = hi
    require(end == END < 3*GRID and FLOOR == 1+STEP*END < 2**75, "bad floor")
    require((KNOWN*FLOOR)**1000 > 2**358111, "order bound")
    for b, k in ((73, 5), (74, 9), (75, 10), (76, 11), (78, 12), (83, 13)):
        require((FLOOR+1)**(k-1)*2**(b*(14-k)) > COFACTOR, "bad multiplicity bound")
    threshold = 1+24*STEP*GRID
    require(threshold < 2**75 and (FLOOR+1)**9*threshold**4 > COFACTOR, "two-sided count")
    print("66 more unit products. Prime floor", FLOOR, "order above 2^358.111")


def verify(record, masks, pivots):
    inputs = set(record["inputs"])
    require(len(inputs) == 3201 and inputs <= masks and set(record["block"]) <= masks,
            "invalid input list")
    rows = schedule(record, pivots, omitted=513, discarded=204)
    require(len(closure(rows, inputs)) == 6490, "initial count")
    extend(json.loads(EXTENSIONS.read_text()), masks, rows)
    before = closure(rows, inputs)
    require(len(before) == 6932, "extended count")
    with gzip.open(IMAGES) as f:
        added = images(json.load(f)["images"], masks, rows, before)
    covered = closure(rows, inputs)
    require(covered == before | added, "substitution mismatch")
    counts = Counter(x.bit_length()-1 for x in covered)
    old, new = quotient(counts, record["weights"], floors=(OLD, FLOOR))
    print(len(inputs), "inputs,", len(covered), "covered. Scores", float(old), float(new))
    require(old < 1227 and Fraction(12271016, 10000) < new < Fraction(12271017, 10000),
            "wrong scores")
    return rows, covered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="regenerate the two new windows")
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
            list(pool.map(work, range(2)))
    small = small_irreducibles()
    pivots = read_relations(small)
    masks = extend_dickson(small, pivots)
    rows, covered = verify(record, masks, pivots)
    if args.logs:
        f = modulus(DEGREE, args.taps)
        check_known_order(f)
        logs, given = checked_period_logs("period", args.logs, rows, masks, f, coordinate(f),
                                          KNOWN if args.projected else 1)
        require(covered <= logs.keys(), "incomplete submission")
        print(given, "supplied,", len(logs), "verified. Full order proved for taps", args.taps)


if __name__ == "__main__":
    main()
