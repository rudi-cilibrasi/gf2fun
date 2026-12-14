"""Check four P-1 continuations and the 3198-input period certificate.

Use --replay to regenerate the four prefixes with GMP-ECM 7.0.5.
"""
import argparse
import gzip
import json
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path

from check_1229_order_358376 import (
    CERT as PREVIOUS, COFACTOR, DATA, PRIOR, STEP, U, V as START, audit as earlier,
    check_row, later_base, replay, require, residues, single,
)
from check_1229_period_graph import bounds, example, graph, validate
from check_degree_1229 import GROUP, KNOWN, check_known_order
from check_factor_base import irreducible, modulus
from check_period_relations import checked_period_logs
from period_coordinate import CANDIDATES, DEGREE, coordinate

CERT = DATA / "degree-1229-order-358493.json.gz"
V = 1942414523982280566
FLOOR = 4774454899948445631229


def audit(windows, base):
    end = START
    require(len(windows) == 4, "missing continuation")
    for i, row in enumerate(windows, 30):
        lo, hi = check_row(i, row, base)
        require(lo <= end+1 and end < hi, "gap in coverage")
        end = hi
        print("Window", i, lo, hi)
    require(end == V < 3*U and FLOOR == 1+STEP*V < 2**75, "wrong endpoint")
    require((KNOWN*FLOOR)**1000 > 2**358493, "order check")
    for b, k in ((73, 7), (74, 10), (75, 11), (76, 12), (79, 13)):
        require((FLOOR+1)**(k-1)*2**(b*(14-k)) > COFACTOR, "multiplicity bound")
    print("All 196 additional products checked. Survivor order above 2^358.493")


def lists(args, prior):
    inputs, _, rows, eligible = single(prior)
    core, optional, edges, bases, counts = graph(inputs, eligible, rows)
    caps = bounds(counts, FLOOR)
    require(caps[3199] < caps[3198] < FLOOR < caps[3197] < FLOOR**2
            and GROUP**1000 > caps[3197]**1000 << 1156800, "index comparison")
    if args.list:
        selected = set(map(int, args.list.read_text().split()))
    else:
        selected = example(core, optional, edges, args.size, args.mixed)
    validate(selected, core, optional, edges, bases)
    print(len(selected), "masks, maximum degree", max(map(int.bit_length, selected))-1)
    if args.export:
        args.export.write_text("".join(f"{x}\n" for x in sorted(selected)))
    if args.logs:
        require(len(set(args.taps)) == 3 and all(0 < i < DEGREE for i in args.taps),
                "invalid taps")
        f = modulus(DEGREE, args.taps)
        require(irreducible(f), "reducible candidate")
        check_known_order(f)
        logs, given = checked_period_logs("period", args.logs, {}, selected, f, coordinate(f),
                                          KNOWN if args.projected else 1)
        require(selected == logs.keys(), "incomplete logarithms")
        print(given, "logarithms verified for", args.taps)
        print("Full order proved" if caps[len(selected)] < FLOOR else "Index one or prime")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--ecm", type=Path, default=Path("ecm"))
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--size", type=int, choices=[3197, 3198, 3199], default=3198)
    parser.add_argument("--mixed", action="store_true", help="use degree 26 and 52 edges")
    parser.add_argument("--list", type=Path, help="check a custom list instead of the example")
    parser.add_argument("--export", type=Path)
    parser.add_argument("--logs", type=Path, nargs="+")
    parser.add_argument("--projected", action="store_true")
    parser.add_argument("--taps", type=int, nargs=3, default=CANDIDATES["product"])
    args = parser.parse_args()
    with gzip.open(PRIOR) as stream:
        prior = json.load(stream)
    base = later_base(10**15)
    with gzip.open(PREVIOUS) as stream:
        earlier(json.load(stream)["windows"], prior, base)
    residues()
    with gzip.open(CERT) as stream:
        windows = json.load(stream)["windows"]
    audit(windows, base)
    if args.replay:
        archive = dict(enumerate(windows, 30))
        work = partial(replay, args=args, base=base, archive=archive)
        with ThreadPoolExecutor(args.workers) as pool:
            list(pool.map(work, archive))
    lists(args, prior)


if __name__ == "__main__":
    main()
