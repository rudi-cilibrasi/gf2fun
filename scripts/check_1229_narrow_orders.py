"""Check the three new order prefixes and the narrow prime-order range.

Pass --replay with --ecm to recompute the 49 evaluation products per window.
"""
import argparse
import gzip
import json
from math import gcd, lcm, prod
from pathlib import Path

from check_1229_period_gap import (
    OMITTED, QFACTORS, SHAPE, check_row, evaluation_sets, multipliers,
    replay, signed_orders,
)
from check_1229_ranked import C, KNOWN, STEP, U, V as PREVIOUS, require

CERT = Path(__file__).resolve().parents[1]/"data"/"degree-1229-narrow-orders.json.gz"
V = 3111114523417208526
J = 1+STEP*3*U


def verify(args):
    base = pow(3, STEP*lcm(*range(1, 3843)), C)
    with gzip.open(CERT) as f:
        rows = dict(enumerate(json.load(f), 62))
    require(len(rows) == 3, "prefix count")
    end = PREVIOUS
    for i, row in rows.items():
        lo, hi = check_row(i, row, base)
        require(lo <= end+1 <= hi, "interval overlap")
        end = hi
        if args.replay:
            replay(i, args=args, base=base, archive=rows)
        print(i, lo, hi)
    require(end == V, "endpoint")


def bounds():
    wheel, _, size, count = SHAPE
    first, shifts = evaluation_sets(wheel, count)
    residues = {0}
    for group in first:
        residues = {(a+b) % 15 for a in residues for b in group}
    require(wheel % 15 == 0 and prod(map(len, first)) == size and len(shifts) == count,
            "shape")
    require({2*(s-a) % 15 for s in shifts[49:] for a in residues} == OMITTED
            and all(gcd(1+STEP*q, 15) > 1 for q in OMITTED), "residues")
    require(PREVIOUS < 3*U < V < 4*U and STEP == 2458 and J == 7373369697156018593965,
            "prime bound")
    require((KNOWN*J)**1000 > 2**359120 and (KNOWN*J**2)**1000 > 2**431763
            and (KNOWN*C)**1000 < 2**429930*J**11000, "survivors")
    require((KNOWN*(1+STEP*V))**1000 > 2**359173 and
            1+STEP*9*U < min(J**2, 2**76), "prime range")
    qclasses = [r for r in range(60) if r % 15 in OMITTED and gcd(r, 60) == 1
                and 3 in multipliers(r)]
    require(qclasses == [13, 29, 53], "prime classes")
    A = signed_orders()
    require(A == 16*3*5*7*19*227*1987*prod(QFACTORS) and max(QFACTORS[:2]) < U
            and QFACTORS[2] > 9*U, "return exponent")
    S = STEP*A
    require((KNOWN*(1+STEP*9*U))**1000 > 2**360705
            and (3*S*U)**1000 < 2**310483 and (S*V)**1000 > 2**310534,
            "period gap")
    print("Prime floor", J, "small q classes", qclasses)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--ecm", type=Path, default=Path("ecm"))
    bounds()
    verify(parser.parse_args())
