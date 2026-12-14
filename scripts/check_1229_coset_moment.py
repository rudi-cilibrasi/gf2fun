"""Verify the character-dependent moment with unknown polynomial cosets."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

from check_1229_floor_71 import FLOOR, audit
from check_1229_period_flow import require, schedule
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import DATA, irreducible_counts, modulus, moment_bound
from check_period_relations import (checked_period_logs, closure, extend_dickson,
                                    read_relations, small_irreducibles)
from period_coordinate import CANDIDATES, DEGREE, coordinate

CERT = DATA / "degree-1229-coset-moment.json"
L = 159
DEGREES = range(15, 59)


def cross(a, b, k):
    """Scaled sum of a_i b_{i+k} / sqrt(2)^k with odd entries divided by sqrt(2)."""
    return sum((a[i]*b[i+k]) << (80-(k+i%2+(i+k)%2)//2) for i in range(L+1-k))


def verify_moment(counts, weights):
    a, *aux = weights
    require(len(aux) == len(DEGREES) and all(len(row) == L+1 and
            all(type(z) is int and z >= 0 for z in row) for row in weights), "bad weights")
    kernel = [0]+[1+sum(d*n for d, n in counts.items() if k % d == 0) for k in range(1, L+1)]

    def diagonal(x):
        return 2*sum(kernel[k]*cross(x, x, k) for k in range(1, L+1))

    all_counts = irreducible_counts(max(DEGREES))
    total = a.copy()
    numerator = diagonal(a)
    norm = cross(a, a, 0)
    for d, b in zip(DEGREES, aux, strict=True):
        m = all_counts[d]-counts[d]
        require(m >= 0, "too many known irreducibles")
        numerator += 2*m*(diagonal(b)+d*(cross(a, b, d)+cross(b, a, d)))
        norm += 2*m*cross(b, b, 0)
        total = [u+2*m*v for u, v in zip(total, b)]
    penalty = 2*sum((1+(1 << k))*cross(total, total, k) for k in range(1, L+1))
    value = Fraction(FLOOR*numerator-penalty, FLOOR*norm)
    plain = moment_bound(counts, FLOOR, L, weights=a)
    print("Scalar and coset scores", float(plain), float(value))
    require(plain < 1227 and value > Fraction(1227104, 1000), "moment comparison failed")


def verify(record, masks, pivots):
    inputs = set(record["inputs"])
    require(len(inputs) == 3210 and inputs <= masks and set(record["block"]) <= masks,
            "bad input list")
    rows = schedule(record, pivots, omitted=507, discarded=202)
    covered = closure(rows, inputs)
    require(len(covered) == 6508, "wrong coverage")
    verify_moment(Counter(x.bit_length()-1 for x in covered), record["weights"])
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
