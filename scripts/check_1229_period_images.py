"""Check a 3203-input degree-1229 test using sums of Dickson polynomials."""
import argparse
import gzip
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

from check_1229_directed_moment import CERT as INTERVALS, audit, quotient
from check_1229_period_3260 import CERT as EXTENSIONS, extend
from check_1229_period_flow import require, schedule
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import DATA, irreducible, modulus, polynomial
from check_period_relations import (ORDER, checked_period_logs, closure, extend_dickson,
                                    insert, read_relations, small_irreducibles)
from period_coordinate import CANDIDATES, DEGREE, PRIME, coordinate, frobenius_indices, mask_of

CERT = DATA / "degree-1229-period-images.json.gz"


def scaled_sums(pairs, masks, rows, covered, *, constant, limit):
    """Reduce both supports modulo sign and check the two factorizations."""
    indices = frobenius_indices(DEGREE)
    x = polynomial(2)
    dickson = [x*0, x]
    for _ in range(2, limit+1):
        dickson.append(x*dickson[-1]+dickson[-2])
    added = set()
    for q, support in pairs:
        terms = support[1:] if constant else support
        require(q in indices and len(set(terms)) == len(terms) in (2, 3)
                and (not constant or support[0] == 0) and all(0 < j <= limit for j in terms),
                "invalid support")
        row = Counter()
        for scale, exponent in ((1, -(1 << indices[q])), (q, 1)):
            value = x**0 if constant else x*0
            for j in terms:
                residue = scale*j % PRIME
                k = min(residue, PRIME-residue)
                require(1 <= k <= limit, "invalid image")
                value += dickson[k]
            product = x**0
            for f, e in value.factor()[1]:
                require(irreducible(f), "reducible factor")
                product *= f**e
                row[mask_of(f)] += e*exponent
            require(product == value, "factorization mismatch")
        pivot = max(row)
        require(row.keys()-covered == {pivot} and pivot not in rows, "not a fresh pivot")
        require(insert(row, rows, ORDER, fixed_x=False) and pivot in rows, "nonunit pivot")
        masks.add(pivot)
        added.add(pivot)
    return added


def images(pairs, masks, rows, covered):
    added = scaled_sums(pairs, masks, rows, covered, constant=True, limit=129)
    require(Counter(p.bit_length()-1 for p in added) ==
            {16: 1, 19: 2, 21: 2, 22: 2, 23: 2, 24: 1, 26: 1, 28: 1}, "wrong extensions")
    return added


def verify(record, masks, pivots):
    inputs = set(record["inputs"])
    require(len(inputs) == 3203 and inputs <= masks and set(record["block"]) <= masks,
            "invalid input list")
    rows = schedule(record, pivots, omitted=513, discarded=204)
    require(len(closure(rows, inputs)) == 6494, "initial count")
    extend(json.loads(EXTENSIONS.read_text()), masks, rows)
    before = closure(rows, inputs)
    require(len(before) == 6936, "extended count")
    added = images(record["images"], masks, rows, before)
    covered = closure(rows, inputs)
    require(covered == before | added, "substitution mismatch")
    counts = Counter(x.bit_length()-1 for x in covered)
    _, score = quotient(counts, record["weights"])
    print(len(inputs), "inputs,", len(covered), "covered, score", float(score))
    require(Fraction(12271246, 10000) < score < Fraction(12271247, 10000), "wrong score")
    return rows, covered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, nargs="+")
    parser.add_argument("--taps", type=int, nargs=3, default=CANDIDATES["product"])
    parser.add_argument("--projected", action="store_true")
    args = parser.parse_args()
    with gzip.open(INTERVALS) as f:
        audit(json.load(f)["windows"])
    with gzip.open(CERT) as f:
        record = json.load(f)
    small = small_irreducibles()
    pivots = read_relations(small)
    masks = extend_dickson(small, pivots)
    rows, covered = verify(record, masks, pivots)
    if args.logs:
        f = modulus(DEGREE, args.taps)
        check_known_order(f)
        logs, given = checked_period_logs("period", args.logs, rows, masks, f, coordinate(f),
                                          KNOWN if args.projected else 1)
        require(covered <= logs.keys(), "incomplete logarithm submission")
        print(given, "supplied,", len(logs), "verified. Full order proved for taps", args.taps)


if __name__ == "__main__":
    main()
