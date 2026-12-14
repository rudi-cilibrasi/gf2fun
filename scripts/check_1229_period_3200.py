"""Bound the index with 3200 period logs and check every one-mask completion."""
import argparse
import gzip
import json
from collections import Counter
from pathlib import Path

from check_1229_order_358111 import (CERT as PRIOR, EXTENSIONS, FLOOR, IMAGES,
                                    audit, extend, images, quotient, require, schedule)
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import DATA, irreducible, modulus, polynomial
from check_period_relations import (ORDER, checked_period_logs, closure, extend_dickson,
                                    insert, read_relations, small_irreducibles)
from period_coordinate import CANDIDATES, DEGREE, PRIME, coordinate, frobenius_indices, mask_of

CERT = DATA / "degree-1229-period-3200.json.gz"
LIMIT = 3839005727392467942512


def supplement(record, masks, rows, known):
    indices = frobenius_indices(DEGREE)
    x = polynomial(2)
    d = [x*0, x]
    for _ in range(2, 170):
        d.append(x*d[-1]+d[-2])

    def norm(support):
        require(len(set(support)) == len(support) and min(support) == 0
                and max(support) <= 169, "invalid support")
        result = polynomial(len(support) % 2)
        for i, a in enumerate(support):
            for b in support[:i]:
                result += d[abs(a-b)]
        return result

    def factors(value):
        product = polynomial(1)
        for f, e in value.factor()[1]:
            require(irreducible(f), "bad factor")
            product *= f**e
            yield mask_of(f), e
        require(product == value, "factorization mismatch")

    def add(row):
        pivot = max(row)
        require(row.keys()-known == {pivot} and pivot not in rows, f"not a new pivot {pivot} {pivot in rows} {row.keys()-known}")
        require(insert(row, rows, ORDER, fixed_x=False) and pivot in rows, "insertion failed")
        masks.add(pivot)
        known.add(pivot)

    require(len(record["affine"]) == 13 and len(record["compositions"]) == 3496,
            "wrong number of relations")
    for q, offset, support in record["affine"]:
        mapped = [(q*i+offset) % PRIME for i in support]
        row = Counter()
        for value, scale in ((norm(support), -(1 << indices[q])), (norm(mapped), 1)):
            for p, e in factors(value):
                row[p] += e*scale
        add(row)
    for k, source in record["compositions"]:
        require(k in (3, 5, 7, 11, 13) and source in known, "bad composition")
        row = dict(factors(polynomial(source)(d[k])))
        row[source] = row.get(source, 0) - (1 << indices[k])
        add(row)


def verify(prior, extra, masks, pivots):
    inputs = set(prior["inputs"])
    inputs.remove(11341)
    require(len(inputs) == 3200 and inputs <= masks, "invalid inputs")
    rows = schedule(prior, pivots, omitted=513, discarded=204)
    extend(json.loads(EXTENSIONS.read_text()), masks, rows)
    known = closure(rows, inputs)
    with gzip.open(IMAGES) as stream:
        known.update(images(json.load(stream)["images"], masks, rows, known))
    require(len(known) == 6942, "wrong starting size")
    supplement(extra, masks, rows, known)
    require(len(known) == 10451 and known == closure(rows, inputs), "incomplete closure")
    counts = Counter(x.bit_length()-1 for x in known)
    low, high = quotient(counts, prior["weights"], floors=(LIMIT, LIMIT+1))
    require(low <= 1227 < high and FLOOR < LIMIT < FLOOR**2, "bad index boundary")
    require(ORDER**1000 > LIMIT**1000 * 2**1157298, "order bound")
    missing = {x for x in masks-known if x.bit_length() <= 17}
    missing_counts = Counter(x.bit_length()-1 for x in missing)
    require(missing_counts == {13: 5, 15: 1601, 16: 2046}, "bad completion counts")
    print(len(inputs), "inputs,", len(known), "covered, index at most", LIMIT)
    for degree, number in sorted(missing_counts.items()):
        raised = counts.copy()
        raised[degree] += 1
        score, = quotient(raised, prior["weights"], floors=(FLOOR,))
        require(score > 1227, "insufficient score")
        print(number, "choices of degree", degree, "score", float(score))
    return rows, known, missing


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, nargs="+")
    parser.add_argument("--projected", action="store_true")
    parser.add_argument("--taps", type=int, nargs=3, default=CANDIDATES["product"])
    args = parser.parse_args()
    with gzip.open(PRIOR) as stream:
        prior = json.load(stream)
    with gzip.open(CERT) as stream:
        extra = json.load(stream)
    audit(prior["windows"])
    small = small_irreducibles()
    pivots = read_relations(small)
    masks = extend_dickson(small, pivots)
    rows, known, missing = verify(prior, extra, masks, pivots)
    if args.logs:
        f = modulus(DEGREE, args.taps)
        check_known_order(f)
        logs, given = checked_period_logs("period", args.logs, rows, masks, f, coordinate(f),
                                          KNOWN if args.projected else 1)
        require(known <= logs.keys(), "missing core logs")
        print(given, "supplied,", len(logs), "verified for", args.taps)
        print("Full order proved" if missing & logs.keys() else "Index at most " + str(LIMIT))


if __name__ == "__main__":
    main()
