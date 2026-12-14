"""Certify every double omission other than the period mask in degree 1229."""
import argparse
import gzip
import json
from collections import Counter
from math import comb
from pathlib import Path

from flint import fmpz_poly

from check_1229_order_358182 import CERT as PRIOR, FLOOR, audit, generators, require
from check_1229_triple_moment import CERT, expand, moment, multiplicities
from check_degree_1229 import GROUP, KNOWN, check_known_order
from check_factor_base import irreducible, irreducible_counts, modulus
from check_period_relations import checked_period_logs
from period_coordinate import CANDIDATES, DEGREE, coordinate


def dependencies(inputs, rows, covered):
    """Combine coefficients before testing for dependence, working modulo G."""
    forms = {}
    support = {i: set() for i in inputs}
    for x in sorted(covered):
        if x in inputs:
            forms[x] = {x: 1}
        else:
            require(rows[x][x] == 1, "unnormalized pivot")
            terms = Counter()
            for y, v in rows[x].items():
                if x != y:
                    for i, coeff in forms[y].items():
                        terms[i] -= v*coeff
            forms[x] = {i: v % GROUP for i, v in terms.items() if v % GROUP}
        for i in forms[x]:
            support[i].add(x)
    require(sum(map(len, support.values())) == 373322, "wrong support size")
    return support


def loss_table(counts, vectors, length, limit):
    # Coefficients of the loop part in the listed counts with the original
    # label set held fixed. The common denominator is the scaled norm.
    available = irreducible_counts(limit)
    sizes, _ = multiplicities({d: available[d]-counts[d] for d in range(15, limit+1)}, limit)
    corr = [0]*(length+1)
    for n, (shift, values) in zip(sizes.values(), vectors, strict=True):
        rev = fmpz_poly(values[::-1])
        doubled = [v if j % 2 else 2*v for j, v in enumerate(values)]
        for odd, a in enumerate((doubled, values)):
            product = fmpz_poly(a)*rev
            for k in range(odd, length+1, 2):
                corr[k] += n*int(product[length-k]) << (2*shift+(length-k)//2)
    return corr[0], {d: 2*d*sum(corr[d::d]) for d in counts}


def audit_pairs(inputs, rows, covered):
    support = dependencies(inputs, rows, covered)
    counts = Counter(x.bit_length()-1 for x in covered)
    with gzip.open(CERT) as stream:
        data = json.load(stream)[0]
    vectors = list(expand(data["weights"], 301))
    a, b, z = moment(counts, vectors, 301, 140)
    norm, loss = loss_table(counts, vectors, 301, 140)
    require(norm == z, "correlation normalization")
    price = {x: loss[x.bit_length()-1] for x in covered}
    costs = {i: sum(price[x] for x in support[i]) for i in inputs-{2}}
    order = sorted(costs, key=costs.get, reverse=True)
    worst = tested = 0
    pair = None
    for pos, i in enumerate(order):
        for j in order[pos+1:]:
            upper = costs[i]+costs[j]
            if upper <= worst:
                break
            tested += 1
            total = upper-sum(price[x] for x in support[i] & support[j])
            if total > worst:
                worst, pair = total, sorted((i, j))
    require(len(order) == 3199 and pair == [91, 471] and 89449*z < 1000*worst < 89450*z,
            "maximum union loss")
    print(comb(len(order), 2), "pairs covered,", tested, "intersections evaluated")
    print("Worst pair", pair, "cost", worst/z)
    for l, bits in [(worst, 141), (costs[order[0]], 140)]:
        require(a-l > 1227*z, "insufficient moment")
        cap = b//(a-l-1227*z)
        require(1 <= cap < 2**bits < FLOOR**2 and GROUP > cap << (DEGREE-bits),
                "index bound")
        print("Index at most", cap, "order above 2^"+str(DEGREE-bits))
    return support, price, a-1227*z, b


def counts():
    # Omit n from 3199 positions, avoiding one singleton and twelve pairs.
    for n, numerator, denominator, bits in ((2, 99937, 100000, 22), (320, 7978, 10000, 1494),
                                            (850, 3046, 10000, 2664), (1600, 1, 64, 3186),
                                            (3000, 0, 1, 1029), (3186, 0, 1, 11)):
        good = sum((-1)**i*comb(12, i)*comb(3198-2*i, n-2*i)
                   for i in range(min(12, n//2)+1))
        require(good*denominator > numerator*comb(3199, n) and good > 2**bits,
                "generating subset count")
        if n == 2:
            require(good == 5111991, "pair count")
        if n == 3186:
            require(good == 4096, "fourteen-input count")
        print(3200-n, "inputs, at least", good if n in (2, 3186) else f"2^{bits}", "sets")


def main():
    counts()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--omit", nargs="*", type=int, default=[91, 471])
    parser.add_argument("--export", type=Path)
    parser.add_argument("--logs", type=Path, nargs="+")
    parser.add_argument("--projected", action="store_true")
    parser.add_argument("--taps", type=int, nargs=3, default=CANDIDATES["product"])
    args = parser.parse_args()
    with gzip.open(PRIOR) as stream:
        audit(json.load(stream)["windows"])
    inputs, masks, rows, covered = generators()
    support, price, excess, penalty = audit_pairs(inputs, rows, covered)
    omitted = set(args.omit)
    require(omitted <= inputs-{2}, "invalid omissions")
    lost = set().union(*(support[i] for i in omitted))
    excess -= sum(price[x] for x in lost)
    require(excess > 0 and penalty//excess < FLOOR**2, "outside single-prime guarantee")
    print("Selected omissions:", len(omitted), "index bound", max(1, penalty//excess))
    if args.export:
        args.export.write_text("".join(f"{x}\n" for x in sorted(inputs-omitted)))
    if args.logs:
        require(len(set(args.taps)) == 3 and all(0 < i < DEGREE for i in args.taps),
                "invalid interior taps")
        f = modulus(DEGREE, args.taps)
        require(irreducible(f), "reducible candidate")
        check_known_order(f)
        logs, given = checked_period_logs("period", args.logs, rows, masks, f, coordinate(f),
                                          KNOWN if args.projected else 1)
        require(inputs-omitted <= logs.keys(), "incomplete logarithms")
        print(given, "supplied,", len(logs), "verified for", args.taps)
        print("Full order proved" if inputs <= logs.keys() else "Index one or prime")


if __name__ == "__main__":
    main()
