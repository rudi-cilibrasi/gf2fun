"""Enumerate all opposite-parity quadratic Laurent shapes through a given genus.

The default run verifies the complete genus-one and genus-two degree-1229
specializations and the elliptic coordinates of the genus-one roots.
"""

import argparse
import csv
import gzip
import json
from collections import Counter, defaultdict
from functools import lru_cache

from check_1229_sparse_frobenius import SUPPORTS
from check_1229_three_prime_logarithms import require
from check_degree_1229 import GROUP, N, check_known_order
from check_factor_base import DATA, modulus, polynomial
from check_quadratic_laurent_genus import Reduction
from check_quadratic_pentanomial_curves import canonical_shape, odd_part_mask, specializations
from check_sparse_root_models import irreducible_candidate, small_factors

ARCHIVE = DATA / "degree-1229-quadratic-mixed-genera.json"


def polar_data(d, i):
    finite = 0
    if d % 2:
        finite = 1 << (i * pow(2, -1, d) % d)
        if i % 2:
            finite ^= 1 << (i % d)
    return (finite, odd_part_mask(range(-i, 0, -2*d)),
            odd_part_mask(range(i-2*d, 0, -2*d)))


@lru_cache(maxsize=None)
def finite_conductor(d, residue):
    if d % 2 == 0:
        return 2*d
    a, b = (1 << d) | 1, residue
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        a, b = b, a
    return 2*(d+1-a.bit_length())


def genus(d, left, right):
    finite = finite_conductor(d, left[0] ^ right[0])
    total = finite + (left[1] ^ right[1]).bit_length() + (left[2] ^ right[2]).bit_length()
    return total//2 - 1


def classify(limit):
    rows = defaultdict(set)
    max_pole = 2*limit+1
    for d in range(1, 3*(limit+1)+1):
        if d % 2 == 0 and d > limit+1:
            continue
        bound = (9+4*max_pole)*2*d
        exps = {i: polar_data(d, i) for i in range(2*d-bound, bound+1)}
        for e in range(2*d-bound, bound+1, 2):
            for o in range(2*d-bound+1, bound+1, 2):
                g = genus(d, exps[e], exps[o])
                if g <= limit:
                    rows[g].add(canonical_shape(d, e, o))
    return rows


def check_local(dmax=16, radius=24):
    checked = 0
    for d in range(1, dmax+1):
        lo, hi = -radius, 2*d+radius
        reducer = Reduction(d, lo)
        local = {i: reducer.monomial(i) for i in range(lo, hi+1)}
        data = {i: polar_data(d, i) for i in local}
        for e in range(lo, hi+1, 2):
            for o in range(lo+1, hi+1, 2):
                require(reducer.different_degree(local[e] ^ local[o])
                        == 2*genus(d, data[e], data[o])+2, "local conductors disagree")
                checked += 1
    return checked


def check_model(shape, model):
    d, s, t = shape
    kind, a, c, correction = model
    # Compare Laurent-polynomial identities after clearing the denominator.
    def support(*summands):
        result = set()
        for terms in summands:
            for e in terms:
                result.symmetric_difference_update([e])
        return result

    left = support([s,t], (2*j for j in correction), correction, (d+j for j in correction))
    if kind == "O":
        require(d % 2 and a in [-1,1] and c in [0,1], "incorrect ordinary model")
        shift = int(a == -1)
        right = support([0,2*d,a,2*d+a], range(shift,2*d+shift), [0,2*d] if c else [])
    else:
        require(kind == "S" and d == 2 and a in [0,1] and c in [0,1], "incorrect supersingular model")
        right = support([0,1], range(4) if a else [], [0,4] if c else [])
    require(left == right, "incorrect change of variable over the function field")


def check_point(taps, shape, model, u, v):
    f = modulus(N, taps)
    r = polynomial(2)
    d, _, _ = shape
    kind, a, c, correction = model
    T = r.pow_mod(v, f)
    Y = r.pow_mod(u % GROUP, f)
    B = 1 + T.pow_mod(d, f)
    for j in correction:
        Y += T.pow_mod(j % GROUP, f)
    z = Y * B.xgcd(f)[1] % f
    if kind == "O":
        x = 1 + T.pow_mod(a % GROUP, f)
        y = (x*z+1) % f
        equation = y*y + x*y + x**3 + c*x*x + 1
    else:
        x = (1+T).xgcd(f)[1] % f
        y = z
        equation = y*y + y + x**3 + a*x + c
    require(x != 0 and equation % f == 0, "elliptic point fails its equation")


def census(shapes, irreducibles):
    supports = set()
    hits = defaultdict(list)
    for shape in sorted(shapes):
        for taps, u, v in specializations(N, shape):
            pair = min(taps, tuple(N-a for a in reversed(taps)))
            supports.add(pair)
            if pair in irreducibles:
                hits[pair].append([list(shape), u, v, list(taps)])
    return supports, [{"taps": list(key), "models": hits[key]} for key in sorted(hits)]


def verify(direct):
    cert = json.loads(ARCHIVE.read_text())
    shapes = classify(2)
    require([len(shapes[g]) for g in range(3)] == cert["shape_counts"], "wrong number of shapes")
    with gzip.open(SUPPORTS, "rt") as fp:
        irreducibles = {tuple(int(row[k]) for k in ("a","b","c")) for row in csv.DictReader(fp)}
    models = {tuple(r["shape"]): r["model"] for r in cert["elliptic_models"]}
    require(set(models) == shapes[1], "incomplete elliptic models")
    for shape, model in models.items():
        check_model(shape, model)
    factors = small_factors() if direct else []
    for g in (1,2):
        expected = cert["census"][str(g)]
        supports, hits = census(shapes[g], irreducibles)
        require([list(row) for row in sorted(shapes[g])] == expected["shapes"],
                "wrong complete list of shapes")
        require(len(supports) == expected["reciprocal_pairs"] and hits == expected["irreducibles"],
                "degree-1229 census differs")
        if direct:
            require({p for p in supports if irreducible_candidate(p, factors)} == {tuple(h["taps"]) for h in hits},
                    "independent irreducibility tests differ")
        passing = []
        for h in hits:
            p = tuple(h["taps"])
            f = modulus(N, p)
            check_known_order(f)
            passing.append(p)
            if g == 1:
                for shape, u, v, taps in h["models"]:
                    check_point(tuple(taps), tuple(shape), models[tuple(shape)], u, v)
        require(len(passing) == expected["known_order_passes"], "prime-index census differs")
        print(f"Genus {g}: {len(shapes[g])} shapes, {len(supports)} reciprocal pairs, "
              f"{len(hits)} irreducible, {len(passing)} pass the known-order checks.")
    print(f"All {len(models)} elliptic charts and {check_local()} independent local conductors verified.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--direct", action="store_true", help="independently test all generated degree-1229 supports")
    parser.add_argument("--count-through", type=int, help="count shapes through the specified nonnegative genus")
    args = parser.parse_args()
    if args.count_through is None:
        verify(args.direct)
    elif args.count_through >= 0:
        for g, rows in sorted(classify(args.count_through).items()):
            print(f"Genus {g}: {len(rows)} shapes, by d {dict(sorted(Counter(d for d,s,t in rows).items()))}")
    else:
        parser.error("genus must be nonnegative")
