"""Classify five-term equalities of two separable binary rational maps.

Each map has degree at least two and geometric ramification indices at most
two. Run with python-flint, numpy and sympy. --direct also tests every
specialization for irreducibility independently of the published census.
"""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, isqrt

from flint import fq_default_ctx

from check_1229_elliptic_monomial_graphs import (
    MAPS, N, ONE, R, X, abscissa, exponents, projective_images, specialize,
)
from check_1229_frobenius_height import read_supports
from check_degree_1229 import GROUP, KNOWN, PRIMES
from check_three_point_sparse_pullbacks import require


# Positive coordinates for the three curves in the manuscript.
POINTS = {
    (67, 134, 648): ("E", 67, 581),
    (313, 626, 771): ("E", 313, 458),
    (249, 573, 822): ("C0", 83, 573),
    (128, 495, 990): ("C1", 367, 495),
}


def canonical(shape):
    d, e = map(max, zip(*shape))
    orientations = []
    for flip_x, flip_y, swap in product((False, True), repeat=3):
        positions = [(d-x if flip_x else x, e-y if flip_y else y) for x, y in shape]
        orientations.append(tuple(sorted((y, x) if swap else (x, y) for x, y in positions)))
    return min(orientations)


def row_basis(shape):
    rows = {}
    for x, y in shape:
        rows[x] = rows.get(x, 0) | (1 << y)
    masks = sorted(set(rows.values()))
    if len(masks) == 2 or (len(masks) == 3 and masks[0] ^ masks[1] == masks[2]):
        return tuple(masks[:2])
    return None


def hasse_derivative(p, j):
    return sum((X**(i-j) for i in range(j, p.degree()+1)
                if int(p[i]) and comb(i, j) % 2), R.zero())


@cache
def valid_map(basis, degree):
    p, q = (sum((X**i for i in exponents(mask)), R.zero()) for mask in basis)
    if p.gcd(q) != 1:
        return False
    for a, b in ((p, q), (p.reverse(degree), q.reverse(degree))):
        first, second = (hasse_derivative(a, j)*b + hasse_derivative(b, j)*a
                         for j in (1, 2))
        if first == 0 or first.gcd(second).degree() > 0:
            return False
    return True


def shapes():
    found = set()
    for d in (2, 3, 4):
        for e in (2, 3, 4):
            for shape in combinations(product(range(d+1), range(e+1)), 5):
                if tuple(map(min, zip(*shape))) != (0, 0) or tuple(map(max, zip(*shape))) != (d, e):
                    continue
                if shape != canonical(shape):
                    continue
                horizontal = row_basis(tuple((y, x) for x, y in shape))
                vertical = row_basis(shape)
                if horizontal and vertical and valid_map(horizontal, d) and valid_map(vertical, e):
                    found.add(shape)
    return found


def elliptic_shapes():
    maps = []
    for t in (0, -1, -2):
        limit = isqrt(16 // (8-t*t))
        for b in range(-limit, limit+1):
            width = isqrt(16-(8-t*t)*b*b)
            for a in range(1, (width-t*b)//2+1, 2):
                d = a*a+t*a*b+2*b*b
                if 2 <= d <= 4:
                    num, den = abscissa(a, b, t)
                    ns, ds = projective_images(num, d), projective_images(den, d)
                    maps.append([(ns[k], ds[k]) for k in MAPS])
    found = set()
    for left, right in combinations_with_replacement(maps, 2):
        for a, b in left:
            for c, d in right:
                forms = {1: c, 2: d, 3: c ^ d}
                for k, l in MAPS:
                    first = set(product(exponents(a), exponents(forms[l])))
                    second = set(product(exponents(b), exponents(forms[k])))
                    shape = first ^ second
                    if len(shape) == 5:
                        found.add(canonical(shape))
    return found


def census(direct):
    models = shapes()
    elliptic = elliptic_shapes()
    require(len(models) == 15 and len(elliptic) == 12 and elliptic <= models,
            "incorrect classification of rational or elliptic models")
    degrees = Counter(tuple(sorted(map(max, zip(*shape)))) for shape in models)
    require(degrees == {(2, 2): 6, (2, 3): 4, (3, 3): 2, (2, 4): 2, (3, 4): 1},
            "incorrect bidegrees")
    atlas = set(read_supports())
    supports = set()
    for shape in sorted(models):
        e = max(y for x, y in shape)
        forms = (shape, tuple((x, e-y) for x, y in shape))
        pairs = {taps for form in forms for taps, _, _, v in specialize(form) if v}
        print(shape, len(pairs), sorted(atlas & pairs))
        require(pairs.isdisjoint(supports) and (not pairs or shape in elliptic),
                "unexpected support overlap or extra nonelliptic support")
        supports.update(pairs)
    require(len(supports) == 2028 and atlas & supports == set(POINTS), "wrong sparse intersection")
    if direct:
        for taps in sorted(supports):
            f = X**N + sum((X**i for i in taps), ONE)
            require(f.is_irreducible() == (taps in POINTS), "direct irreducibility disagreement")


def sparse_points():
    for taps, (model, a, b) in POINTS.items():
        f = X**N + sum((X**i for i in taps), ONE)
        require(f.is_irreducible(), "reducible sparse field")
        r = fq_default_ctx(modulus=f, fq_type="FQ_NMOD").gen()
        u, v = r**a, r**b
        require(gcd(a*b, GROUP) == 1 and r**KNOWN != 1 and
                all(r**(GROUP//p) != 1 for p in PRIMES), "sparse order test failed")
        if model == "E":
            require(v*v+v == u+1+1/u, "wrong elliptic point")
        else:
            c = int(model[-1])
            w = 1/v if c == 0 else v/(1+v)
            require(w*w+w == u/(u**3+c*u+1), "wrong genus-two point")
            if c == 1:
                require(int((u+1/u+v+1/v).trace()) == 1, "incorrect trace obstruction")
    for c, counts in ((0, [5, 7]), (1, [4, 10])):
        for k, expected in enumerate(counts, 1):
            field = fq_default_ctx(2, k, "g")
            count = 2  # two unramified points over infinity
            for i in range(1 << k):
                u = field([(i >> j) & 1 for j in range(k)])
                den = u**3+c*u+1
                count += 1 if den == 0 else 2 * ((u/den).trace() == 0)
            require(count == expected, "incorrect zeta input")


def bounds():
    q = GROUP+1
    lower = 306915609028624514345
    loss = sum((Fraction(1, p) for p in PRIMES), Fraction(13, lower))
    root = isqrt(q)+1
    error = 11*root+8
    require(q*(1-2*loss) - 4**17*error > Fraction(999902, 1000000)*q,
            "primitive-point lower bound failed")
    require(13*(Fraction(q, lower**2)+error) < Fraction(139, 10**42)*q,
            "joint residual-prime upper bound failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--direct", action="store_true")
    args = parser.parse_args()
    census(args.direct)
    sparse_points()
    bounds()
    print("15 shapes, 2,028 degree-1229 supports, four sparse curve points and both density bounds verified.")
