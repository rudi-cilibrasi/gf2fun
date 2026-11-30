"""Verify every cancelling isogeny-graph pentanomial through degree 1229.

Run with python-flint, numpy and sympy. Use --list to print the normalized
irreducible supports and their orders, or --direct to also test all dilations
of the irreducible base polynomials without a binomial irreducibility test.
"""

import argparse
from collections import Counter
from math import isqrt

from sympy import factorint

from check_1229_elliptic_monomial_graphs import (
    MAPS, N, R, X, abscissa, exponents, projective_images,
)
from check_three_point_sparse_pullbacks import require


def add_shifts(num, den, degree, supports):
    wn, wd = num.bit_count(), den.bit_count()
    if wn+wd <= 5 or (wn+wd) % 2 == 0 or abs(wn-wd) > 5:
        return
    # A common exponent is necessary. It forces v <= degree.
    for v in range(degree+1):
        mask = num ^ (den << v)
        if mask.bit_count() != 5:
            continue
        positions = list(exponents(mask))
        n = positions[-1]-positions[0]
        if n <= N:
            forward = tuple(i-positions[0] for i in positions)
            supports.add(min(forward, tuple(n-i for i in reversed(forward))))


def normalized_candidates():
    bound = N+8
    supports = set()
    models = Counter()
    for trace in (0, -1, -2):
        limit = isqrt(4*bound // (8-trace**2))
        for b in range(-limit, limit+1):
            width = isqrt(4*bound-(8-trace**2)*b*b)
            for a in range(1, (width-trace*b)//2+1, 2):
                d = a*a+trace*a*b+2*b*b
                if d > bound:
                    continue
                num, den = abscissa(a, b, trace)
                require(max(num.degree(), den.degree()) == d, "incorrect isogeny degree")
                ns, ds = projective_images(num, d), projective_images(den, d)
                models[trace] += 1
                for source in MAPS:
                    forms = {1: ns[source], 2: ds[source], 3: ns[source] ^ ds[source]}
                    for k, l in MAPS:
                        add_shifts(forms[k], forms[l], d, supports)
    require(models == {0: 684, -1: 737, -2: 976} and len(supports) == 114,
            "incorrect map or support count")
    require(all(t[-1] != N for t in supports), "unexpected degree-1229 cancellation")
    return sorted(supports)


def orders(supports, direct, show):
    bases, primitive, dilated = {}, set(), {}
    for taps in supports:
        f = sum((X**i for i in taps), R.zero())
        if not f.is_irreducible():
            continue
        n = taps[-1]
        group = (1 << n)-1
        order = group
        for p in factorint(group):
            while order % p == 0 and X.pow_mod(order//p, f).is_one():
                order //= p
        bases[taps] = order
        if group == order:
            primitive.add(taps)
        if show:
            print(taps, order)
        for h in range(1, N//n+1):
            possible = all(order % p == 0 and (group//order) % p for p in factorint(h))
            powers = tuple(h*i for i in taps)
            if direct:
                lifted = sum((X**j for j in powers), R.zero())
                require(lifted.is_irreducible() == possible, "dilation criterion disagrees")
            if possible:
                require(dilated.get(powers, h*order) == h*order, "inconsistent root order")
                dilated[powers] = h*order
    require(len(bases) == 39 and max(t[-1] for t in bases) == 24, "wrong irreducible bases")
    require(len(primitive) == 26 and max(t[-1] for t in primitive) == 17 and
            (0, 1, 3, 11, 17) in primitive, "wrong primitive set")
    require(len(dilated) == 249 and max(t[-1] for t in dilated) == 1224 and
            {t for t, e in dilated.items() if e == (1 << t[-1])-1} == primitive,
            "incorrect irreducible dilations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--direct", action="store_true")
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    orders(normalized_candidates(), args.direct, args.list)
    print("2,397 maps, 39 irreducible bases, 249 irreducible pairs and 26 primitive pairs.")
