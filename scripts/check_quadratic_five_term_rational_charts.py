"""Enumerate the rational five-term separable quadratic charts on degree-1229 sparse roots.

Requires python-flint 0.9.0, NumPy and SymPy. The earlier (1,2,2) census is
replayed by check_quadratic_pentanomial_curves.py. This checker independently
enumerates (1,1,3), (2,1,2) and (1,3,1) on the hashed irreducible atlas.
The JSON records use the canonical reciprocal orientation. Bit i of w is
the coefficient of X^i in the corresponding sparse field. The three order
masks refer to w, w+1 and w²+w+constant. Bits 0 through 3 record the four
prime-index powers in PRIMES order; bit 4 records a nontrivial C-component.
For a constant-one row the additional circle order belongs to
(w+omega)/(w+omega+1), where omega²+omega+1=0. The replay also checks
the three lifts omega^j (w+omega), j=0,1,2, for the archived choice of w.
"""
from collections import Counter
from functools import cache as cached
import gzip
from hashlib import sha256
from itertools import combinations
import json
from math import gcd, prod

import numpy as np
from flint import fmpz
from sympy import factorint

from check_1229_frobenius_height import read_supports
from check_degree_1229 import GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA
from check_three_point_sparse_pullbacks import R, X, mask_of, mask_polynomial, require
from period_coordinate import dickson_value

ARCHIVE = DATA / "degree-1229-quadratic-five-term-rational-charts.json.gz"
EARLIER = DATA / "degree-1229-quadratic-curve-census.json"
EARLIER_SHA = "9cb76fa64d67174a8bf1b1cb392c40813f102e107b78b9c0da91b46d2c594d95"
POSITIONS = tuple(range(5))
BALANCED_CIRCLE_INDICES = {
    (163, 533, 1066): (1, 3, 1),
    (201, 514, 827): (3, 1, 1),
    (315, 457, 599): (3, 1, 1),
}


def raw_groups():
    """Partition four outer positions; exchange of A and C gives the same chart."""
    for b in POSITIONS:
        outer = tuple(j for j in POSITIONS if j != b)
        for j in outer:
            yield b, (j,), tuple(i for i in outer if i != j)
        for j in outer[1:]:
            A = (outer[0], j)
            yield b, A, tuple(i for i in outer if i not in A)


def laurent_rows(support):
    for b, A, C in raw_groups():
        raw = np.stack([support[i] + support[j] - 2*support[b] for i in A for j in C])
        v = np.gcd.reduce(np.abs(raw), axis=0)
        require(np.all(v > 0), "degenerate cross exponents")
        powers = raw // v
        odd = powers // np.maximum(1, powers & -powers)
        odd_positive = (np.count_nonzero(odd == 1, axis=0) % 2) != 0
        odd_negative = (np.count_nonzero(odd == -1, axis=0) % 2) != 0
        keep = odd_positive ^ odd_negative
        for value in odd:
            parity = np.count_nonzero(odd == value, axis=0) % 2
            keep &= (np.abs(value) <= 1) | (parity == 0)
        for ix in np.flatnonzero(keep):
            yield tuple(map(int, support[:,ix])), int(support[b,ix]), tuple(
                int(support[j,ix]) for j in A), tuple(int(support[j,ix]) for j in C), int(v[ix])


def middle_trinomials(support):
    """Both orientations have been included in the sign of v."""
    for triple in combinations(POSITIONS, 3):
        a, b, c = (support[i] for i in triple)
        p, q = (support[i] for i in POSITIONS if i not in triple)
        for origin, end in ((a, c), (c, a)):
            v = 2*origin - p - q
            for m, n in ((1, 2), (2, 3)):
                matches = (v != 0) & (b - origin == m*v) & (end - origin == n*v)
                for ix in np.flatnonzero(matches):
                    yield tuple(map(int, support[:,ix])), int(origin[ix]), int(v[ix]), m, n


def telescope(exponents):
    terms = set()
    remainder = set()
    for e in exponents:
        while e and e % 2 == 0:
            e //= 2
            terms.symmetric_difference_update((e,))
        remainder.symmetric_difference_update((e,))
    epsilon = int(0 in remainder)
    remainder.discard(0)
    require(remainder in ({1}, {-1}), "the Artin-Schreier reduction has no unique simple pole")
    sign, = remainder
    return sorted(terms), epsilon, sign


def order_bits(value, field):
    require(not value.is_zero(), "zero field element")
    return sum(int(not value.pow_mod(GROUP//p, field).is_one()) << i for i, p in enumerate(PRIMES)) + (
        int(not value.pow_mod(KNOWN, field).is_one()) << len(PRIMES))


@cached
def circle_primes():
    primes = json.loads((DATA/"degree-2458-projective-orders.json").read_text())["relative_primes"]
    require(len(set(primes)) == len(primes) == 4 and prod(primes) == GROUP+2
            and all(fmpz(p).is_prime() for p in primes), "incomplete norm-one factorization")
    return primes


def circle_order(w, field, taps):
    """Certify the three cubic twists and return the untwisted archive record."""
    norm = (w*w+w+1) % field
    inverse_norm = norm.inverse_mod(field)
    Q = GROUP+2
    indices = []
    # Multiplying a+b*omega by omega takes (a,b) to (b,a+b).
    a, b = w, R.one()
    for _ in range(3):
        require((a*a+a*b+b*b) % field == norm, "cubic twist changed the norm")
        # For eta=z/z^q, eta + eta^-1 = Tr(z)^2 / N(z), and Tr(a+b*omega)=b.
        trace = b*b*inverse_norm % field
        require(dickson_value(Q, trace, field).is_zero(), "point outside the norm-one circle")
        indices.append(prod(p for p in circle_primes() if dickson_value(Q//p, trace, field).is_zero()))
        a, b = b, a+b
    require(tuple(indices) == BALANCED_CIRCLE_INDICES[taps], "incorrect twisted circle indices")
    index = indices[0]
    return dict(index=index, order=Q//index)


def verify_row(support, b, A, C, v, cache):
    raw = [a+c-2*b for a in A for c in C]
    require(gcd(*raw) == v and gcd(v, GROUP) == 1, "incorrect or nonunit lattice scale")
    terms, epsilon, sign = telescope([e//v for e in raw])
    field = mask_polynomial(sum(1 << i for i in support))
    require(field.is_irreducible(), "candidate outside the irreducible atlas")
    inverse = X.inverse_mod(field)

    def power(j):
        return (X if j >= 0 else inverse).pow_mod(abs(j), field)

    z = sum((power(a-b) for a in A), R.zero())
    w = z + sum((power(v*j) for j in terms), R.zero())
    quadratic = (w*w + w + epsilon) % field
    require(quadratic == power(sign*v), "incorrect original-field equation")
    masks = [mask_of(value) for value in (w, w+1, quadratic)]
    flags = []
    for mask in masks:
        key = (support, mask)
        if key not in cache:
            cache[key] = order_bits(mask_polynomial(mask), field)
        flags.append(cache[key])
    require(flags[-1] == 31, "sparse power failed its known-order checks")
    row = dict(taps=list(support[1:4]), middle=b, A=list(A), C=list(C), scale=v,
               telescope=terms, constant=epsilon, sign=sign, w=hex(masks[0]), order_bits=flags)
    if epsilon:
        row["circle"] = circle_order(w, field, support[1:4])
    return row


def finite_middle_examples():
    # (b,c), scale, signed outer layers, expected shifted degree.
    examples = ((1,2,1,3,-4,7), (1,2,5,3,-8,18), (2,3,1,1,-2,5), (2,3,2,9,-11,20))
    for b,c,v,p,q,n in examples:
        exponents = sorted((p,q,0,b*v,c*v))
        support = tuple(j-exponents[0] for j in exponents)
        require(len(set(support)) == 5 and support[-1] == n and p+q == -v, "bad small chart")
        recovered = list(middle_trinomials(np.array(support, dtype=np.int64)[:,None]))
        require((support, -exponents[0], v, b, c) in recovered, "missing known middle chart")
        H = 1+X**b+X**c
        P = X**b if b % 2 else 1+X**b
        require(X*(P*P + P*H) == 1+H*H, "bad global principal-part correction")
        field = mask_polynomial(sum(1 << j for j in support))
        G = (1 << n)-1
        require(field.is_irreducible() and X.pow_mod(G,field).is_one()
                and all(not X.pow_mod(G//l,field).is_one() for l in factorint(G)),
                "small example is imprimitive")
        Hx = H.compose_mod(X**v, field)
        # Divide the outer term X^p by the trinomial middle, then add the AS correction.
        xp = X.pow_mod(p % G, field)
        w = ((xp + P.compose_mod(X**v, field))*Hx.inverse_mod(field)) % field
        require(((w*w+w)*X**v) % field == 1, "small chart parameter failed")


def build():
    atlas = read_supports()
    taps = np.asarray(atlas, dtype=np.int32)
    supports = np.vstack((np.zeros(len(taps), dtype=np.int32), taps.T, np.full(len(taps), N, dtype=np.int32)))
    found = []
    middle = []
    for start in range(0, len(atlas), 32768):
        chunk = supports[:,start:start+32768]
        found.extend(laurent_rows(chunk))
        middle.extend(middle_trinomials(chunk))
    require(not middle, "unexpected trinomial-middle pentanomial")
    cache = {}
    rows = [verify_row(*row, cache) for row in sorted(found)]
    families = {m: [r for r in rows if len(r["A"]) == m] for m in (1,2)}
    sets = [{tuple(r["taps"]) for r in rr} for rr in families.values()]
    previous = EARLIER.read_bytes()
    require(sha256(previous).hexdigest() == EARLIER_SHA, "incorrect prior (1,2,2) archive")
    earlier = {tuple(row["taps"]) for row in json.loads(previous)["roots"]}
    require(len(earlier) == 33 and earlier <= set(atlas), "invalid prior (1,2,2) census")
    union = set.union(earlier, *sets)
    require([(len(families[i]),len(sets[i-1])) for i in (1,2)] == [(57,42),(3,3)]
            and len(union) == 61, "incorrect complete genus-zero census")
    finite_middle_examples()
    for i, rr in families.items():
        print(f"A has {i} term(s): {len(rr)} presentations, {len(sets[i-1])} reciprocal pairs; "
              f"constant counts {dict(Counter(r['constant'] for r in rr))}; "
              f"order profiles {dict(Counter(tuple(r['order_bits']) for r in rr))}")
    print("Balanced norm-one indices at multipliers 1, omega, omega²:", BALANCED_CIRCLE_INDICES)
    print(f"Together with the earlier 33: {len(union)} pairs, {len(union-earlier)} added; "
          "no trinomial middle at 1229. Four primitive small-degree examples passed.")
    return dict(rows=rows, union=[list(t) for t in sorted(union)])


def main():
    actual = build()
    require(actual == json.loads(gzip.decompress(ARCHIVE.read_bytes())), "archived chart data differs")


if __name__ == "__main__":
    main()
