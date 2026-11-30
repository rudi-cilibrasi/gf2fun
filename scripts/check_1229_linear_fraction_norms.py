"""Verify the linear-fractional norm census and both field norms at its minimum.

Run with Python 3.11, python-flint 0.9, NumPy and SymPy. Add --census to
test both orientations of every irreducible degree-1229 pentanomial.
"""

import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
import json
from math import comb, gcd, prod

from flint import fmpz, fq_default_ctx, fq_default_poly_ctx

from check_1229_elliptic_monomial_graphs import exponents
from check_1229_elliptic_primitive_lifts import add, inv, mul, sqr
from check_1229_frobenius_height import read_supports
from check_1229_octic_zech_fibres import dickson
from check_1229_sparse_norm_lifts import relative_primes
from check_degree_1229 import GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA
from check_three_point_sparse_pullbacks import R, X, mask_polynomial, require


# Interior taps, index of theta, index of the norm to the field of theta.
MINIMA = (((8, 303, 1024), 1, 1), ((111, 322, 1024), 1, 17),
          ((252, 1019, 1024), 3, 1))
DEGREES = {1024: 3, 1152: 1, 1160: 1, 1216: 4, 1224: 4, 1227: 1, 1228: 3}


def support_mask(taps):
    return (1 << N) | 1 | sum(1 << i for i in taps)


def translated_power(d):
    value = 1
    for j in exponents(d):
        value ^= value << (1 << j)
    return value


def lone_factor(mask):
    """Return the degree and multiplicity if the mask is one prime power."""
    multiplicity = 1
    odd_bits = (2 * ((1 << (2*((mask.bit_length()+1)//2)))-1))//3
    while mask & odd_bits == 0:
        mask = sum(1 << (i//2) for i in exponents(mask))
        multiplicity *= 2
    f = mask_polynomial(mask)
    # With an odd exponent the logarithmic derivative exposes the prime.
    p = f // f.gcd(f.derivative())
    e, rem = divmod(f.degree(), p.degree())
    if not rem and p**e == f and p.is_irreducible():
        return p.degree(), e*multiplicity
    return None


def census():
    raw = read_supports()
    atlas = {t for a,b,c in raw for t in ((a,b,c), (N-c,N-b,N-a))}
    require(len(atlas) == 639166, "missing an oriented support")
    # If the other point is zero or infinity, only a binary binomial power
    # can occur. With leading monomial X^N and five terms its weight is four.
    for u in range(N):
        if u.bit_count() == 2:
            taps = tuple(exponents(translated_power(u) ^ 1))
            require(taps not in atlas, "binary one-place exception")
    by_one, by_two = defaultdict(list), defaultdict(list)
    for taps in atlas:
        by_one[taps[-1:]].append(taps)
        by_two[taps[-2:]].append(taps)
    increasing = sorted(atlas, key=lambda t: t[-1])
    largest = [t[-1] for t in increasing]
    heights, tested, hits = 0, 0, []
    for d in range(1, N):
        fixed = translated_power(d) << (N-d)
        high = tuple(d+j for j in exponents((fixed ^ (1 << N) ^ (1 << d)) >> d))
        if len(high) > 3:
            continue
        heights += 1
        if not high:
            candidates = increasing[:bisect_left(largest,d)]
        elif len(high) == 1:
            candidates = by_one[high]
        elif len(high) == 2:
            candidates = by_two[high]
        else:
            candidates = [high] if high in atlas else []
        for taps in candidates:
            if any(t >= d for t in taps[:3-len(high)]):
                continue
            a = fixed ^ support_mask(taps)
            require(a.bit_length() == d+1, "leading degree mismatch")
            tested += 1
            factor = lone_factor(a)
            if factor:
                hits.append((*factor, taps))
    require((heights,tested) == (40,6890) and all(e == 1 for _,e,_ in hits)
            and len({min(t, tuple(N-i for i in t[::-1])) for _,_,t in hits}) == 17
            and Counter(d for d,_,_ in hits) == DEGREES
            and {t for d,_,t in hits if d == 1024} == {r[0] for r in MINIMA},
            "linear norm census mismatch")
    print("Found 17 linear fractions in the normalized orientation; least coefficient degree 1024.")


def circle_index(trace, primes):
    total = prod(primes)
    zero = (trace[0]*0, trace[1]*0)
    require(dickson(trace,total) == zero, "projection outside the circle")
    return prod(p for p in primes if dickson(trace,total//p) == zero)


def constant_index(value, field, primes):
    total = prod(primes)
    require(value.pow_mod(total,field) == 1, "invalid small-field element")
    return prod(p for p in primes if value.pow_mod(total//p,field) == 1)


def quartic_norm_components(base, factor):
    # eta^2 + eta = omega, omega^2 + omega = 1. The factor's coefficients
    # are encoded on 1,eta,eta^2,eta^3 and evaluated at the sparse root.
    coefficients = [[],[],[],[]]
    for v in factor:
        c0,c1,c2,c3 = map(int,v.to_list())
        for row, bit in zip(coefficients, (c0,c2^c3,c1^c2^c3,c3)):
            row.append(bit)
    a,b,c,d = map(base,coefficients)
    left,right = (a,b),(c,d)
    r2 = sqr(right)
    mid = add(add(sqr(left),mul(left,right)), mul((base.zero(),base.one()),r2))
    norm = mid[0].square()+mid[0]*mid[1]+mid[1].square()
    return norm, (mid[1].square()/norm,base.zero()), mul(r2,inv(mid))


def minimum_lifts():
    constant_order = (1 << 1024)-1
    factors = set(json.loads((DATA/"mersenne-2945-3072.json").read_text())["3072"])
    primes = sorted(p for p in factors if constant_order % p == 0)
    require(prod(primes) == constant_order and all(fmpz(p).is_prime() for p in primes),
            "incomplete degree-1024 factorization")
    q = GROUP+1
    relative = relative_primes()
    middle = [p for p in relative if (q+1)%p == 0]
    upper = [p for p in relative if (q*q+1)%p == 0]
    small = fq_default_ctx(modulus=X**4+X+1, var="t")
    ring = fq_default_poly_ctx(small)
    for taps, theta_index, norm_index in MINIMA:
        f = mask_polynomial(support_mask(taps))
        p = f+X**205*(X+1)**1024
        require(f.is_irreducible() and p.degree() == 1024 and p.is_irreducible()
                and sum(map(int,p)) == 5, "incorrect paired pentanomials")
        val = X.pow_mod(205,p)*(X+1).pow_mod(1024,p) % p
        require(constant_index(X,p,primes) == theta_index
                and constant_index(val,p,primes) == norm_index, "wrong constant-field order")
        corrected = val.pow_mod(5,p)*X.pow_mod(2*N,p) % p
        require(constant_index(corrected,p,primes) == 1, "corrected norm is not primitive")
        require(all(X.pow_mod(GROUP//h,f) != 1 for h in PRIMES)
                and X.pow_mod(KNOWN,f) != 1, "base subgroup test failed")
        factors16 = ring([small(int(c)) for c in p]).factor()[1]
        require(len(factors16) == 4 and all(h.degree() == 256 and e == 1 for h,e in factors16),
                "incorrect coefficient splitting")
        # All four factors are conjugate by a field automorphism fixing r.
        base = fq_default_ctx(modulus=f,var="r")
        r = base.gen()
        norm,mid,top = quartic_norm_components(base,factors16[0][0])
        require(norm == r**205*(r+1)**1024 and circle_index(mid,middle) == 1
                and circle_index(top,upper) == 1, "incorrect quartic norm or projection")
        print("Verified",taps,"constant indices",theta_index,norm_index,"and full quartic projections.")


def tower_bound():
    q = GROUP+1
    counts, rounded = [], []
    for j in range(2,10):
        d = 1 << j
        diameter = (N-1)//(512//d)
        radius = diameter//2
        def ball(dimension):
            return sum((1 << i)*comb(dimension,i)*comb(radius,i)
                       for i in range(min(dimension,radius)+1))
        bound = ball(d) + (diameter%2)*ball(d-1)
        counts.append(bound)
        step = 2*d*N
        require(pow(2,d,N) != N-1, "the constant and nonconstant parts overlap")
        rounded.append(1+step*((bound-1+step-1)//step))
    require([v.bit_length()-1 for v in counts] == [8,19,41,85,173,351,706,1416],
            "incorrect projective layer counts")
    floor = 306915609028624514345
    require(5*205-1024 == 1 and gcd(15,GROUP) == 1 and
            (q+1)*(q*q+1)*((1<<1024)-1)//15*prod(rounded)*KNOWN*floor > (1<<7868),
            "incorrect absolute order bound")
    print("The corrected element has literal sparse norm and order greater than 2^7868.")


def native_quadratic():
    f = 1+X**5+X**6+X**1221+X**1229
    base = fq_default_ctx(modulus=f,var="r")
    r,zero = base.gen(),base.zero()
    a,b = r**3+r+1,r*r+r+1
    p = r**6+r**5+1
    require(a*a+a*b+b*b == p and p == r**1221*(r+1)**8 and gcd(1221,GROUP) == 1,
            "incorrect quaternary factorization")
    primes = [h for h in relative_primes() if (GROUP+2)%h == 0]
    indices = []
    for _ in range(3):
        indices.append(circle_index((b*b/p,zero),primes))
        a,b = b,a+b
    require(indices == [1,3,1], "incorrect native quartic-height twist orders")
    print("Verified quaternary height four and relative twist indices",indices)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census",action="store_true")
    args = parser.parse_args()
    if args.census:
        census()
    minimum_lifts()
    tower_bound()
    native_quadratic()
