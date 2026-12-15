"""Signed power grids for all degree-1229 four-test survivors."""
import argparse
from fractions import Fraction as F
from itertools import product
from math import comb, gcd, isqrt, lcm, prod
from secrets import randbelow

import gmpy2

from check_1229_ranked import C, E, J, STEP, U, require
from check_1229_excess import B
from check_degree_1229 import GROUP, PRIMES, check_known_order
from period_coordinate import mask_of
from check_factor_base import irreducible, modulus, polynomial

WIDTH = 17*2**74
WIDTH12 = 3*2**70


def ranks():
    require(J**13 > C and STEP == 2458 and C*(J-12) > STEP*J*2**931, "group size")
    require(C < 2**(86*11), "second invariant")
    limit = int(gmpy2.iroot(C, 12)[0])
    require(limit < STEP*B**2 and limit//(STEP*E) == 15995, "least prime")
    require(B == 19300000000 and E == 11204252462017780 and U == 999914523617577786,
            "local bounds")
    require((C-1) % STEP == 0 and gcd((C-1)//STEP, STEP) == 1, "signed factors")
    strip = lcm(*range(1, 3843))
    possible = {gcd((C-1)//STEP, t) for t in range(1, 15996)
                if strip % t or STEP*t*U < limit}
    require(possible == {1, 3, 17, 41, 51, 123}, "first invariant")
    require(max(sum(i % j == 0 for j in range(1, i+1)) for i in possible) == 4,
            "first divisor count")


def divisors():
    # tau(n)^6/n is a product of local factors. For p >= 64
    # the maximum is at exponent zero, and e >= 9 never improves it.
    require(10**6 < 2*9**6, "decreasing tail")
    primes = [p for p in range(2, 64) if all(p % t for t in range(2, isqrt(p)+1))]
    ratio = prod(max(F((e+1)**6, p**e) for e in range(10)) for p in primes)
    require(ratio * 2**86 < 2**(22*6), "second divisor count")


def bounds():
    # ln(2) < 7/10 by truncating exp(7/10) at its cubic term.
    x = F(7, 10)
    require(1+x+x*x/2+x**3/6 > 2 and 1+78*x+F(1, 16) < 56, "harmonic sum")
    error = sum(comb(12, i)*F(1, 2**i)*(F(1, i)+F(1, 10)) for i in range(1, 13))
    require(error < 53 and WIDTH12 > 123*10, "endpoints")
    for k in range(1, 10):
        require(sum((1+F(j, 2*k))**11/j for j in range(1, k+1)) < 112, "small k")
    require(2*(2*WIDTH12-1)**6 < 2**437, "half grids")
    require(WIDTH**11*STEP*J > C and WIDTH12**12*STEP*J > C, "box sizes")
    require((2*WIDTH)**11*123*56*2**22*2**26 < 2**931, "eleven maps")
    require((2*WIDTH12)**12*4*56*2**52 < 2**931, "twelve maps")
    print("Signed grid error below 2^-26 with 11 maps and 2^-52 with 12 maps.")


def recovery_bounds():
    require(J > STEP*32**12 and J**13 > C, "grid and divisor counts")
    require(C > (STEP*1231**12)**2, "large full modulus")
    for s, weight, repeat in [(11, (123+12)*2**22+4096, 5), (12, 4+4096, 3)]:
        failure = F(2**s*33*56*weight, 32*(J-12))
        require(failure**repeat < F(1, 2**128), "simultaneous recovery")
        print(s, "maps, one-list error below", float(failure), "with", repeat, "lists used")


def collision_multiple(w, f, order_bound, maps, difference, sign, shift):
    """Check one signed collision. Return a multiple, no minimality assumed."""
    require(sign in (-1, 1) and 0 <= shift < 1229 and any(difference), "relation")
    ratio = 1
    for a, j in zip(maps, difference, strict=True):
        require(gcd(a, order_bound) == 1, "nonunit map")
        ratio = ratio*pow(a, j, order_bound) % order_bound
    g = gcd(order_bound, ratio-sign*pow(2, shift, order_bound))
    require(w.pow_mod(g, f) == 1, "not a collision")
    return g


def positions(dimension, width):
    """Yield just the new face after increasing one side at a time."""
    yield (0,)*dimension
    sides = [1]*dimension
    for length in range(1, width):
        for axis in range(dimension):
            require(sides[axis] == length, "box order")
            ranges = [range(n) for n in sides]
            ranges[axis] = (length,)
            yield from product(*ranges)
            sides[axis] += 1


def first_projection(w, f, multiple, maps, width, *, limit):
    """Reference search for small controls. A capped search never implies absence."""
    require(w != 1 and w.pow_mod(multiple, f) == 1, "projection")
    require(width >= 1 and maps and all(gcd(a, multiple) == 1 for a in maps), "maps")
    seen = {}
    low = polynomial(1 << 24)
    for count, point in enumerate(positions(len(maps), width), 1):
        if count > limit:
            raise RuntimeError("incomplete grid")
        exponent = prod(pow(a, j, multiple) for a, j in zip(maps, point, strict=True)) % multiple
        value = w.pow_mod(exponent, f)
        for sign in (1, -1):
            z = value if sign == 1 else value.pow_mod(multiple-1, f)
            for shift in range(1229):
                for old, saved in seen.get(mask_of(z % low), ()):
                    if z == saved:
                        v = tuple(a-b for a, b in zip(old, point, strict=True))
                        g = collision_multiple(w, f, multiple, maps, v, sign, shift)
                        return g, count
                z = (z*z) % f
        seen.setdefault(mask_of(value % low), []).append((point, value))
    return multiple, width**len(maps)


def signed_key(w, f, multiple, exponent):
    """Return a canonical conjugate or inverse and its sign and shift."""
    best = None
    low = polynomial(1 << 24)
    for sign in (1, -1):
        z = w.pow_mod(sign*exponent % multiple, f)
        for shift in range(1229):
            prefix = mask_of(z % low)
            if best is None or prefix <= best[0]:
                candidate = (prefix, mask_of(z), sign, shift)
                if best is None or candidate < best:
                    best = candidate
            z = (z*z) % f
    return best[:2], best[2], best[3]


def split_projection(w, f, multiple, maps, width, *, limit):
    """Find the first collision stage by matching two lists of half differences."""
    dim = len(maps)
    require(dim > 0 and dim % 2 == 0 and width >= 1, "shape")
    require(w != 1 and w.pow_mod(multiple, f) == 1, "projection")
    require(all(gcd(a, multiple) == 1 for a in maps), "nonunit")
    if 2*(2*width-1)**(dim//2) > limit:
        raise RuntimeError("incomplete grid")
    tables = []
    for start, direction in [(0, 1), (dim//2, -1)]:
        table = {}
        for u in product(range(1-width, width), repeat=dim//2):
            e = prod(pow(maps[start+i], direction*j, multiple)
                     for i, j in enumerate(u)) % multiple
            stage = max((dim*(abs(j)-1)+start+i+1 for i, j in enumerate(u) if j),
                        default=0)
            key, sign, shift = signed_key(w, f, multiple, e)
            entries = table.setdefault(key, {})
            if bool(stage) not in entries or stage < entries[bool(stage)][0]:
                entries[bool(stage)] = (stage, u, sign, shift)
        tables.append(table)
    best = None
    left, right = tables
    for key in left.keys() & right.keys():
        for a, b in product(left[key].values(), right[key].values()):
            stage = max(a[0], b[0])
            if stage and (best is None or stage < best[0]):
                best = stage, a[1]+b[1], a[2]*b[2], (b[3]-a[3]) % 1229
    if best is None:
        return multiple, None
    return collision_multiple(w, f, multiple, maps, *best[1:]), best[0]


def control():
    p, q = PRIMES[:2]
    f = modulus(1229, (293, 343, 786))
    require(irreducible(f), "control field")
    check_known_order(f)
    w = polynomial(2).pow_mod(GROUP//p, f)
    require((p, q) == (36871, 46703) and (p-1) == STEP*15, "control primes")
    require(all(pow(15, (p-1)//k, p) != 1 for k in (2, 3, 5, 1229)), "generator")
    maps = [pow(15, 1 << i, p*q) for i in range(4)]
    require(split_projection(w, f, p*q, maps, 2, limit=18) == (p, 4), "split match")
    require(first_projection(w, f, p*q, maps, 2, limit=16) == (p, 16), "first match")
    require(w.pow_mod(15**15, f) == w.pow_mod((-2**1200) % p, f), "signed shift")
    require(collision_multiple(w, f, p*q, maps, [1]*4, -1, 1200) == p, "control")
    require(collision_multiple(w, f, p*q, maps, [-1]*4, -1, 29) == p, "inverse")


def sample(n):
    for _ in range(n):
        a = randbelow(C)
        while gcd(a, C) != 1:
            a = randbelow(C)
        yield a


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", type=int, choices=[11, 12])
    args = parser.parse_args()
    ranks()
    divisors()
    bounds()
    recovery_bounds()
    control()
    if args.sample:
        print(*sample(args.sample))


if __name__ == "__main__":
    main()
