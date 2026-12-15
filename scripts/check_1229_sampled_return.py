"""Verify sparse orders from common signed returns on sampled prime maps.

Use --draw FILE to save the maps before finding a time. Pass --maps FILE
and --time M to test a common signed return M (without multiplying by 2458).
Returned orders are verified even for a nonrandom list or an incorrect time.
"""
import argparse
from fractions import Fraction as F
from math import gcd, prod
from pathlib import Path
from random import Random
from secrets import randbelow

import gmpy2
from flint import fmpz

from check_1229_arbitrary_return import DRAWS, exact_order, field, planted, recover
from check_1229_orbit_gap import (
    C, GROUP, J, KNOWN, PRIMES, SMALL, STEP, require, tail, weight,
)

COUNT = 4800
FIXED = [a for a in range(2, 4097) if fmpz(a).is_prime()]


def sample(draw=randbelow):
    while True:
        r = draw(sum(range(13, 73)))
        for j in range(13, 73):
            if r < j:
                break
            r -= j
        low = 1 << (j-1)
        a = low+draw(low)
        if draw(a) < low and fmpz(a).is_prime():
            return a


def maps(draw=randbelow):
    return FIXED+[sample(draw) for _ in range(COUNT)]


def bounds():
    require(len(FIXED) == 564 and J**13 > C and 2**72 < J and C < 2**944,
            "inputs")
    require(C*KNOWN == GROUP and STEP == 2458 and DRAWS == 14, "field")
    require(all(tail(k) < 3 for k in range(12, 73)), "weight tails")
    loss = sum(F(1, p*p) for p in SMALL)+F(1, 47)+F(80, 4096)+F(4, 12)
    require((1-loss)/4 > F(1, 24), "base rectangle")
    f = weight(72, 5)
    require(int(24/f[236]**2) == 252381 < 2**18, "local index")
    require(F(13, 12)*74 < 81, "sampling weights")
    failure = 12*(2**36+472)*F(79, 81)**COUNT
    require(failure < F(1, 2**133) and
            failure+F(132, 1229**14) < F(1, 2**128), "joint failure")
    print("5364 prime maps, index at most 252381 at small primes, failure below 2^-128.")


def check_list(values):
    require(values[:564] == FIXED and len(values) == len(FIXED)+COUNT and
            all(4096 < a < 2**72 and fmpz(a).is_prime() for a in values[len(FIXED):]),
            "invalid list")


def retain(n, exponent, values):
    require(exponent > 0, "time")
    g = n
    for a in values:
        g = gcd(g, int(gmpy2.powmod(a, exponent, g))-1)
        if g == 1:
            break
    return g


def solve(x, f, values, time, draw=randbelow):
    check_list(values)
    g = retain(C, STEP*time, values)
    require(g > 1 and x.pow_mod(KNOWN*g, f) == 1, "time fails the multiple test")
    factors = recover(g, STEP*time, bits=18, draw=draw)
    require(factors is not None and prod(factors) == g, "unresolved partition")
    return exact_order(x, f, list(PRIMES)+factors)


def controls():
    rng = Random(1229)
    values = maps(rng.randrange)
    check_list(values)
    p, q, r, s = PRIMES
    require(all(gcd(a, GROUP) == 1 for a in values), "control map")
    exponent = (p-1)*(r-1)*(2**200+1)
    g = retain(GROUP, exponent, values)
    require(g == p*r, "control filter")
    factors = recover(g, exponent, bits=18, draw=rng.randrange)
    require(factors == [p, r], "control split")
    x, f = field((27, 50, 77))
    w = x.pow_mod(GROUP//(p*r), f)
    require(exact_order(w, f, factors) == p*r and
            exact_order(w.pow_mod(p, f), f, factors) == r, "field orders")
    print("Retained primes", factors, "and verified both projected orders.")
    planted(18)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--draw", type=Path)
    parser.add_argument("--maps", type=Path)
    parser.add_argument("--time", type=int)
    parser.add_argument("--taps", nargs=3, type=int, default=(27, 50, 77))
    args = parser.parse_args()
    if (args.maps is None) != (args.time is None):
        parser.error("pass both --maps and --time")
    bounds()
    controls()
    if args.draw:
        with args.draw.open("x") as output:
            for a in maps():
                print(a, file=output)
    if args.maps:
        chosen = list(map(int, args.maps.read_text().split()))
        print("Verified order", solve(*field(args.taps), chosen, args.time))
