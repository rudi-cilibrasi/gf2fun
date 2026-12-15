"""Deterministic signed-return recovery using the two common roots of unity.

--time M supplies a raw common signed return for every prime through 2^bits.
The theoretical worst case uses a very large number of integer bases.
"""
import argparse
from math import gcd, lcm, prod

from check_1229_arbitrary_return import exact_order, field, powers
from check_1229_one_map import split
from check_1229_orbit_gap import (
    C, GROUP, J, KNOWN, PRIMES, STEP, require, weight,
)

LIMITS = {52: 141, 60: 166, 64: 178, 68: 191, 72: 203}


def bounds():
    require(J > 2**72 and J**13 > C and STEP == 2*1229 and GROUP == C*KNOWN,
            "cofactor")
    for bits, t in LIMITS.items():
        f = weight(bits)
        def density(j):
            return f[j]**2/4+f[j-1]**2/16
        require(STEP*density(t) > 1 >= STEP*density(t+1), "signed density")
        print(bits, t, "index at most", int(1/density(t)))
    require(STEP*2**191 < 2**203, "unscaled return")


def partition(n, m, end):
    """Interleave the gcd filter with saturated splits. Return on certification."""
    require(n > 1 and m > 0, "inputs")
    blocks = [n]
    for a in range(2, end+1):
        g = prod(blocks)
        require(gcd(a, g) == 1, "nonunit")
        keep = gcd(g, pow(a, STEP*m, g)-1)
        require(keep > 1, "empty filter")
        next_blocks = []
        for block in blocks:
            b = gcd(keep, block)
            if b > 1:
                next_blocks.extend(split(b, [(a, m)]))
        blocks = next_blocks
        result = powers(blocks)
        if result is not None:
            return result, a
    raise ArithmeticError("unresolved pair")


def controls():
    x, f = field((27, 50, 77))
    p, q = PRIMES[:2]
    m = lcm(p-1, q-1)//STEP
    w = x.pow_mod(GROUP//(p*q), f)
    factors, last = partition(GROUP, m, 100)
    require(factors == [p, q] and exact_order(w, f, factors) == p*q, "order")
    print("Control order", p*q, "last base", last)
    factors, last = partition(p*p*q, p*m*STEP**2, 100)
    require(factors == [p, p, q], "square and redundant powers")
    print("Repeated factor separated, last base", last)


def recover(taps, m, bits):
    require(0 < STEP*m <= 2**LIMITS[bits], "scaled exponent")
    x, f = field(taps)
    factors, last = partition(C, m, 2**bits)
    print("Last base", last)
    return exact_order(x, f, list(PRIMES)+factors)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", type=int)
    parser.add_argument("--bits", type=int, choices=LIMITS, default=72)
    parser.add_argument("--taps", type=int, nargs=3, default=(27, 50, 77))
    args = parser.parse_args()
    bounds()
    controls()
    if args.time is not None:
        print("Verified order", recover(args.taps, args.time, args.bits))
