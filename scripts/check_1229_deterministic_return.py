"""Deterministic order recovery from a common signed return under Dirichlet GRH.

Use --time M for a raw common signed return on the primes through 106702.
Every claimed order is verified by powering, independently of the hypothesis.
"""
import argparse
from fractions import Fraction
from math import gcd, prod

import gmpy2

from check_1229_arbitrary_return import exact_order, field, powers
from check_1229_ranked import C, GROUP, J, KNOWN, PRIMES, STEP, require
from check_1229_return_digits import saturate

LIMIT = 426809
SMALL = LIMIT//4


def sieve():
    flags = bytearray([1])*(LIMIT+1)
    out = []
    for p in range(2, LIMIT+1):
        if flags[p]:
            out.append(p)
            for i in range(p*p, LIMIT+1, p):
                flags[i] = 0
    return out


BASES = sieve()


def log_bounds(x):
    z = (x-1)/(x+1)
    require(0 <= z <= Fraction(1, 3), "logarithm range")
    lo = 2*sum(z**j/j for j in range(1, 19, 2))
    return lo, lo+2*z**19/(19*(1-z*z))


def bounds():
    require(2**942 < C < 2**943 and C*KNOWN == GROUP and J > LIMIT > 3000,
            "cofactor range")
    lo, hi = log_bounds(Fraction(2))
    a, b = log_bounds(Fraction(C, 2**942))
    require(LIMIT < (942*lo+a)**2 < (942*hi+b)**2 < LIMIT+1, "logarithm")
    small = [p for p in BASES if p <= SMALL]
    require((len(small), small[-1], len(BASES), BASES[-1]) ==
            (10169, 106699, 35910, 426799), "prime counts")
    require(SMALL == 106702 and STEP == 2458, "cutoffs")
    print("10168 odd field maps and at most 35910 integer bases.")


def split(n, exponent, bases=BASES):
    """One pass, intersect at the early bases and keep full local powers on splits."""
    require(n > 1 and exponent > 0, "inputs")
    odd = exponent//(exponent & -exponent)
    levels = (exponent//odd).bit_length()-1
    blocks = [n]
    for a in bases:
        answer = powers(blocks)
        if answer is not None:
            return answer, a
        active = prod(blocks)
        require(gcd(a, active) == 1, "nonunit base")
        value = int(gmpy2.powmod(a, odd, active))
        for j in range(min(levels, n.bit_length())+1):
            if value == 1:
                break
            pieces = []
            for b in blocks:
                c = saturate(b, value-1)
                pieces.extend(v for v in (c, b//c) if v > 1)
            blocks = pieces
            if j < levels:
                value = value*value % active
        if a <= SMALL:
            # Do not truncate the exponent in this gcd, even at a repeated prime.
            if levels > n.bit_length() and value != 1:
                value = int(gmpy2.powmod(a, exponent, active))
            blocks = [v for b in blocks if (v := gcd(b, value-1)) > 1]
            require(blocks, "no projected factor retained")
    answer = powers(blocks)
    require(answer is not None, "unresolved prime pair")
    return answer, None


def control():
    p, q, r, s = PRIMES
    x, f = field((27, 50, 77))
    m = (p-1)*(r-1)*(2**200+1)
    factors, stop = split(GROUP, m)
    require(prod(factors) % (p*r) == 0 and set(factors) <= set(PRIMES), "filter")
    w = x.pow_mod(GROUP//(p*r), f)
    require(exact_order(w, f, factors) == p*r and
            exact_order(w.pow_mod(p, f), f, factors) == r, "orders")
    print("Known control factors", factors, "next unused base", stop)
    # At q, 19 divides the group order but is absent from the exponent.
    # Keep this prime as a possible exceptional factor by using only late bases.
    bases = [a for a in BASES if a > SMALL]
    require((q-1) % 19 == 0 and (p-1) % 19 and (r-1) % 19, "exceptional prime")
    extra, stop = split(p*p*q*r, (p-1)*(r-1), bases)
    require(extra == [p, p, q, r], "exception and square")
    print("Square and exceptional prime separated, next unused base", stop)


def recover(taps, time):
    x, f = field(taps)
    factors, _ = split(C, STEP*time)
    return exact_order(x, f, list(PRIMES)+factors)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", type=int)
    parser.add_argument("--taps", nargs=3, type=int, default=(27, 50, 77))
    args = parser.parse_args()
    bounds()
    control()
    if args.time is not None:
        print("Verified order", recover(args.taps, args.time))
