"""Verify single-map period cutoffs and test a proposed short period.

--period is unscaled. The field test checks the order independently
of the assertion that the maximum has been attained.
"""
import argparse
from fractions import Fraction
from itertools import combinations
from math import gcd, prod

import numpy as np

from check_1229_narrow_orders import J
from check_1229_ranked import C, GROUP, KNOWN, PRIMES, STEP, U, require
from check_1229_triangle import Y, SMALL, field, test
from check_degree_1229 import check_known_order

N = 1229
LIMIT = 15015*U
BOUND = STEP*LIMIT
L = 22612*10**12
Z = 35500000000


def harmonics():
    """Odd slot i corresponds to 2i+1. Sum dyadic lower approximations."""
    sieve = np.ones(Y//2, dtype=bool)
    sieve[0] = False
    for i in range(3, 23171, 2):
        if sieve[i//2]:
            sieve[i*i//2::i] = False
    scale = 1 << 54
    start = 1 << 22
    total = count = 0
    for j in range(start, Y//2, start):
        p = 2*(j+np.flatnonzero(sieve[j:j+start]))+1
        count += len(p)
        total += int((scale//p).sum())
    require(Y == 2**29 < 23171**2 and start*scale//2**23 < 2**63, "sieve")
    require((count, total) == (27628587, 4175464701624591), "harmonic sum")
    require(23*scale < 100*total < 100*(total+count) < 24*scale, "bracket")
    x = 2**98
    require(x//Y**3 == 2048 and x//2**69 == Y and x < J**2, "triple scales")
    lower = (1-Fraction(24, 100)-Fraction(1, 2048))*Fraction(23, 100)**3/6
    require(lower > Fraction(3, 2000) and
            (lower-Fraction(1, N-1))*x > BOUND+1, "triangle bound")
    print("Prime count and harmonic numerator", count, total)


def shifts():
    """Remove one arbitrary residue per prime of the cubing period."""
    require(LIMIT//L == 663971 and LIMIT//Z**2 == 11 and LIMIT < 10**28,
            "small multipliers")
    first = (2, 3, 5, 7, 11, 13)
    tail = (17, 19, 23, 29, 31)
    require(prod(tail) > LIMIT//L, "tail length")
    worst = []
    for k in range(len(first)+1):
        for small in combinations(first, k):
            m = prod(small)
            left = LIMIT//L//m
            cost = 1
            for p in tail:
                if p > left:
                    break
                left //= p
                cost += 1+33//(p*(2 if 2 in small else 1))
            clear = min(sum(gcd(i+j, m) == 1 for j in range(34)) for i in range(m))
            require(clear > cost, (small, clear, cost))
            worst.append(clear-cost)
    require(min(worst) >= 1 and 3**33*Y**7 < 2**256, "shift length")
    # For composite c_p, its at most three prime divisors exceed 10^7.
    for v in range(1, 12):
        require(min(sum(gcd(i+j, v) == 1 for j in range(34)) for i in range(v)) > 3,
                "composite case")
    print("Checked 64 residue sets, minimum margin", min(worst))


def ratios():
    require(N*2 == STEP and J == 1+3*STEP*U and BOUND < min(SMALL, 2**116),
            "thresholds")
    require(3*4*N < 15015 < 3*5*N and 15015 < 13*N, "four candidate ratios")
    require(13*U < min(Z**2, 3842*L) and L > 3842, "local multiplier")
    require(3*5*7*11*13 == 15015 and U == 999914523617577786, "period constants")
    # When there are two distinct ratios j,k in {1,...,4}, R=h*q
    # for the same large prime q in both local shapes. Check all q mod 12.
    survivors = []
    for h in range(1, 13):
        for q in (1, 5, 7, 11):
            signs = {}
            for j in range(1, 5):
                if h % j:
                    continue
                p = (1+STEP*(h//j)*q) % 24
                if p % 8 not in (1, 7) or p % 3 == 0:
                    continue
                signs[j] = 1 if p % 12 in (1, 11) else -1
            for i, j in combinations(signs, 2):
                if i % 2 == j % 2 and (i % 2 == 0 or signs[i] == signs[j]):
                    survivors.append((h, q, i, j))
    require(not survivors, survivors)
    print("No compatible pairs of local ratios.")


def controls():
    x, f = field((27, 50, 77))
    check_known_order(f)
    p = PRIMES[0]
    w = x.pow_mod(GROUP//p, f)
    require(p == 36871 and (p-1)//STEP == 15, "control order")
    # Find a single small prime attaining the signed period 15.
    a = next(a for a in (3, 5, 7, 11, 13, 17, 19) if
             all(pow(a, STEP*i, p) != 1 for i in (3, 5)))
    require(test(w, f, 15, GROUP) == p and pow(a, STEP*15, p) == 1, "positive")
    try:
        test(w, f, 14, GROUP)
    except ValueError:
        print("Period 15 at exponent", a, "and negative control checked.")
        return
    raise ArithmeticError("wrong period accepted")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--period", type=int)
    parser.add_argument("--taps", nargs=3, type=int, default=(27, 50, 77))
    args = parser.parse_args()
    harmonics()
    shifts()
    ratios()
    controls()
    if args.period is not None:
        require(0 < args.period < LIMIT, "short period required")
        x, f = field(tuple(args.taps))
        check_known_order(f)
        p = test(x.pow_mod(KNOWN, f), f, args.period, C)
        print("Verified root order", KNOWN*p)
