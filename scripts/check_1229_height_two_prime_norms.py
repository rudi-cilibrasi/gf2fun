#!/usr/bin/env python3
"""Exact constants for prescribed prime norms in the (6,246) model."""

from fractions import Fraction
from math import isqrt


Q = 1 << 20
GROUP = (1 << 1229) - 1
PRIME_RECIPROCALS = Fraction(1, 36871) + Fraction(1, 46703) + Fraction(15, 1 << 64)


def prime_count(degree, cache):
    """Use the exact decomposition of the degree-d von Mangoldt sum."""
    if degree not in cache:
        proper = {1} if degree > 1 else set()
        for divisor in range(2, isqrt(degree) + 1):
            if degree % divisor == 0:
                proper.update((divisor, degree // divisor))
        powers = sum(e * prime_count(e, cache) for e in proper)
        cache[degree], remainder = divmod(Q**degree - powers, degree)
        assert remainder == 0
    return cache[degree]


def main():
    # For d >= 124, Q**(d/2) >= 2**1240. Allow for the omitted
    # conductor prime in degree 1229, as well as the trivial L-factor.
    sqrt_min = 1 << 1240
    uniform = 1227 + Fraction(Q, Q - 1) + Fraction(1 + 1229, sqrt_min)
    assert uniform * GROUP / sqrt_min < Fraction(3, 5)

    counts = {}
    for degree, length in [(2, 127), (4, 42), (8, 18), (16, 9), (32, 4), (63, 2), (64, 2)]:
        primes = prime_count(degree, counts)
        powers = Q**degree - degree * primes
        bias = Fraction(1227 * (1 << (10 * degree)) + 1 + powers, degree * primes)
        error = (GROUP - 1) * bias**length
        assert error < Fraction(1, 200) and (GROUP - 1) * bias**(length - 1) >= 1
        print(f'degree {degree}: length {length}, relative error < 1/200')

        if degree == 2:
            assert primes == 549_755_289_600
            # For each prime p the coset failure probability is <= 1/p+(1-1/p)*bias.
            failure = PRIME_RECIPROCALS + (17 - PRIME_RECIPROCALS) * bias
            assert failure < Fraction(1, 50)
            for shifts, minimum in [(1, 538_783_603_010), (50, 1_170_960_076)]:
                lower = (1 - shifts * failure) * primes
                assert lower.numerator // lower.denominator + 1 == minimum
                print(f'  {shifts} shifts: at least {minimum:,} monic quadratics')

        if degree in (63, 64):
            missing_fraction = (GROUP - 1) * bias**2
            shifts = {63: 1335, 64: 36866}[degree]
            assert survivor_fraction(shifts) > shifts * missing_fraction
            assert survivor_fraction(shifts + 1) <= (shifts + 1) * missing_fraction
            print(f'  {shifts:,} prescribed shifts simultaneously primitive prime norms')

    # For all d >= 65, use 1229 * Q**(-d/2) for the character bias.
    min_root = 1 << 650
    proper = Fraction(Q, Q - 1)
    assert (1227 + proper + Fraction(1, min_root)
            < 1229 * (1 - proper / min_root - Fraction(1229, min_root**2)))
    uniform_missed = GROUP * Fraction(1229, min_root)**2
    assert survivor_fraction(36870) > 36870 * uniform_missed
    print('every degree >= 65: sharp threshold of 36,870 prescribed shifts')


def survivor_fraction(shifts):
    return ((1 - Fraction(shifts, 36871)) * (1 - Fraction(shifts, 46703))
            * (1 - Fraction(15 * shifts, 2**64)))


if __name__ == '__main__':
    main()
