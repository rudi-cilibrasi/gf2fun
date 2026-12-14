"""Audit both signs of the three Lucas searches and the prime-power cutoffs.

For full recomputation of the 144 Williams products use
check_1229_plus_cover.py --replay (GMP-ECM 7.0.5).
"""
import argparse
from math import gcd, isqrt

from check_1229_floor_69 import FLOOR
from check_1229_plus_cover import (
    BOUND, CLASSES, COFACTOR, SIEVE, SMALL, STEP, require, verify_plus,
)
from check_1229_both_sides import check_minus

CAP = 2**73+1
THRESHOLD = CAP*SIEVE
DEGREE = STEP//2


def signs(a):
    """Quadratic characters of -4, -12, and 2+sqrt(2) respectively."""
    return (1 if a % 4 == 1 else -1, 1 if a % 3 == 1 else -1,
            1 if a % 16 in (1, 15) else -1)


def test_signs():
    # Test both square roots of 2, using Euler's criterion directly.
    seen = set()
    for p in range(7, 20000, 2):
        if p % 8 not in (1, 7) or any(p % i == 0 for i in range(3, isqrt(p)+1, 2)):
            continue
        root = next(t for t in range(1, p) if t*t % p == 2)
        for s in (root, -root):
            ds = (-4, -12, 2+s)
            actual = tuple(pow(d, (p-1)//2, p) for d in ds)
            require(actual == tuple(v % p for v in signs(p)), 'Euler criterion mismatch')
        seen.add(p % 48)
    classes = {a for a in range(48) if a % 8 in (1, 7) and a % 3}
    require(classes == seen and CLASSES == (-4, -12, 2+(1 << 615)),
            'missing residue class or changed trace')
    require([a for a in classes if 1 not in signs(a)] == [23]
            and [a for a in classes if -1 not in signs(a)] == [1],
            'unexpected exceptional class')
    return sorted(classes)


def audit():
    args = argparse.Namespace(replay=False)
    _, end = verify_plus(args)
    cutoff = check_minus(args)
    require(1+STEP*cutoff == FLOOR, 'wrong prime floor')
    require(end == BOUND == 1_267_672_796_495_470 and SMALL == 10**6
            and SIEVE == 10**8, 'wrong exponent parameters')
    require(SIEVE**2 <= CAP and SMALL**2 > SIEVE and BOUND**2 > THRESHOLD,
            'residual prime-power argument failed')
    require(2**100+1 <= 2*THRESHOLD and 2**110 <= STEP*THRESHOLD,
            'incorrect sign thresholds')
    classes = test_signs()
    require(COFACTOR % 48 == 31 and 23**2 % 48 == 1,
            'wrong product class')
    require((FLOOR+1)**11 * (2**100)**2 > COFACTOR,
            'two large factors possible')
    large = {31, 31*23 % 48}
    require(large == {31, 41} and min(gcd(a-1, 48) for a in large) == 6
            and (FLOOR+1)**12 * 6*DEGREE*THRESHOLD > COFACTOR,
            'wrong largest-factor bound')
    for a in classes:
        print(a, signs(a))
    print('R exceeds', end, 'through 2^100 on the plus side and 2^110 on the minus side,')
    print('except for residues 1 and 23 modulo 48 respectively.')
    return cutoff


if __name__ == '__main__':
    audit()
