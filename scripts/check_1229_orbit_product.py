"""Verify the sharp product length for five prime-power requirements and
the two-map orbit cutoffs. No orbit size for a sparse root is assumed.
"""
from itertools import permutations
from math import gcd

from check_1229_ranked import STEP, U, require


def pairs(m):
    return [(i, j) for i in range(1, m) for j in range(1, m+1-i) if gcd(i, j) == 1]


def coverable(points, primes, left):
    """Can left additional projective classes cover the remaining pairs?"""
    if len(points) <= left:
        return True
    if left == 0:
        return False
    a, b = points[0]
    for p in (*primes, 0):
        # p=0 represents a fresh prime larger than every cross determinant.
        rest = [(i, j) for i, j in points if (a*j-b*i) % p] if p else points[1:]
        if coverable(rest, tuple(q for q in primes if q != p), left-1):
            return True
    return False


def two_generators(features, length):
    pts = pairs(length)
    cap = max(abs(i*b-j*a) for i, j in pts for a, b in pts)
    require(cap == length*(length-2), "determinant")
    primes = tuple(p for p in range(2, cap+1) if all(p % d for d in range(2, p)))
    # Larger private primes never divide the corresponding coefficient.
    small = [p for p in primes if p < length]
    for p, q in permutations(small+[101, 103], 2):
        remaining = [z for z in pts if z[0] % p and z[1] % q]
        available = tuple(r for r in primes if r not in (p, q))
        require(not coverable(remaining, available, features-2), (p, q))
    print(features, "requirements, length", length, "pairs", len(pts))


def verify():
    two_generators(4, 5)
    two_generators(5, 7)
    # Private primes 7 and 11, shared primes 2, 3 and 5.
    for a, b in pairs(6):
        require((a+b) % 2 == 0 or (2*a-b) % 3 == 0 or (4*a-b) % 5 == 0,
                "six-factor obstruction")
    require(U == 999914523617577786 and STEP == 2458, "base")
    for n, t, target in [(4, 3*5*7*11, 1004597056647412580352001),
                         (5, 3*5*7*11*13, 3516003466758935669637121)]:
        cutoff = STEP*U*t
        require(target < cutoff < 97102924496202464633896200, "orbit cutoff")
        require(cutoff*t**2 < 2**116, "rank two")
        print(n, t, cutoff)


if __name__ == "__main__":
    verify()
