"""Exact inequalities for short products and the four-prime projection.

Run with python-flint. The prime floor used here is proved separately
by check_1229_floor_70.py. No log of the target is an input.
"""

from fractions import Fraction as F
from math import comb, factorial, gcd, prod

from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES, N
from flint import fmpz


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def parameters(d):
    counts = {}
    for j in range(1, d + 1):
        if d % j == 0:
            counts[j] = (1 << j) - sum(t for e, t in counts.items() if j % e == 0)
    n, rem = divmod(counts[d], d)
    require(not rem and gcd(d, N) == 1 and d % 2 == 0, "constant degree")
    error = (N - 1) * (1 << (d // 2)) + (1 << d) - counts[d]
    return n, F(error, counts[d])


A, R = parameters(40)
B, T = parameters(60)
S = sum(F(1, p) for p in PRIMES) + F(13, 2**70)
SINGLE = S + 17 * R
PAIR = S + 17 * R**2


def error(length):
    require(length >= 60 and 30 * 40 < N, "moment range")
    return F(GROUP * factorial(30), A**30) * R ** (length - 60)


def certify(name, mass, count, threshold, bits):
    require(mass > threshold and mass * count > 2**bits, name)
    print(name, "mass above", threshold, "count above 2^" + str(bits))


def full_products():
    mass = 1 - error(91) - F(comb(91, 2), A) * (1 + error(89))
    certify("91 distinct", mass, F(A**91, GROUP * factorial(91)), F(975, 1000), 1461)
    length = 99

    def loss(fixed, cutoff):
        n = length - fixed
        return comb(n, cutoff + 1) * SINGLE ** (cutoff + 1) + sum(
            comb(n, j) * SINGLE**j * error(n - j) for j in range(cutoff + 1)
        )

    # Replace the unknown probability of a bad single label by its upper
    # bound only after factoring out the probability all singles are good.
    penalty = length * (length - 1) * PAIR
    require(penalty < (1 - SINGLE) ** 2, "positive simultaneous main term")
    simultaneous = (
        (1 - SINGLE) ** length * (1 - penalty / (1 - SINGLE) ** 2)
        - loss(0, 7)
        - penalty * loss(2, 6)
    )
    scale = F(A**length, GROUP * factorial(length))
    certify("99 singles and signed pairs", simultaneous, scale, F(2046, 100000), 1680)
    middle = 2 * sum(
        S + 17 * (R**k + R ** (length - k) + error(length)) for k in range(3, length - 1)
    )
    require(middle < F(927, 100000), "intermediate products")
    path = F(length - 2 * 17, length) * simultaneous - middle
    certify("99 with prefixes and suffixes", path, scale, F(416, 100000), 1678)
    balanced = F(32, 49) * simultaneous - middle
    certify(
        "50 over 49",
        balanced,
        F(A**length, GROUP * factorial(50) * factorial(49)),
        F(409, 100000),
        1773,
    )


def projected_products():
    def base(e):
        return 1 - e - 26 * (F(1, 2**70) + e)

    uniform = base(KNOWN * R**30) - F(comb(30, 2), A) * (1 + KNOWN * R**28)
    certify(
        "30 quadratic factors", uniform, F(A**30, KNOWN * factorial(15) ** 2), F(452, 1000), 672
    )
    mixed_error = KNOWN * R**27 * T**2

    def bad(k):
        # At most three coefficient values. The largest class has
        # size 29-k, and the other two each have size at most k.
        return S + 17 * (mixed_error + R**k + 2 * R ** (29 - k))

    mixed = base(mixed_error) - 29 * bad(1) - 29 * 28 * bad(2) - 2 * bad(14)
    certify(
        "27 quadratic and 2 cubic factors",
        mixed,
        F(A**27 * B**2, KNOWN * factorial(15) * factorial(12) * 2),
        F(125, 1000),
        684,
    )


if __name__ == "__main__":
    require(
        N == 1229
        and fmpz(N).is_prime()
        and KNOWN == prod(PRIMES)
        and all(fmpz(p).is_prime() for p in PRIMES)
        and len(set(PRIMES)) == 4
        and GROUP == KNOWN * COFACTOR == (1 << N) - 1
        and gcd(KNOWN, COFACTOR) == 1
        and COFACTOR < 2 ** (14 * 70),
        "group parameters",
    )
    require(A == 27487764474 and B == 19215358392200893 and 0 < T < R < 1, "labels")
    full_products()
    projected_products()
