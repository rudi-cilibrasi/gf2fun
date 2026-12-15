"""Exact inequalities for simultaneous primitivity of all proper subproducts."""

from fractions import Fraction as F
from math import comb, factorial

from check_1229_quadratic_products import GROUP, N, PRIMES, certify, parameters, require


def check(degree, length, threshold, bits):
    p, q = PRIMES[:2]
    require((p, q) == (36871, 46703) and min(PRIMES[2:]) > 2**70, "prime split")
    k = p * q
    n, rho = parameters(degree)
    m = (N - 1) // degree
    h = length - 1
    u, v = p // (2 * h), q // (2 * h)
    require(h * (2 * u - 1) < p - 1 and h * (2 * v - 1) < q - 1, "no wrap")
    a = F(u * v, k) - rho
    require(0 < rho < a < 1, "normalization")
    r = rho / a
    b = 1 + k * rho

    def error(j):
        require(j >= 2 * m, "moment range")
        return F(GROUP * factorial(m), n**m) * r**(j - 2 * m) / a**m

    deviation = r * b + error(length)
    # Each nonempty subset of the first h positions gives two tests,
    # for its own product and for its complement.
    special = (
        (1 + r * b) * ((1 + r)**h - 1)
        + b * r**h
        + b * r * (1 + r)**h
    )
    loss = 15 * 2**length * ((1 + deviation) / 2**70 + error(length)) + 30 * special
    repeats = F(comb(length, 2), n) * (k + error(length - 2)) / a
    mass = 1 - deviation - loss - repeats
    scale = F(n**length, GROUP * factorial(length)) * a**h
    certify(f"degree {degree}, {length} factors", mass, scale, F(threshold, 1000), bits)


if __name__ == "__main__":
    for row in (
        (76, 65, 244, 2104),
        (80, 57, 956, 1953),
        (84, 51, 949, 1844),
        (96, 39, 447, 1628),
        (100, 36, 971, 1564),
        (120, 27, 915, 1434),
    ):
        check(*row)
