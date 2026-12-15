"""Exact bounds from the second moment of reduced fractions. Run with python-flint."""

from fractions import Fraction as F
from functools import cache
from math import comb, factorial

from check_1229_quadratic_products import (
    A, GROUP, N, PAIR, R, S, SINGLE, certify, parameters, require,
)


def moments(degree, omitted, ratio):
    total, initial = parameters(degree)
    n = total - omitted
    rho = (initial * total + omitted) / n
    m = (N - 1) // degree
    h = m // 2
    t = ratio * rho
    require(m <= n and 0 < t < rho < 1, "moment parameters")
    z = F(comb(m, 2), n) / t**2
    require(z < F(1, 2), "large coefficient comparison")
    c = (1 - 2 * z) / (1 - z)

    @cache
    def error(length):
        k = length - 2 * m
        require(k >= 0, "moment range")
        return F(GROUP, n**m) * (
            factorial(m) * t**k + factorial(h) * factorial(m - h) * rho**k / c**2
        )

    return n, error


def distinct():
    for degree, omitted, ratio, length, threshold, bits in (
        (24, 0, F(3, 4), 340, 503, 2996),
        (32, 2080, F(1, 2), 132, 947, 1590),
        (40, 0, F(1, 2), 88, 816, 1376),
        (60, 0, F(3, 10), 50, 970, 1261),
    ):
        n, error = moments(degree, omitted, ratio)
        mass = 1 - error(length) - F(comb(length, 2), n) * (1 + error(length - 2))
        scale = F(n**length, GROUP * factorial(length))
        certify(f"degree {degree}, {length} distinct", mass, scale, F(threshold, 1000), bits)


def primitive():
    length = 96
    n, error = moments(40, 0, F(1, 2))
    require(n == A, "degree 40 population")

    def loss(fixed, cutoff):
        remaining = length - fixed
        return comb(remaining, cutoff + 1) * SINGLE ** (cutoff + 1) + sum(
            comb(remaining, j) * SINGLE**j * error(remaining - j)
            for j in range(cutoff + 1)
        )

    penalty = length * (length - 1) * PAIR
    require(penalty < (1 - SINGLE) ** 2, "positive main term")
    mass = (
        (1 - SINGLE) ** length * (1 - penalty / (1 - SINGLE) ** 2)
        - loss(0, 7)
        - penalty * loss(2, 6)
    )
    middle = 2 * sum(
        S + 17 * (R**k + R ** (length - k) + error(length))
        for k in range(3, length - 1)
    )
    require(mass > F(287, 10000) and middle < F(898, 100000), "ordering bounds")
    ordered = mass * (1 - F(34, length)) - middle
    for name, divisor, bits in (
        ("96 signs", factorial(length), 1595),
        ("48 over 48", factorial(length // 2)**2, 1687),
    ):
        certify(name, ordered, F(n**length, GROUP * divisor), F(95, 10000), bits)


def cyclic():
    n, error = moments(60, 0, F(3, 10))
    _, rho = parameters(60)
    require(GROUP % 2 and 51 * 50 + 7 * 51 * 47 <= 20000, "cyclic tests")
    endpoint = S + 17 * (rho + rho**50 + error(51))
    general = S + 17 * (3 * rho**2 + error(51))
    mass = 1 - error(51) - 102 * endpoint - 20000 * general
    certify("seven cyclic orders", mass, F(n**51, GROUP * factorial(51)), F(16, 1000), 1303)


if __name__ == "__main__":
    distinct()
    primitive()
    cyclic()
