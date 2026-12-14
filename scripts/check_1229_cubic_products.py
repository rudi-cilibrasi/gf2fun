"""Exact mass and multiplicity bounds for three height-510 fractions."""

from fractions import Fraction as F
from math import comb, factorial, isqrt

from check_1229_quadratic_products import B, GROUP, N, S, T, parameters, require


def upper_root(x):
    scale = 10**16
    return F(1 + isqrt(x.numerator * scale**2 // x.denominator), scale)


def main():
    a, rho = parameters(30)
    m = a * (1 - S - 17 * rho)
    require(a == 35790267 and m > 12967209, "primitive degree-30 choices")
    require(19 * 60 + 3 * 30 == N + 1 and 2 * 510 < N, "degree bounds")
    error = 2 * GROUP * factorial(19) * factorial(3) * T**10 / (B**19 * m**3)
    require(error < F(975, 100000), "total mass error")

    def charge(k):
        u = S + 17 * T**k
        return u + error * upper_root(u)

    divisors = 6 * (16 * charge(1) + 2 * (2**8 - 9) * charge(2))
    fractions = 3 * (S + 17 * (T**16 + error))
    repeats = comb(48, 2) * (1 + error / T**2) / B
    repeats += comb(6, 2) * (1 + error * m / 6) / m
    require(divisors < F(360, 1000) and fractions < F(498, 1000)
            and repeats < F(25, 1000), "loss bounds")
    mass = 1 - error - divisors - fractions - repeats
    count = mass * B**48 * m**6 / (GROUP * factorial(8)**6)
    require(mass > F(108, 1000) and count > 2**1414, "triple count")
    print("Good mass above 0.108, more than 2^1414 ordered triples.")


if __name__ == "__main__":
    main()
