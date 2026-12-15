"""Exact counting bounds for three quadratic fractions in degree 1229."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, gcd, prod

from check_1229_quadratic_products import A, GROUP, N, PRIMES, R, error, parameters, require
from check_1229_twelve import C, J


def main():
    n8, n10 = (parameters(d)[0] for d in (8, 10))
    require((n8, n10, A) == (30, 99, 27487764474), "irreducible counts")
    require(all(d//gcd(d, 20) == 2
                for d in (8, 40)), "quadratic splitting")
    require(20 % 10 == 0 and 2*(15*40+10) < N, "linear splitting and uniqueness")
    require(30*40+2*10+8 < N and 30*40+10+8 < N, "moment degrees")
    require(C*prod(PRIMES) == GROUP and len(PRIMES) == 4 and J**13 > C,
            "cofactor inputs from the twelve-factor theorem")
    reciprocal = sum(F(1, p) for p in PRIMES) + F(12, J)
    vectors = [v for v in product((-1, 0, 1), repeat=6)
               if min(v) != max(v) and v < tuple(-a for a in v)]
    require(len(vectors) == 363 and min(PRIMES) > 2 and J > 2, "tests")
    for v in vectors:
        c = max(v, key=v.count)
        require(30 <= 15*v.count(c) <= 75 and max(abs(a-c) for a in v) <= 2,
                "free labels and nontrivial character")
    d = error(90)*2/(n10**2*n8)
    loss = len(vectors)*(reciprocal + 16*(R**15+d))
    repeat40 = F(comb(90, 2), A)*(1+d/R**2)
    repeat10 = F(6, n10)*(1+error(90)/(n10*n8))
    repeat8 = F(1, n8)*(1+2*error(90)/n10**2)
    mass = 1-d-loss-repeat40-repeat10-repeat8
    count = mass*A**90*n10**4*n8**2/(GROUP*factorial(15)**6)
    require(d < F(131, 10**6) and loss < F(778, 1000), "character bounds")
    require(repeat40+repeat10+repeat8 < F(95, 1000), "collisions")
    require(mass > F(126, 1000) and count > 2**1683, "ordered triples")
    print("363 tests, mass above 0.126, more than 2^1683 ordered triples")


if __name__ == "__main__":
    main()
