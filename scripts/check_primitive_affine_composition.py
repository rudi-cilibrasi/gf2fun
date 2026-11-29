"""Verify the degree-132 and degree-1020 primitive affine spaces with FLINT."""

import json
from math import prod
from pathlib import Path

from flint import fmpz, nmod_poly

from check_product_range import prime_index_powers


def divisors_of_1020_order():
    table = Path(__file__).resolve().parents[1] / "data/mersenne-2945-3072.json"
    candidates = json.loads(table.read_text())["3060"]
    assert prod(candidates) == 2**3060 - 1
    remaining = 2**1020 - 1
    factors = []
    for p in sorted(set(candidates)):
        if remaining % p:
            continue
        exponent = 0
        while remaining % p == 0:
            remaining //= p
            exponent += 1
        factors.append((p, exponent))
    assert remaining == 1 and len(factors) == 45
    return factors


def key(poly):
    return bytes(map(int, poly.coeffs()))


def check_case(x, outer, relative_degree, j, factors, weight):
    modulus = outer(x**relative_degree + x**2)
    n = relative_degree * outer.degree()
    s = 2**j
    assert modulus.degree() == n and sum(map(int, modulus.coeffs())) == weight
    assert modulus.factor() == (1, [(modulus, 1)])
    order = 2**n - 1
    assert prod(int(p)**e for p, e in factors) == order
    primes = [int(p) for p, _ in factors]
    assert all(fmpz(p).is_prime() for p in primes)

    unit = x.pow_mod(order // (s - 1), modulus)
    one = nmod_poly([1], 2)
    zero = nmod_poly([], 2)
    scalars = [one]
    for _ in range(s - 2):
        scalars.append((scalars[-1] * unit) % modulus)
    assert (scalars[-1] * unit) % modulus == one
    assert len({key(a) for a in scalars}) == s - 1
    constants = [zero, *scalars]

    # Every scalar is trivial in every prime-index quotient.
    for p in primes:
        assert (order // p) % (s - 1) == 0
    for b in constants:
        assert all(value != 1 for _, value in prime_index_powers(x + b, order, primes, modulus))

    # A conjugacy between az+b and cz+d implies the same Frobenius
    # sends x into this plane, since Frobenius permutes the constants.
    plane = {key((a * x + b) % modulus) for a in scalars for b in constants}
    assert len(plane) == s * (s - 1)
    conjugate = x
    for _ in range(1, n):
        conjugate = conjugate**2 % modulus
        assert key(conjugate) not in plane
    assert conjugate**2 % modulus == x
    print(f"Degree {n}, weight {weight}, {len(plane)} distinct primitive orbits, "
          f"affine space of {s**2 // 2} elements.")


def check():
    x = nmod_poly([0, 1], 2)
    check_case(x, x**12 + x**11 + x**10 + x**4 + 1, 11, 2,
               fmpz(2**132 - 1).factor(), 19)
    check_case(x, x**60 + x**18 + x**9 + x**4 + 1, 17, 4,
               divisors_of_1020_order(), 27)


if __name__ == "__main__":
    check()
