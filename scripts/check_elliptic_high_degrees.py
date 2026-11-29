#!/usr/bin/env python3
"""Check the elliptic pentanomial parameters, orbit lengths and order bounds."""

import json
from fractions import Fraction
from math import gcd, prod
from pathlib import Path

from flint import fmpz


DATA = Path(__file__).resolve().parents[1] / "data"


def check_factors(entries, expected):
    factors = {int(q): e for q, e in entries}
    if (len(factors) != len(entries) or any(e <= 0 for e in factors.values())
            or prod(q**e for q, e in factors.items()) != expected):
        raise ValueError(f"incomplete factorization of {expected}")
    for q in factors:
        if not fmpz(q).is_prime():
            raise ArithmeticError(f"composite factor {q}")
    return factors


def check_parameter(k, entries):
    n = 4**k + 2
    m = n // 3
    p = n + 1
    factors = check_factors(entries, n)
    if pow(2, n, p) != 1 or any(gcd(pow(2, n // q, p) - 1, p) != 1 for q in factors):
        raise ArithmeticError(f"Lucas certificate failed at k={k}")
    if m % 4 != 2 or m % 5 not in (1, 2):
        raise ArithmeticError("incorrect exponent class")

    if m % 5 == 1:
        u = (m - 1) // 5
        taps = (1, u + 1, 4*u + 1)
    else:
        taps = (1, (m + 3) // 5, (2*m + 1) // 5)
    if not 0 < taps[0] < taps[1] < taps[2] < m:
        raise ArithmeticError("coinciding taps")

    limit = 2**(k // 2) if k % 2 == 0 else 11 * 2**(k // 2 - 3)
    if limit**4 >= n:
        raise ArithmeticError("degree budget exceeded")
    pairs = (7 * limit**2 - 48*limit) // 48
    # The translated coordinate uses five choices per pair, and log2(5)>2.
    translated_bits = 2*pairs - n.bit_length()
    # The fifth-power root is the fifteenth power of the unshifted coordinate.
    fifth_bits = pairs - 4
    return translated_bits.bit_length()-1, fifth_bits.bit_length()-1


def orbit_degree(k, e, totient, prime_factors):
    c = ((-2)**k - 1) * pow(2, -1, e) % e
    units = {sign * pow(c, j, e) % e for j in range(3) for sign in (-1, 1)}
    if len(units) != 6 or (c*c + c + 1) % e:
        raise ArithmeticError("incorrect symmetry group")
    order = totient
    for prime in prime_factors:
        while order % prime == 0 and pow(2, order // prime, e) == 1:
            order //= prime
    if pow(2, order, e) != 1:
        raise ArithmeticError("incorrect multiplicative order")
    # The unique subgroup of size b in <2> lies in V iff its generator does.
    intersection = max(b for b in (1, 2, 3, 6)
                       if order % b == 0 and pow(2, order // b, e) in units)
    return 2 * order // intersection


def check_composite():
    k = 105
    modulus = 4**k + 3
    m = (modulus - 1) // 3
    table = json.loads((DATA / "elliptic-orbit-105.json").read_text())
    p, q = sorted(map(int, table))
    if p*q != modulus or p == q or not all(fmpz(r).is_prime() for r in (p, q)):
        raise ArithmeticError("incorrect semiprime modulus")
    factors = {}
    for r in (p, q):
        factors.update(check_factors(table[str(r)], r-1))
    degrees = []
    for e, phi in [(p, p-1), (q, q-1), (modulus, (p-1)*(q-1))]:
        degree = orbit_degree(k, e, phi, factors)
        if 3 * degree != phi or degree <= 4:
            raise ArithmeticError("fifth-power orbit counts differ")
        degrees.append(degree)
    if sum(degrees) != m or 10**11 * degree <= (10**11-1)*m:
        raise ArithmeticError("incorrect factor degrees")
    limit = 11 * 2**49
    pairs = Fraction(7*limit**2, 48) - limit
    for r in (p, q):
        pairs -= Fraction(limit**2, r) + limit
    bound = min(int(pairs), (degree//2-1)//limit**2)
    if bound <= 2**102 + 3:
        raise ArithmeticError("order bound failed")
    print(f"k=105  degrees={degrees}  log2(ord) >= {bound} - log2(5)")


def main():
    data = json.loads((DATA / "elliptic-high-degree-factors.json").read_text())
    expected = {114: (112, 111), 195: (193, 192), 392: (390, 389), 555: (553, 552)}
    if set(map(int, data)) != set(expected):
        raise ValueError("missing or extraneous parameter")
    for k, factors in data.items():
        a, b = check_parameter(int(k), factors)
        if (a, b) != expected[int(k)]:
            raise ArithmeticError(f"tabulated bounds differ at k={k}")
        print(f"k={k}  log2(ord) > 2^{a} in degree 2^{2*int(k)}+2, "
              f"> 2^{b} in one third of that degree")
    check_composite()


if __name__ == "__main__":
    main()
