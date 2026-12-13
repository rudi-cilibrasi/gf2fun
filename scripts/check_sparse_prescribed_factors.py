"""Verify the examples for the prescribed primitive factor theorem using python-flint."""

import json
from math import gcd, lcm, prod
from pathlib import Path

from flint import fmpz, nmod_poly


# Low coefficients come first. Each polynomial is tested for irreducibility
# and the residue of X is tested against every prime divisor of 2^degree-1.
FIELD_MASKS = {6: 0x43, 7: 0x83, 8: 0x11d, 9: 0x211, 15: 0x8003}
X = nmod_poly([0, 1], 2)


def polynomial(mask):
    return nmod_poly([(mask >> i) & 1 for i in range(mask.bit_length())], 2)


def is_primitive(modulus):
    size = 2**modulus.degree()
    group_order = size - 1
    if modulus.factor()[1] != [(modulus, 1)] or X.pow_mod(group_order, modulus) != 1:
        return False
    return all(X.pow_mod(group_order // int(p), modulus) != 1
               for p, _ in fmpz(group_order).factor())


def powers(mask, step, limit):
    degree = mask.bit_length()-1
    value = 1
    table = []
    for _ in range(limit+1):
        table.append(value)
        for _ in range(step):
            value <<= 1
            if value >> degree:
                value ^= mask
    return table


def supports(n, table):
    # With odd n the three odd taps give f + Xf' = 1. With even n
    # exactly one odd tap gives monomial derivative.
    taps = [i for i in range(1, n) if n % 2 == 0 or i % 2]
    logs = {table[i]: i for i in taps}
    target = table[n] ^ 1
    for i, a in enumerate(taps):
        for b in taps[i+1:]:
            c = logs.get(target ^ table[a] ^ table[b])
            if c is not None and c > b and (n % 2 or (a % 2 + b % 2 + c % 2 == 1)):
                if gcd(n, gcd(a, gcd(b, c))) == 1:
                    yield a, b, c


def main():
    for degree, mask in FIELD_MASKS.items():
        if not is_primitive(polynomial(mask)):
            raise ArithmeticError(f"invalid primitive field polynomial in degree {degree}")
    cases = [(31, 6), (32, 6), (61, 7), (62, 7), (127, 8), (128, 8), (251, 9), (252, 9)]
    for n, d in cases:
        mask = FIELD_MASKS[d]
        group_order = 2**d-1
        if not n < group_order:
            raise ArithmeticError("field order outside the prescribed range")
        counts = [sum(1 for _ in supports(n, powers(mask, k, n)))
                  for k in range(1, group_order) if gcd(k, group_order) == 1]
        if not min(counts):
            raise ArithmeticError(f"primitive generator with no normalized support in degree {n}")
        print(f"degree {n}, field 2^{d}, all {len(counts)} generators: {min(counts)}..{max(counts)} supports")
    for n in (61, 62):
        counts = [sum(1 for _ in supports(n, powers(FIELD_MASKS[8], 3*k, n)))
                  for k in range(1, 85) if gcd(k, 85) == 1]
        if not min(counts):
            raise ArithmeticError("order-85 generator with no normalized support")
        print(f"degree {n}, all {len(counts)} elements of order 85: {min(counts)}..{max(counts)} supports")
    n, mask = 1229, FIELD_MASKS[15]
    rows = list(supports(n, powers(mask, 1, n)))
    if len(rows) != 887:
        raise ArithmeticError("incorrect degree-1229 support count")
    field = polynomial(mask)
    for a, b, c in rows:
        if (X**n + X**a + X**b + X**c + 1) % field:
            raise ArithmeticError(f"incorrect prescribed factor at taps {(a, b, c)}")
    example = X**1229 + X**205 + X**107 + X + 1
    factors = example.factor()[1]
    small = [poly for poly, _ in factors if poly.degree() <= 18]
    if ([poly.degree() for poly in small] != [15, 15, 18] or
            not all(is_primitive(poly) for poly in small) or
            example.gcd(example.derivative()) != 1):
        raise ArithmeticError("the three prescribed-degree primitive factors failed")
    print("Degree 1229: 887 supports; taps (1,107,205) have primitive factor degrees 15, 15, 18.")
    p = 1229
    seed_degree = 18
    seed_order = 2**seed_degree - 1
    if (not fmpz(p).is_prime() or gcd(p, seed_order) != 1 or pow(2, p-1, p) != 1
            or any(pow(2, (p-1)//int(q), p) == 1 for q, _ in fmpz(p-1).factor())):
        raise ArithmeticError("binary order at the lifting prime failed")
    lifted_degree = lcm(p-1, seed_degree)
    factor_count, remainder = divmod(seed_degree*(p-1), lifted_degree)
    if (p*seed_order, lifted_degree, factor_count, remainder) != (322173747, 11052, 2, 0):
        raise ArithmeticError("degree or order of a lifted factor failed")
    print("Degree 1510441: two factors of degree 11052 have root order 322173747.")

    # A single large orbit above each primitive factor when gcd(e,p-1)=1.
    mask = (1 << 23) + (1 << 5) + 1
    if not is_primitive(polynomial(mask)):
        raise ArithmeticError("degree-23 seed factor is not primitive")
    rows = list(supports(p, powers(mask, 1, p)))
    if rows != [(351, 1053, 1163), (643, 765, 1077), (693, 735, 789)]:
        raise ArithmeticError("degree-23 support census failed")
    for a, b, c in rows:
        f = X**p + X**a + X**b + X**c + 1
        if f % polynomial(mask) or f.gcd(f.derivative()) != 1:
            raise ArithmeticError("squarefree degree-23 multiple failed")
    field = X**1227 + X**53 + X**38 + X**15 + 1
    path = Path(__file__).resolve().parents[1]/"data"/"mersenne-1207-1228-factors.json"
    divisors = json.loads(path.read_text())["1227"]
    order = 2**1227 - 1
    if prod(divisors) != order or not all(fmpz(r).is_prime() for r in divisors):
        raise ArithmeticError("degree-1227 factorization failed")
    if X.pow_mod(order, field) != 1 or any(X.pow_mod(order//r, field) == 1 for r in divisors):
        raise ArithmeticError("degree-1227 generator failed")
    for e, large in ((23, 28244), (1227, 1506756)):
        R = 2**e - 1
        if gcd(p, R) != 1 or lcm(e, p-1) != large or e*p != e+large:
            raise ArithmeticError("the lift does not have exactly two orbits")
        if e == 23 and (p*R != 10309598003 or (p*R)**2 <= (p*p)**3):
            raise ArithmeticError("degree-23 lift order mismatch")
        print(f"Degree-{e} primitive seed factor lifts to degrees {e} and {large}.")


if __name__ == "__main__":
    main()
