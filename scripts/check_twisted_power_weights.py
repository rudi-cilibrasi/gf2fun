"""Verify primitive twisted cyclotomic power families with python-flint."""

import json
from math import gcd, isqrt, prod
from pathlib import Path

from flint import fmpz

from check_product_range import verify_primitive_modulus
from check_translation_lift_orders import cyclotomic_form


def power_polynomial(modulus, n, a):
    """First linear dependence of 1, X^a, ..., X^(na) in a packed binary field."""
    basis = {}
    value = 1
    for i in range(n+1):
        row, relation = value, 1 << i
        while row:
            top = row.bit_length()-1
            if top not in basis:
                basis[top] = row, relation
                break
            vector, mask = basis[top]
            row ^= vector
            relation ^= mask
        if not row:
            assert i == n
            return relation
        for _ in range(a):
            value <<= 1
            if value >> n:
                value ^= modulus
    raise ArithmeticError("no dependence")


def verify(n, factors):
    p, group = n+1, 2**n-1
    assert fmpz(p).is_prime() and gcd(n, group) == 1
    for base in (2, -2):
        assert all(pow(base, n//int(r), p) != 1 for r, _ in fmpz(n).factor())
    assert prod(factors) == group and all(fmpz(r).is_prime() for r in factors)
    f = cyclotomic_form(p)
    verify_primitive_modulus(f, factors)
    mask = sum(int(c) << i for i, c in enumerate(f.coeffs()))
    polynomials = set()
    weights = {}
    for a in range(1, isqrt((n-1)//2)+1, 2):
        if gcd(a, group) != 1:
            continue
        g = power_polynomial(mask, n, a)
        reverse = int(f"{g:b}"[::-1], 2)
        polynomials.update((g, reverse))
        weights[a] = g.bit_count()
        # The a-fold sumset of submasks bounds the support of g(X^a).
        submasks = [j for j in range(p+1) if j & p == j]
        sums = 1
        for _ in range(a):
            old, sums = sums, 0
            for j in submasks:
                sums |= old << j
        assert all(sums >> (a*i) & 1 for i in range(n+1) if g >> i & 1)
    assert len(polynomials) == 2*len(weights)
    print(n, weights)
    return weights


if __name__ == "__main__":
    path = Path(__file__).resolve().parents[1]/"data"/"mersenne-2293-2416.json"
    table = json.loads(path.read_text())
    assert verify(2308, table["2308"]) == {
        1: 11, 7: 155, 11: 239, 13: 289, 17: 393, 19: 405, 23: 547, 29: 619, 31: 679,
    }
