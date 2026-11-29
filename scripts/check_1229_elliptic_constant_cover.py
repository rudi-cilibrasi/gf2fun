"""Verify the split elliptic correspondence and a degree-48 reduction in the q=256 model."""

import json
from collections import Counter
from math import gcd

from check_1229_cubic_constant_descent import (
    coefficient_norm, field_context, map_polynomials, terminal,
)
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def elliptic_form(u, v, U, V, omega):
    """Bihomogeneous equation at (u:U),(v:V), with omega^2+omega+1=0."""
    first = v**3 + omega**2*v**2*V + omega*v*V**2 + V**3
    second = v**3 + v*V**2 + V**3
    third = v**3 + v**2*V + V**3
    return (u**3 + U**3)*first + omega*u**2*U*second + omega**2*u*U**2*third


def check():
    field, ring = field_context(8, 0x11B)
    def element(mask):
        return field([(mask >> j) & 1 for j in range(8)])
    t, one = ring.gen(), ring.one()
    omega = ring([element(0xBC)])
    if omega**2 + omega + one:
        raise ArithmeticError("incorrect cube root in the archived basis")
    # Kronecker substitution u=t^4,v=t is injective on bidegrees at most (3,3).
    u, v = t**4, t
    cleared = (((u + omega)**3 + (u + omega**2)**3)*(v + omega)**3
               + (u + omega**2)**3*(v + omega**2)**3)
    if cleared != elliptic_form(u, v, one, one, omega):
        raise ArithmeticError("Fermat form and elliptic correspondence disagree")
    model = next(row for row in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
                 if row["q"] == 256)
    modulus = polynomial(int(model["modulus_hex"], 16))
    h0, h1 = map_polynomials(t)
    x = polynomial(2)
    binary_h0, binary_h1 = map_polynomials(x)
    if binary_h0.pow_mod(256, modulus) != x*binary_h1.pow_mod(256, modulus) % modulus:
        raise ArithmeticError("the binary coordinate fails the Frobenius equation")

    a, b = element(7), element(88)
    source = elliptic_form(a*t**256 + b, a*t + b, one, one, omega)
    cubic = source.gcd(t.pow_mod(1 << 24, source) + t)
    if cubic.degree() != 771 or source.degree() != 771 or source.gcd(t.pow_mod(256, source) + t).degree():
        raise ArithmeticError("source does not have 257 distinct irreducible cubic factors")
    compact = elliptic_form(a*t + b, a*h0 + b*h1, one, h1, omega)
    factors = compact.factor()[1]
    degrees = sorted(factor.degree() for factor, e in factors for _ in range(e))
    if degrees != [1, 1, 2, 2, 3, 3, 3, 6]:
        raise ArithmeticError("unexpected elliptic compact factorization")
    target = 0x130D2024FD63D
    powers = Counter()
    for factor, multiplicity in factors:
        for binary, weight in coefficient_norm(factor, 8).factor()[1]:
            powers[mask_of(binary)] += weight*multiplicity
    if {p for p in powers if 16 % (p.bit_length()-1) and 24 % (p.bit_length()-1)} != {target}:
        raise ArithmeticError("compact norm contains another unsupported factor")
    if powers[target] != 1 or gcd(256*powers[target], (1 << 1229)-1) != 1:
        raise ArithmeticError("the target exponent is not a unit")
    lhs = coefficient_norm(compact, 8).pow_mod(256, modulus)
    rhs = (binary_h1.pow_mod(256*3*8, modulus)*coefficient_norm(source, 8)) % modulus
    if lhs != rhs:
        raise ArithmeticError("unprojected elliptic norm identity failed")
    field48, ring48 = field_context(48)
    admissible, hits = terminal(target, field48, ring48, modulus)
    if admissible or hits:
        raise ArithmeticError("the ordinary projective pencil unexpectedly has an admissible member")
    print(f"Verified 771 distinct cubic-field points, compact degrees {degrees}, "
          f"and the full reduction of {target:#x}, with zero admissible ordinary projectivities.")


if __name__ == "__main__":
    check()
