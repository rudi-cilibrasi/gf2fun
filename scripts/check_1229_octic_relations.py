"""Verify a primitive product involving the octic in the elliptic pentanomial descent.

The generator x is the certified binary q=1024 coordinate. If y=x^1024,
then x=H0(y)/H1(y). The curves below use the coefficients of F16 and
M(T)=(T+a)/(T+b). Clearing denominators in M(x)^(7*1024+48)+w gives
G(y)=H1(y)^48*S(x)^16. Taking four coefficient conjugates brings the
identity back to binary polynomials. The factorization of N(G) then gives
the projected logarithm of P(x)D(x) with P=0x15f and D irreducible.

The perturbation constructed in the paper's section on the free octic branches
changes L(P) and fixes L(D): degree 976 is absent from the paths and is not
divisible by their terminal degree 200. Thus this one equation cuts that
specific freedom. Its unresolved input D has relative degree 244 over F_(2^20).
"""

from math import gcd

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_factor_base_orders import read_table
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import polynomial
from period_coordinate import mask_of


def coefficient_norm(poly):
    ring = poly.context()
    result = ring.one()
    conjugate = poly
    for _ in range(4):
        result *= conjugate
        conjugate = ring([c**2 for c in conjugate.coeffs()])
    if conjugate != poly or any(c != 0 and c != 1 for c in result.coeffs()):
        raise ArithmeticError("incorrect coefficient norm from F16")
    return polynomial(sum(1 << i for i, c in enumerate(result.coeffs()) if c == 1))


def factors(poly):
    return {mask_of(f): int(e) for f, e in poly.factor()[1]}


def verify_product():
    constants = fq_default_ctx(modulus=fmpz_mod_poly_ctx(2)([1, 1, 0, 0, 1]), var="v")
    ring = fq_default_poly_ctx(constants)
    t, v = ring.gen(), constants.gen()
    a, b, w = v**3 + v**2 + 1, v**2, v**2 + 1
    q = 1024
    h0, h1 = t**5 + t**2 + 1, t**3 + t
    source = (t+a)**451 + w*(t+b)**451
    numerator = (t+a**q)**7 * (h0+a*h1)**48 + w*(t+b**q)**7 * (h0+b*h1)**48
    source_norm, numerator_norm = coefficient_norm(source), coefficient_norm(numerator)
    modulus, table = read_table()
    field, denominator = polynomial(modulus), polynomial(10)

    if numerator_norm.pow_mod(q, field) != (
        source_norm.pow_mod(16, field) * denominator.pow_mod(192*q, field)
    ) % field:
        raise ArithmeticError("the unprojected norm identity failed")
    inputs = factors(source_norm)
    if len(inputs) != 91 or any(p not in table for p in inputs):
        raise ArithmeticError("the norm source differs from the linear factor base")
    output = factors(numerator_norm)
    octic = 0x15f
    large = max(output)
    if output != {2: 4, octic: 1, large: 1} or large.bit_length()-1 != 976:
        raise ArithmeticError("the numerator has unexpected irreducible factors")

    # N(G)=T^4*P*D and H1=T*(T+1)^2.
    offset = (16*pow(q, -1, COFACTOR)*sum(table[p]*e for p, e in inputs.items())
              + 192*(table[2] + 2*table[3]) - 4*table[2]) % COFACTOR
    value = polynomial(octic) * polynomial(large)
    x = polynomial(2)
    if (value.pow_mod(KNOWN, field) != x.pow_mod(KNOWN*offset, field)
            or gcd(offset, COFACTOR) != 1
            or value.pow_mod(GROUP, field) != 1
            or any(value.pow_mod(GROUP//p, field) == 1 for p in PRIMES)):
        raise ArithmeticError("the primitive-product certificate failed")
    for mask in (octic, large):
        if any(polynomial(mask).pow_mod(GROUP//p, field) == 1 for p in PRIMES):
            raise ArithmeticError("an individual factor failed a known prime-index test")
    print(f"P=0x{octic:x}, D={large:#x}\nProjected logarithm of P(x)D(x) = {offset}")
    print("P(x)D(x) is primitive. The two individual logarithms sum to the printed residue.")
    print("The individual group indices are coprime divisors of C.")
    return large, offset


if __name__ == "__main__":
    verify_product()
