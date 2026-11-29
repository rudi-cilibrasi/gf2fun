"""Verify the circle orders of quadratic norm lifts of the actual Seroussi root."""

import json
from math import gcd, prod

from flint import fmpz

from check_1229_cubic_constant_descent import field_context
from check_factor_base import DATA, irreducible, polynomial


def circle_order_index(value, relative_order, primes):
    if value.is_zero() or not (1/value).trace():
        raise ArithmeticError("the quadratic circle equation fails its trace test")

    def dickson(exponent):
        current, following = value*0, value
        for digit in bin(exponent)[2:]:
            odd = current*following + value
            if digit == '1':
                current, following = odd, following*following
            else:
                current, following = current*current, odd
        return current

    if not dickson(relative_order).is_zero():
        raise ArithmeticError("the norm-one circle test failed")
    return prod(p for p in primes if dickson(relative_order//p).is_zero())


def check():
    n = 1229
    mask = (1 << n) + 0x8045
    if not irreducible(polynomial(mask)):
        raise ArithmeticError("reducible Seroussi polynomial")
    field, _ = field_context(n, mask)
    r = field.gen()
    order = (1 << n) - 1
    circle = order + 2
    primes = json.loads((DATA / "degree-2458-projective-orders.json").read_text())["relative_primes"]
    if len(set(primes)) != 4 or prod(primes) != circle or not all(fmpz(p).is_prime() for p in primes):
        raise ArithmeticError("incomplete circle factorization")
    one = field.one()
    for exponent, expected in ((2, (1, 3, 1)), (6, (1, 1, 1)), (8, (1, 1, 1))):
        other = r**exponent
        trace = one + r + other
        if gcd(exponent*(exponent-1), order) != 1 or trace.is_zero() or not (r/trace**2).trace():
            raise ArithmeticError("the norm exponents or quadratic trace are invalid")
        orbit = (trace**2/r, trace**2/other, trace**2/(r*other))
        indices = tuple(circle_order_index(v, circle, primes) for v in orbit)
        if indices != expected:
            raise ArithmeticError(f"unexpected circle indices for exponent {exponent}")
        print(f"m={exponent} has circle indices {indices} for z, z+1, z/(z+1).")
    for exponent in (15, 31, 63):
        if gcd(exponent, order) != 1 or circle_order_index(r**exponent, circle, primes) != 1:
            raise ArithmeticError("the monomial trace does not give a circle generator")
    # In H(omega), omega^2+omega=1. The half-trace chooses a specific y.
    target = r**-15
    power = target + one
    half = field.zero()
    for _ in range((n+1)//2):
        half += power
        power = power**4
    y = (half, one)

    def multiply(a, b):
        constant = a[0]*b[0] + a[1]*b[1]
        linear = a[0]*b[1] + a[1]*b[0] + a[1]*b[1]
        return constant, linear

    def field_power(a, exponent):
        out = (one, field.zero())
        for digit in bin(exponent)[2:]:
            out = multiply(out, out)
            if digit == '1':
                out = multiply(out, a)
        return out

    if field_power(y, 1 << n) != (half + one, one) or field_power(y, circle) != (target, field.zero()):
        raise ArithmeticError("translation or relative norm failed in the quadratic extension")
    root_exponent = circle * (-pow(15, -1, order) % order)
    if field_power(y, root_exponent) != (r, field.zero()):
        raise ArithmeticError("the explicit power of the translation coordinate does not equal r")
    print("Verified primitive circle traces r^15, r^31 and r^63, the quadratic translation, "
          "and the full numerical power giving r.")


if __name__ == "__main__":
    check()
