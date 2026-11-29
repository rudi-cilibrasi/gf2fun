"""Certify the optimal primitive proper factor in degree-1229 trinomials and pentanomials.

Run with uv run --no-project --with python-flint==0.9.0 --with sympy python scripts/check_1229_near_primitive.py.
"""

import json
from itertools import combinations
from math import prod
from pathlib import Path

from flint import fmpz, fmpz_mod_poly_ctx

from check_degree_1229 import check_trinomials
from check_product_range import prime_index_powers


def check_family(supports, primes, expected_divisible, expected_orders):
    x = fmpz_mod_poly_ctx(2).gen()
    quadratic = x*x+x+1
    outer = x**1229+1
    order = 2**1227-1
    divisible = 0
    orders = {}
    for taps in supports:
        f = outer + sum(x**i for i in taps)
        g, remainder = divmod(f, quadratic)
        if remainder:
            continue
        divisible += 1
        if not g.is_irreducible():
            continue
        if g.degree() != 1227 or quadratic*g != f or x.pow_mod(order, g) != 1:
            raise ArithmeticError(f"invalid quotient or field order at {taps}")
        # The certified group order is squarefree, so the failed indices
        # remove exactly the corresponding primes from the element order.
        missing = [p for p, power in prime_index_powers(x, order, primes, g) if power == 1]
        orders[taps] = order//prod(missing)
    if divisible != expected_divisible or orders != expected_orders:
        raise ArithmeticError("quadratic divisibility or quotient order census disagrees")
    return divisible, len(orders)


def main():
    check_trinomials()  # Proper factors of all degree-1229 trinomials in both orientations.
    path = Path(__file__).resolve().parents[1] / "data" / "mersenne-1207-1228-factors.json"
    primes = json.loads(path.read_text())["1227"]
    order = 2**1227-1
    if (len(set(primes)) != len(primes) or prod(primes) != order
            or not all(fmpz(p).is_prime() for p in primes)):
        raise ArithmeticError("invalid factorization of the degree-1227 multiplicative order")
    tri = check_family(((i,) for i in range(1, 615)), primes, 205, {(133,): order})
    penta = check_family(combinations(range(1, 28), 3), primes, 732,
                         {(1, 9, 27): order, (3, 15, 16): order//7})
    print(f"Trinomials: {tri[0]} quadratic multiples, {tri[1]} irreducible quotient, primitive at 133.")
    print(f"Pentanomials through tap 27: {penta[0]} quadratic multiples, {penta[1]} irreducible "
          "quotients, primitive at (1, 9, 27) and index seven at (3, 15, 16).")


if __name__ == "__main__":
    main()
