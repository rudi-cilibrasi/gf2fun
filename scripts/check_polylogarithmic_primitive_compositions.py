"""Check the finite parts of the sparse projective composition classification."""

import json
from itertools import product
from math import prod
from pathlib import Path

from flint import fmpz, nmod_poly

from check_cubic_components import conic_supports
from check_product_range import prime_index_powers, verify_primitive_modulus


def verify_exceptional_cycles():
    # Projective points 0,...,7 represent F_2[t]/(t^3+t+1); 8 is infinity.
    def multiply(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            a <<= 1
            if a & 8:
                a ^= 11
            b >>= 1
        return result

    inverse = {a: next(b for b in range(1, 8) if multiply(a, b) == 1) for a in range(1, 8)}

    def quotient(a, b):
        return multiply(a, inverse[b]) if b else 8

    group = set()
    for entries in product(range(8), repeat=4):
        a, b, c, d = entries
        if (multiply(a, d) == multiply(b, c)
                or next(v for v in entries if v) != 1):
            continue
        permutation = [quotient(multiply(a, t) ^ b, multiply(c, t) ^ d) for t in range(8)]
        group.add(tuple([*permutation, quotient(a, c)]))
    if len(group) != 504:
        raise ArithmeticError("incorrect projective group")

    def compose(g, h):
        return tuple(g[x] for x in h)

    def is_nine_cycle(g):
        x, length = g[0], 1
        while x:
            x = g[x]
            length += 1
        return length == 9

    sigma = tuple([*(multiply(t, t) for t in range(8)), 8])
    for frobenius in (sigma, compose(sigma, sigma)):
        coset = {compose(g, frobenius) for g in group}
        cycles = {g for g in coset if is_nine_cycle(g)}
        representative = min(cycles)
        conjugates = {compose(compose(g, representative), tuple(g.index(i) for i in range(9)))
                      for g in group}
        if cycles != conjugates or len(cycles) != 168:
            raise ArithmeticError("incorrect semilinear conjugacy class")
    print("Both exceptional Frobenius cosets have a single class of 168 nine-cycles.")


def check_five_term_classification(x):
    # This existing Cartier graph checks the unrestricted cubic case.
    cubic_supports = conic_supports(1, 2) | conic_supports(1, 4)
    if cubic_supports != {(1, 3), (1, 5, 7, 9), (1, 9, 13, 15)}:
        raise ArithmeticError("incorrect cubic support classes")
    h = x**3 + x
    extra = h**5 + h**3 + h + 1
    if extra != x**15 + x**13 + x**9 + x + 1 or extra % (h+1) != 0:
        raise ArithmeticError("incorrect cubic exclusion")

    surviving = (
        (1, (0, 1), (0, 1, 3), 7),
        (1, (0, 1, 3), (0, 1, 5, 7, 9), 511),
        (2, (0, 1, 2), (0, 1, 2, 5, 10), 1023),
        (3, (0, 1), (0, 1, 9), 73),
    )
    for u, outer, support, order in surviving:
        h = x**((1 << u) + 1) + x
        f = sum((h**j for j in outer), nmod_poly([], 2))
        if tuple(i for i, c in enumerate(f.coeffs()) if c) != support or f.factor()[1] != [(f, 1)]:
            raise ArithmeticError("incorrect surviving composition")
        primes = [int(p) for p, _ in fmpz(order).factor()]
        for root in (x, x+1):
            if root.pow_mod(order, f) != 1 or any(
                    root.pow_mod(order//p, f) == 1 for p in primes):
                raise ArithmeticError("incorrect root or translate order")
        k = max(outer)
        if order == (1 << f.degree())-1 and (k//u) % 2 == 1 and k % u == 0:
            ratio = x*((f+1)//(x+1)) % f
            norm_one_order = order//((1 << k)-1)
            if ratio.pow_mod(norm_one_order, f) != 1 or any(
                    ratio.pow_mod(norm_one_order//p, f) == 1
                    for p in primes if norm_one_order % p == 0):
                raise ArithmeticError("incorrect order for an odd-m norm-one generator")
    excluded = (
        (1, 2, x**2+x+1), (1, 4, x**4+x**3+x**2+x+1),
        (2, 4, x**4+x+1), (4, 4, x**4+x**3+1),
        (3, 2, x**2+x+1), (3, 4, x**4+x**3+1),
        (3, 9, x**9+x**8+x**5+x+1),
    )
    for u, k, divisor in excluded:
        h = x**((1 << u) + 1) + x
        f = h**k+h+1
        if not 0 < divisor.degree() < f.degree() or f % divisor != 0:
            raise ArithmeticError(f"incorrect proper factor for u={u}, k={k}")
    print("Verified four irreducible compositions of weight at most five, with orders 7, 511, 1023, 73.")


def main():
    verify_exceptional_cycles()
    x = nmod_poly([0, 1], 2)
    check_five_term_classification(x)
    u, k = 6, 60
    s = 1 << u
    n = (s + 1) * k
    data = Path(__file__).resolve().parents[1] / "data"
    factors = json.loads((data / "mersenne-3457-4096.json").read_text())[str(n)]
    if prod(factors) != (1 << n) - 1 or not all(fmpz(p).is_prime() for p in set(factors)):
        raise ArithmeticError("invalid group-order factorization")
    h = x ** (s + 1) + x
    exponents = (0, 1, 16, 36, 60)
    f = sum((h**j for j in exponents), nmod_poly([], 2))
    expected = {j + s * a for j in exponents for a in range(j + 1) if a & j == a}
    coefficients = {i for i, c in enumerate(f.coeffs()) if c}
    if f.degree() != n or coefficients != expected or len(expected) != 25:
        raise ArithmeticError("incorrect binary expansion")
    verify_primitive_modulus(f, factors)
    print(f"The degree-{n} composition has {len(coefficients)} terms and passes all "
          f"{len(set(factors))} prime-index tests.")

    translated = f(x+1)
    translated_inner = x**(s+1) + x**s
    if translated != sum((translated_inner**j for j in exponents), nmod_poly([], 2)):
        raise ArithmeticError("incorrect translated composition")
    verify_primitive_modulus(translated, factors)
    relative_norm_exponent = ((1 << n)-1) // ((1 << k)-1)
    ratio_order = relative_norm_exponent // (s+1)
    if x.pow_mod(relative_norm_exponent, f) != h or (x+1).pow_mod(s, f)*x % f != h:
        raise ArithmeticError("incorrect relative norm identity")
    # Since f(1)=1, (f+1)/(x+1) represents the inverse of x+1.
    ratio = x*((f+1)//(x+1)) % f
    if ratio.pow_mod(ratio_order, f) != 1 or any(
        power == 1 for _, power in prime_index_powers(
            ratio, ratio_order, sorted({p for p in factors if ratio_order % p == 0}), f)
    ):
        raise ArithmeticError("incorrect order of the norm-one ratio")
    ratio_polynomial = sum((x**j*(x+1)**((s+1)*(k-j)) for j in exponents),
                           nmod_poly([], 2))
    if ratio_polynomial.degree() != n or ratio_polynomial.compose_mod(ratio, f) != 0:
        raise ArithmeticError("incorrect polynomial for the norm-one ratio")
    supports = [frozenset(i for i, a in enumerate(poly.coeffs()) if a)
                for poly in (f, translated, ratio_polynomial)]
    all_supports = {*supports, *(frozenset(n-i for i in support) for support in supports)}
    if (len(all_supports) != 6 or [len(s) for s in supports] != [25, 25, 1129]
            or ratio_order <= 1+(1 << (n//2))):
        raise ArithmeticError("unexpected coincidence, degree, or weight in the projective orbit")
    print(f"Four primitive images have weight 25. The two norm-one ratios have "
          f"weight {len(supports[2])} and exact order ((2^{n}-1)/(2^{k}-1))/{s+1}.")


if __name__ == "__main__":
    main()
