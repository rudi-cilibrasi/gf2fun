"""Classify large prime-power-map degree drops for binary trinomials and pentanomials.

Requires python-flint. Here p is a prime and the map is z -> z**p.
"""

from collections import Counter
from functools import cache
from math import gcd

from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly, fq_default_ctx

from check_linear_order_classes import covers_unit_cosets


BINARY = fmpz_mod_poly_ctx(2)
X = BINARY.gen()
EXPECTED = {
    (11, 5, 33, (0, 1, 5, 9, 10)),
    (11, 5, 33, (0, 3, 5, 7, 10)),
    (17, 8, 17, (0, 3, 4, 5, 8)),
}


@cache
def prime_divisors(value):
    return tuple(int(p) for p, _ in fmpz(value).factor())


@cache
def binary_degree(order):
    if order == 1:
        return 1
    degree = int(fmpz(order).euler_phi())
    for p in prime_divisors(degree):
        while degree % p == 0 and pow(2, degree // p, order) == 1:
            degree //= p
    return degree


def longest_run(p, relative_degree):
    """Longest nonwrapping run within one multiplicative coset, up to length five."""
    previous = size = best = 0
    for i in range(1, p):
        label = pow(i, relative_degree, p)
        size = size + 1 if label == previous else 1
        best = max(size, best)
        if best == 5:
            break
        previous = label
    return best


def four_independent(p, base_degree, degree):
    cyclotomic = (X**p + 1) // (X + 1)
    modulus = cyclotomic.factor()[1][0][0]
    field = fq_default_ctx(modulus=modulus)
    alpha = field.gen()
    if modulus.degree() != degree or not modulus.is_irreducible() or alpha == 1 or alpha**p != 1:
        raise ArithmeticError(f"invalid prime-root model for {p}")
    h = 2**base_degree - 1
    scalars = [field.one()]
    if h > 1:
        for mask in range(2, 1 << degree):
            value = field([(mask >> i) & 1 for i in range(mask.bit_length())])
            u = value**(((1 << degree) - 1) // h)
            if u**h == 1 and all(u**(h // q) != 1 for q in prime_divisors(h)):
                scalars = [u**j for j in range(h)]
                break
        else:
            raise ArithmeticError(f"no scalar generator at {p}")
    seen = set()
    power = field.one()
    for _ in range(1, (p + 1) // 2):
        power *= alpha
        for c in scalars:
            signature = (1 + c * power)**(p * h)
            if signature.is_zero() or signature == 1 or signature in seen:
                return False
            seen.add(signature)
    return True


def sparse_bases(p, d, b, t, counts):
    h = (1 << b) - 1
    found = set()
    for o in range(1, h + 1, 2):
        if h % o or binary_degree(o) != b:
            continue
        order = p * o
        if gcd(o, p) != 1 or binary_degree(order) != t:
            raise ArithmeticError(f"incorrect candidate order {order}")
        orbit_count = int(fmpz(order).euler_phi()) // t
        if orbit_count > 1 and covers_unit_cosets(t, order, orbit_count):
            counts["unit-trace exclusions"] += 1
            continue
        counts["cyclotomic factorizations"] += 1
        phi = BINARY([int(c) % 2 for c in fmpz_poly.cyclotomic(order)])
        unit, factors = phi.factor()
        product = BINARY([int(unit)])
        for f, multiplicity in factors:
            if multiplicity != 1 or f.degree() != t:
                raise ArithmeticError(f"incorrect cyclotomic factor at {order}")
            product *= f
            support = tuple(i for i, c in enumerate(f) if c)
            if len(support) > 5 or gcd(*support) != 1:
                continue
            if (not f.is_irreducible() or X.pow_mod(order, f) != 1 or
                    any(X.pow_mod(order // q, f) == 1 for q in prime_divisors(order))):
                raise ArithmeticError(f"incorrect positive at {order}, {support}")
            found.add((p, d, order, support))
        if product != phi or len(factors) != orbit_count:
            raise ArithmeticError(f"incomplete factorization at {order}")
    return found


def main():
    counts = Counter()
    found = set()
    for index in range(1, 6):
        for p in range(3, 5**index + 1, 2):
            if (p - 1) % index or not fmpz(p).is_prime():
                continue
            d = (p - 1) // index
            t = binary_degree(p)
            b, remainder = divmod(t, d)
            if remainder or d < 5:
                continue
            counts["arithmetic pairs"] += 1
            run = longest_run(p, d)
            if run == 5:
                counts["five-term progressions"] += 1
                continue
            if run == 4:
                counts["four-term progressions"] += 1
            else:
                if not four_independent(p, b, t):
                    raise ArithmeticError(f"dependent four columns at p={p}, d={d}")
                counts["secant tests"] += 1
            found |= sparse_bases(p, d, b, t, counts)
    if found != EXPECTED or tuple(counts[k] for k in (
        "arithmetic pairs", "five-term progressions", "four-term progressions", "secant tests"
    )) != (93, 30, 42, 21):
        raise ArithmeticError(f"unexpected census {sorted(found)}, {counts}")
    for row in sorted(found):
        print(*row)
    print(dict(counts))


if __name__ == "__main__":
    main()
