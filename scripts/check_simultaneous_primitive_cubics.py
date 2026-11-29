"""Verify simultaneous primitive cubic counts and compare the cover to small fields.

Run with uv run --no-project --with python-flint==0.9.0 python <this script>.
"""
from collections import Counter
from fractions import Fraction
import json
from math import comb, gcd, isqrt, prod

from flint import fmpz, fq_default_ctx

from check_degree_1229 import PRIMES
from check_factor_base import DATA
from check_primitive_cubic_lines import exact_densities, require


def finite_bound(s, relaxed, degree, omitted, count_bits, prefix=0):
    q = 1 << 1229
    a = Fraction(6, 7)
    rel = json.loads((DATA/"degree-1229-weighted-cubic-fibres.json").read_text())["relative_primes"]
    require(7 in rel and 7 not in PRIMES and len(rel) + len(PRIMES) + 13 + 43 == 67,
            "incorrect prime-seven sieve")
    delta = 1 - exact_densities() - Fraction(1, 7)
    require(0 < delta < Fraction(5, 100000), "incorrect secondary prime bound")
    require(degree == relaxed == 0 or degree % 2 == 1 and degree <= relaxed,
            "invalid Bonferroni minorant")
    coefficients = [
        sum(Fraction((-1)**t * comb(relaxed-j, t-j), 7**t)
            for t in range(j, degree+1))
        for j in range(degree+1)
    ]
    mass = sum(comb(relaxed, j)*6**j*abs(c) for j, c in enumerate(coefficients))
    conductor = (prefix + Fraction(5*s+4, 2))*6**s*2**prefix
    error = conductor*2**s/isqrt(q) * (mass/(2*a)**relaxed + 66*s/(2*a)**omitted)
    fraction = coefficients[0]/a**relaxed - s*delta/a**omitted - error
    lower = q*(a/3)**s*fraction / 2**prefix
    if prefix:
        lower /= 1229
    objects = f"polynomials with prescribed {prefix}-bit prefix" if prefix else "translations"
    require(lower > 2**count_bits, "insufficient simultaneous count")
    print(f"{s} arbitrary offsets: normalized lower bound {float(fraction):.9f}, "
          f"more than 2^{count_bits} {objects}")


def small_field(n):
    q = 2**n
    field = fq_default_ctx(2, 3*n, "x")
    group = q**3-1
    primes = [int(p) for p, _ in fmpz(group).factor()]
    for mask in range(2, group+1):
        gen = field([(mask >> i) & 1 for i in range(mask.bit_length())])
        if all(gen**(group//p) != 1 for p in primes):
            break
    else:
        raise ArithmeticError("no primitive element")
    base = gen**(q*q+q+1)
    elements = [field(0)] + [base**j for j in range(q-1)]
    base_logs = {v: i for i, v in enumerate(elements[1:])}
    e = gen + gen**q
    f = e**q
    fibres = Counter()
    primitive_fibres = Counter()
    for y in [e, *(u*e+f for u in elements)]:
        t, t2 = y**q, y**(q*q)
        h = y*t + y*t2 + t*t2
        z = y*y/h
        w = (z**3+z)**pow(3, -1, q-1)
        require(w in base_logs, "unexpected coefficient outside the base")
        fibres[w] += 1
        relative = all(z**(group//p) != 1 for p in primes if (q*q+q+1) % p == 0)
        if relative and gcd(base_logs[w], q-1) == 1:
            primitive_fibres[w] += 1
    split = {x**3+x for x in elements}
    primitive_coefficients = set()
    for i in range(1, group):
        if gcd(i, group) != 1:
            continue
        z = gen**i
        c = z**3+z
        if c in base_logs:
            primitive_coefficients.add(c**pow(3, -1, q-1))
    require(all(fibres[w] == 3*int(w**3 not in split) for w in elements),
            "cover fibre disagrees with splitting in the base field")
    require(all(primitive_fibres[w] == 3*int(w in primitive_coefficients) for w in elements),
            "incorrect three-to-one primitive fibres")
    chosen = [w for w in elements if w in primitive_coefficients][:3]
    require(len(chosen) >= 2, "too few primitives for a positive control")
    planted = [w+chosen[0] for w in chosen]
    for offsets in ([field(0), field(1)], [field(0), field(1), base], planted):
        successes = sum(all(w+c in primitive_coefficients for c in offsets) for w in elements)
        if offsets == planted:
            require(successes > 0, "missing planted translations")
        product_points = sum(
            prod(primitive_fibres[w+c] for c in offsets) for w in elements)
        require(product_points == 3**len(offsets)*successes, "incorrect product cover")
        print(f"Degree {n}, {len(offsets)} offsets: {successes} translations, "
              f"{product_points} rational primitive tuples")


if __name__ == "__main__":
    finite_bound(168, 0, 0, 19, 924)
    finite_bound(169, 9, 3, 22, 917)
    finite_bound(2, 0, 0, 2, 621, prefix=592)
    finite_bound(128, 0, 0, 20, 838, prefix=146)
    for n in (3, 5):
        small_field(n)
