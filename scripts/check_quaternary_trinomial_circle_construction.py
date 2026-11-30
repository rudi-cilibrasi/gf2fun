"""Count primitive five-term coefficient norms by separate radial and circle gcds."""

import argparse
import json
import subprocess
import sys
from math import gcd, prod
from pathlib import Path

from flint import fmpz, fq_default_ctx, fq_default_poly_ctx, nmod_poly

from check_product_range import prime_index_powers


DATA = Path(__file__).resolve().parents[1] / "data"
QUATERNARY = fq_default_ctx(2, 2, "w")
RING = fq_default_poly_ctx(QUATERNARY)
OMEGA = QUATERNARY.gen()
U = RING.gen()
S = nmod_poly([0, 1], 2)


def prime_divisors(n):
    return [int(p) for p, _ in fmpz(n).factor()]


def primitive_intersection(f, order):
    """Monic product of the common roots of f and the reduced cyclotomic polynomial."""
    x = U if isinstance(f, type(U)) else S
    part = f.gcd(x.pow_mod(order, f) - 1)
    for p in prime_divisors(order):
        if part.degree() == 0:
            break
        removed = part.gcd(x.pow_mod(order // p, part) - 1)
        part = part // removed
    return part


def radial_polynomial(a, b):
    norm = S**a
    trace = norm + S**b + 1
    dickson = [S * 0, trace]
    for _ in range(2, b + 1):
        dickson.append(trace * dickson[-1] + norm * dickson[-2])
    result = S**(a*b)
    for j in range(a + 1):
        if (j & a) == j:
            result += S**(a*j) * dickson[b-j]
    return result


def angular_polynomial(a, b):
    denominator = U**b * OMEGA + U**a * OMEGA**2
    return (1 + U**b)**b + (U**a * OMEGA**2 + OMEGA)**a * denominator**(b-a)


def supports(a, b):
    diagonal = {0, 2*a, 2*b}
    first = diagonal | {a, b}
    second = diagonal | {b, a+b}
    return [sorted(row) for row in
            (first, second, {2*b-i for i in first}, {2*b-i for i in second})]


def check_small():
    count = successes = radial_only = angular_only = 0
    for b in range(5, 40, 2):
        if b % 3 == 0:
            continue
        q = 1 << b
        group = q*q - 1
        circle = (q+1) // 3
        for a in range(1, (b+1)//2):
            if gcd(a, b) != 1 or (a+b) % 3:
                continue
            radial, angular = radial_polynomial(a, b), angular_polynomial(a, b)
            if radial.degree() != b*b or angular.degree() != b*b:
                raise ArithmeticError("incorrect eliminant degree")
            radial_count = primitive_intersection(radial, q-1).degree()
            angular_count = primitive_intersection(angular, circle).degree()
            relative = U**b + U**a * OMEGA + 1
            for eliminant, variable, order, source_order in (
                    (radial, S, q-1, group), (angular, U, circle, (q-1)*circle)):
                projection = eliminant.gcd(variable.pow_mod(order, eliminant) - 1)
                sources = relative.gcd(U.pow_mod(source_order, relative) - 1)
                if projection.degree() != sources.degree():
                    raise ArithmeticError(f"projection lost a source at {(a, b)}")
            irreducible = relative.is_irreducible()
            if irreducible:
                expected_degrees = [b] + [2*b] * ((b-1)//2)
                radial_factors = radial.factor()[1]
                angular_factors = angular.factor()[1]
                if (sorted(h.degree() for h, _ in radial_factors) != expected_degrees
                        or [h.degree() for h, _ in angular_factors] != [b] * b):
                    raise ArithmeticError(f"unexpected full projection factorization at {(a, b)}")
                for val, order, exponent in ((radial_count, q-1, q+1),
                                             (angular_count, circle, q-1)):
                    image = U.pow_mod(exponent, relative)
                    primitive = image.pow_mod(order, relative) == 1 and all(
                        v != 1 for _, v in prime_index_powers(
                            image, order, prime_divisors(order), relative,
                            power_mod=type(U).pow_mod))
                    if val != (b if primitive else 0):
                        raise ArithmeticError(f"projection disagreement for {(a, b)}")
            elif radial_count or angular_count:
                raise ArithmeticError(f"full projection on reducible input {(a, b)}")
            expected = bool(radial_count and angular_count)
            if len({tuple(row) for row in supports(a, b)}) != 4:
                raise ArithmeticError("repeated binary support")
            for row in supports(a, b):
                f = sum((S**i for i in row), S * 0)
                primitive = S.pow_mod(group, f) == 1 and all(
                    v != 1 for _, v in prime_index_powers(S, group, prime_divisors(group), f))
                if primitive != expected:
                    raise ArithmeticError(f"binary order disagreement for {(a, b)}")
            count += 1
            successes += expected
            radial_only += bool(radial_count and not angular_count)
            angular_only += bool(angular_count and not radial_count)
    print(f"{count} supports, {successes} primitive quadruples, {radial_only} radial-only "
          f"and {angular_only} angular-only projections")


def check_one_sided():
    a, b = 17, 145
    q = 1 << b
    circle_order = (q+1) // 3
    radial = primitive_intersection(radial_polynomial(a, b), q-1)
    angular = primitive_intersection(angular_polynomial(a, b), circle_order)
    relative = U**b + U**a * OMEGA + 1
    image = U.pow_mod(q-1, relative)
    if (radial.degree(), angular.degree()) != (b, 0) or not relative.is_irreducible():
        raise ArithmeticError("one-sided primitive projection control failed")
    if circle_order % 59 or image.pow_mod(circle_order // 59, relative) != 1:
        raise ArithmeticError("expected angular index divisor 59")
    print("a=17, b=145: primitive radial projection; angular index divisible by 59")


def check_examples(backend):
    """Reuse the NTL binary order checker and the previously certified integer tables."""
    sys.set_int_max_str_digits(0)
    factors = {
        2558: json.loads((DATA / "mersenne-2417-2560.json").read_text())["2558"],
        14834: json.loads((DATA / "mers-project-sparse-orders.json").read_text())["14834"][
            "order_factors"],
    }
    seen = set()
    for a, b in ((89, 1279), (2837, 7417), (3080, 7417)):
        n = 2*b
        primes = sorted(set(factors[n]))
        if prod(factors[n]) != (1 << n) - 1:
            raise ArithmeticError("integer factor product")
        rows = []
        for support in supports(a, b):
            if len(support) != 5 or tuple(support) in seen:
                raise ArithmeticError("incorrect or duplicate witness support")
            seen.add(tuple(support))
            for p in primes:
                rows.append(" ".join(map(str, [n, *support[1:-1], p])))
        output = subprocess.run([backend, "--orders"], input="\n".join(rows)+"\n",
                                text=True, capture_output=True, check=True).stdout.splitlines()
        if output != ["1 1 1"] * len(rows):
            raise ArithmeticError(f"NTL irreducibility or index failure at {(a, b)}")
        print(f"a={a}, b={b}, all four complete orders verified in degree {n} "
              f"with {len(primes)} prime-index powers each", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ntl", type=Path, help="compiled check_large_prime_degree_supports.cpp")
    args = parser.parse_args()
    check_small()
    check_one_sided()
    if args.ntl:
        check_examples(args.ntl.resolve())
