"""Check which primes can divide a degree-1229 exponent with few signed binary digits.

The default compares all signed-digit orbits of weight at most two. Use
--weight 3 for the full six-term divisibility test. The latter uses about 9
GiB for FLINT's product tree. Run with uv run --no-project --with gmpy2
--with python-flint==0.9.0 python scripts/check_1229_sparse_exponents.py --weight 3.
Use --example to print the explicit 535-term primitive polynomial. Add --inverse for
the inverse unit family, or use --inverse-pairs to classify the overlap modulo C. To
verify its minimum in this family, build the backend and pass its path
as --backend together with --example.
g++ -O3 -std=c++17 -fopenmp scripts/census_1229_signed_generator.cpp -lntl -lgmp -o /tmp/generator-min
"""

import argparse
import json
import subprocess
from collections import Counter
from math import comb, gcd
from pathlib import Path

from check_degree_1229 import COFACTOR, GROUP, N, PRIMES


def representatives(weight):
    """One per cyclic shift and overall sign for each nonadjacent signed word."""
    yield 1
    for j in range(2, N//2+1):
        yield 1 + (1 << j)
        yield 1 - (1 << j)
    if weight == 2:
        return
    for a in range(2, N//3+1):
        for b in range(a, N-2*a+1):
            c = N-a-b
            if (a, b, c) > min((b, c, a), (c, a, b)):
                continue
            middle, last = 1 << a, 1 << (a+b)
            for s in (1, -1):
                for t in (1, -1):
                    yield 1+s*middle+t*last


def product_tree(ring, roots, start, end):
    """Monic product, balanced so that both factors have comparable degree."""
    if end-start == 1:
        return ring([-roots[start], 1])
    mid = (start+end)//2
    return product_tree(ring, roots, start, mid)*product_tree(ring, roots, mid, end)


def check(weight):
    import gmpy2
    from flint import fmpz_mod_poly_ctx

    small = PRIMES[0]*PRIMES[1]
    examples = (1, 1-(1 << 42)-(1 << 66), 1+(1 << 116)-(1 << 141),
                1+(1 << 155)-(1 << 138)-(1 << 550))
    if tuple(gcd(x, GROUP) for x in examples) != (1, PRIMES[0], PRIMES[1], small):
        raise ArithmeticError("the examples did not attain all four proper gcds")
    modulus = GROUP//small
    if modulus != COFACTOR*PRIMES[2]*PRIMES[3]:
        raise ArithmeticError("order components differ from the degree-1229 certificate")
    roots = []
    indices = Counter()
    product = gmpy2.mpz(1)
    for scalar in representatives(weight):
        indices[gcd(scalar, small)] += 1
        h = int(gmpy2.powmod(scalar, 2*N, modulus))
        roots.append(h)
        product = product*h % modulus
    expected = sum(2**(k-1)*comb(N-k-1, k-1)//k for k in range(1, weight+1))
    if len(roots) != expected or len(set(roots)) != expected:
        raise ArithmeticError("unexpected number of distinct signed rotation classes")
    expected_indices = {1: 1227} if weight == 2 else {1: 1000771, PRIMES[0]: 36, PRIMES[1]: 20}
    if indices != expected_indices:
        raise ArithmeticError("unexpected indices at the two small primes")
    if gcd(product, modulus) != 1:
        raise ArithmeticError(f"a representative found divisor {gcd(product, modulus)}")
    print(f"Checking {expected:,} distinct classes modulo the {modulus.bit_length()}-bit modulus.", flush=True)
    ring = fmpz_mod_poly_ctx(modulus)
    poly = product_tree(ring, roots, 0, expected)
    # The product of these values is, up to sign, the squared Vandermonde.
    # All products and remainders use monic divisors and work over a composite modulus.
    product = gmpy2.mpz(1)
    for value in poly.derivative().multipoint_evaluate(roots):
        product = product*int(value) % modulus
    divisor = gcd(product, modulus)
    if divisor != 1:
        raise ArithmeticError(f"two classes coincide modulo a divisor: gcd {divisor}")
    print(f"Discriminant product residue {product}; gcd 1.")
    for index, count in sorted(indices.items()):
        print(f"Index {index}: {count:,} classes, {2*N*count:,} signed exponents.")
    print(f"For every nonzero residue e represented by at most {2*weight} signed powers of two, "
          f"gcd(e, 2^{N}-1) divides {small}.")


def check_inverse_pairs():
    """Compare all signed words with their multiplicative inverses modulo the cofactor."""
    import gmpy2

    cofactor = gmpy2.mpz(COFACTOR)
    labels = {}
    for e in representatives(3):
        key = gmpy2.powmod(e, 2*N, cofactor)
        if key in labels:
            raise ArithmeticError("signed words share a power label")
        labels[key] = e
    if len(labels) != 1000827:
        raise ArithmeticError("incomplete signed-word enumeration")
    shifts = {s*(1<<j) % COFACTOR: s*(1<<j) for j in range(N) for s in (1,-1)}
    matches = set()
    for key, e in labels.items():
        f = labels.get(gmpy2.invert(key, cofactor))
        if f is None:
            continue
        shift = shifts.get(e*f % COFACTOR)
        if shift is not None:
            if (e*f-shift) % GROUP:
                raise ArithmeticError("a cofactor inverse pair fails modulo the full order")
            matches.add(tuple(sorted((e,f))))
    expected = {(1,1), tuple(sorted((1-(1<<410),1+(1<<409)+(1<<819)))),
                tuple(sorted((1-(1<<614),1+(1<<614)))),
                tuple(sorted((1-4-(1<<616),1-4+(1<<616))))}
    if matches != expected:
        raise ArithmeticError("unexpected inverse pair")
    print("Exactly seven signed-word classes also have a signed-word inverse modulo C.")
    print("All three nontrivial unordered inverse pairs persist modulo the full order.")


def check_example(backend=None, inverse=False):
    from check_1229_factor_base_orders import METADATA
    from check_1229_frobenius_models import power_basis_expression
    from check_factor_base import polynomial
    from period_coordinate import mask_of

    # Theorem 1229-q1024-primitive certifies x for this precise modulus.
    field_mask = int(json.loads(METADATA.read_text())["modulus_hex"], 16)
    field, x = polynomial(field_mask), polynomial(2)
    a,b = (256,692) if inverse else (164,819)
    exponent = 1 - (1 << a) + (1 << b)
    if gcd(exponent, GROUP) != 1:
        raise ArithmeticError("exponent does not preserve full order")
    if inverse:
        exponent = pow(exponent,-1,GROUP)
    value = x.pow_mod(exponent, field)
    coefficients = power_basis_expression(mask_of(value), mask_of(value.pow_mod(N, field)), field_mask)
    minimal = x**N + coefficients
    mask = mask_of(minimal)
    if minimal.compose_mod(value, field) != 0 or mask.bit_count() != 535:
        raise ArithmeticError("the 535-term polynomial does not check")
    print(f"Weight {mask.bit_count()}, coefficient mask {mask:#x}.")
    if backend:
        result = subprocess.run([backend.resolve(), *(["--inverse"] if inverse else [])], input=str(field_mask), text=True,
                                capture_output=True, check=True)
        count, weight, u, sign_u, v, sign_v = map(int, result.stdout.split())
        if (count,weight) != (1000771 if inverse else 1000827,535):
            raise ArithmeticError("the exhaustive signed-power count or minimum differs")
        if not inverse and (u,sign_u,v,sign_v) != (164,-1,819,1):
            raise ArithmeticError("the exhaustive signed-power minimum differs")
        print(f"Minimum verified over {count:,} signed rotation classes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weight", type=int, choices=(2, 3), default=2)
    parser.add_argument("--example", action="store_true", help="print the 535-term primitive polynomial")
    parser.add_argument("--backend", type=Path, help="also replay the exhaustive minimum with the NTL backend")
    parser.add_argument("--inverse", action="store_true", help="test the inverse unit exponents with --example")
    parser.add_argument("--inverse-pairs", action="store_true", help="classify every sparse signed inverse modulo C")
    args = parser.parse_args()
    if args.inverse and not args.example:
        parser.error("--inverse requires --example")
    if args.inverse_pairs:
        check_inverse_pairs()
    elif args.example:
        check_example(args.backend, args.inverse)
    elif args.backend:
        parser.error("--backend requires --example")
    else:
        check(args.weight)
