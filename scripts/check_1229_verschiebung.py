"""Classify x^(2^k) = x + 1/x in degree 1229 and check exact elliptic logarithms."""

import argparse
import json
from collections import Counter
from math import gcd
from pathlib import Path

from check_degree_1229 import COFACTOR, GROUP, N, PRIMES
from check_factor_base import polynomial


ONE = (1, 0)
PI = (0, 1)
VERSCHIEBUNG = (-1, -1)
TABLE = Path(__file__).resolve().parents[1] / "data" / "degree-1229-verschiebung.json"


def multiply(left, right):
    a, b = left
    c, d = right
    return a*c - 2*b*d, a*d + b*c - b*d


def add(left, right, sign=1):
    return left[0] + sign*right[0], left[1] + sign*right[1]


def norm(element):
    a, b = element
    return a*a - a*b + 2*b*b


def ideal_gcd(left, right):
    while right != (0, 0):
        c, d = right
        denominator = norm(right)
        u, v = multiply(left, (c-d, -d))
        # Round the imaginary coordinate first, then the real coordinate
        # in the embedding pi=(-1+i sqrt(7))/2. Error norm <= 11/16.
        j = (2*v + denominator) // (2*denominator)
        i = (2*u - v + j*denominator + denominator) // (2*denominator)
        remainder = add(left, multiply(right, (i, j)), -1)
        if norm(remainder) >= denominator:
            raise ArithmeticError("nondecreasing Euclidean remainder")
        left, right = right, remainder
    return left if left[0] >= 0 else (-left[0], -left[1])


def classify():
    powers = [ONE]
    for _ in range(N):
        powers.append(multiply(powers[-1], PI))
    rows = {}
    for k, frobenius in enumerate(powers[:-1]):
        for u in (-1, 1):
            for v in (-1, 1):
                generator = ideal_gcd(add(frobenius, VERSCHIEBUNG, u), add(powers[N], ONE, v))
                if norm(generator) > 1:
                    if k in rows:
                        raise ArithmeticError("overlapping sign cases")
                    rows[k] = (u, v, generator)
    return rows


def orbit(k, generator):
    a, b = generator
    r = norm(generator)
    scalar = -a * pow(b, -1, r) % r
    table = {}
    residue = 1
    for j in range(N):
        if residue in table:
            raise ArithmeticError(f"early abscissa repetition for {k=}")
        table[residue] = table[-residue % r] = j
        residue = residue*scalar % r
    if residue not in (1, r-1):
        raise ArithmeticError("incomplete Frobenius orbit")
    return r, scalar, table


def zech_exponents(k, generator):
    """Exponents e with 1+w^(2^j +/- 1) = w^e, via differential addition."""
    r, scalar, abscissa = orbit(k, generator)
    if len(abscissa) != r-1:
        raise ValueError("the Frobenius orbit must exhaust the nonzero torsion")
    inverse = pow((1 << (k+1)) - 4, -1, GROUP)
    half = (GROUP+1)//2
    for j in range(1, N):
        residue = pow(scalar, j, r)
        ends = (1 << abscissa[(1+residue) % r]) + (1 << abscissa[(1-residue) % r])
        difference = (ends - 2*((1 << j)+1))*inverse % GROUP
        yield j, (difference-1) % GROUP, (difference + ends*half) % GROUP


def verify(check_logs):
    rows = classify()
    expected = {150: (1, 1, (193, 2)), 254: (1, 1, (191, -2)),
                966: (-1, 1, (39, -14)), 986: (1, -1, (53, 14))}
    if rows != expected:
        raise ArithmeticError(f"unexpected ideal gcds {rows}")
    masks = {int(k): [int(mask, 16) for mask in values]
             for k, values in json.loads(TABLE.read_text()).items()}
    if set(masks) != set(rows):
        raise ArithmeticError("missing exponents in the modulus table")
    x = polynomial(2)
    weights = []
    for k, (_, _, generator) in rows.items():
        r, _, _ = orbit(k, generator)
        if len(set(masks[k])) != (r-1)//(2*N) or len(masks[k]) != len(set(masks[k])):
            raise ArithmeticError("incomplete list of distinct moduli")
        for mask in masks[k]:
            f = polynomial(mask)
            # Rabin irreducibility criterion for prime degree N.
            if f.degree() != N or f(0) == 0 or f(1) == 0 or x.pow_mod(1 << N, f) != x:
                raise ArithmeticError("invalid degree-1229 field")
            if x.pow_mod((1 << k)+1, f) != x*x+1:
                raise ArithmeticError("incorrect Frobenius equation")
            if any(x.pow_mod(GROUP//p, f) == 1 for p in PRIMES):
                raise ArithmeticError("root failed a known-prime order test")
            weights.append(mask.bit_count())
        print(f"k={k}: norm {r}, {len(masks[k])} irreducible moduli")
    print(f"All {len(weights)} moduli pass the four known tests. Weights {min(weights)} to {max(weights)}.")
    for k in (966, 986):
        f = polynomial(masks[k][0])
        inverses = Counter()
        exponents = Counter()
        for j, minus, plus in zech_exponents(k, rows[k][2]):
            for sign, e in ((-1, minus), (1, plus)):
                inverses[gcd(e, COFACTOR)] += 1
                exponents[gcd(e, GROUP)] += 1
                if check_logs or j in (1, 2, 3, 37, 615, N-1):
                    if x.pow_mod(e, f) != 1+x.pow_mod((1 << j)+sign, f):
                        raise ArithmeticError(f"incorrect logarithm at {k=}, {j=}, {sign=}")
        print(f"k={k}: gcd with the cofactor {dict(inverses)}, gcd with the group order {dict(exponents)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-powers", action="store_true",
                        help="verify every logarithm by field powering in addition to the formula and spot checks")
    verify(parser.parse_args().all_powers)
