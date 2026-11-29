"""Check the joint small-Frobenius cubic-pencil obstruction in the q=1024 coordinate.

Build the companion C++17 NTL backend and pass its path. Requires python-flint.
OMP_NUM_THREADS controls concurrent binary factorizations.
"""

import argparse
import json
import subprocess
from collections import Counter
from functools import reduce
from itertools import combinations, product
from math import gcd
from operator import xor
from pathlib import Path

from check_1229_cubic_constant_descent import field_context
from check_1229_factor_base_orders import read_table
from check_1229_kummer_partners import WITNESSES as KUMMER
from check_1229_octic_norms import fixed_masks
from check_1229_octic_relations import verify_product
from check_degree_1229 import COFACTOR
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


P = 0x15F
PAIRS = tuple(combinations(range(4), 2))
FIELD, RING = field_context(8, P)
ELEMENTS = [FIELD([(i >> j) & 1 for j in range(8)]) for i in range(256)]
H0, H1 = polynomial(37), polynomial(10)


def code(value):
    return mask_of(value.polynomial())


def native(backend, mode, polynomials):
    result = subprocess.run([backend, mode], input="".join(f"{h:x}\n" for h in polynomials),
                            text=True, stdout=subprocess.PIPE, check=True)
    lines = result.stdout.splitlines()
    if len(lines) != len(polynomials):
        raise ArithmeticError(f"incomplete {mode} output")
    return lines


def original_partners(fixed):
    partners = set()
    for row in json.loads((DATA / "degree-1229-subspace-partners.json").read_text())["pencils"]:
        masks = {int(m, 16) for m, _ in row[-1]}
        partner, = masks - fixed - {P}
        partners.add(partner)
    for j, _, _, _, source, compact in json.loads(
            (DATA / "degree-1229-bivariate-partners.json").read_text())["forms"]:
        weights = Counter({int(m, 16): e for m, e in source})
        weights.subtract({int(m, 16): (1 << j)*e for m, e in compact})
        partner, = {m for m, e in weights.items() if e and m not in fixed and m != P}
        partners.add(partner)
    old, _ = verify_product()
    partners.add(old)
    if len(partners) != 335 or min(m.bit_length()-1 for m in partners) <= 12:
        raise ArithmeticError("incorrect original partner set")
    return sorted(partners)


def pencils(constants):
    """Reduced echelon representatives of the two-dimensional polynomial spaces."""
    for i, k in PAIRS:
        free = [(r, c) for r, p in enumerate((i, k)) for c in range(p+1, 4) if c != k]
        for entries in product(constants, repeat=len(free)):
            a, b = [[FIELD.zero() for _ in range(4)] for _ in range(2)]
            a[i], b[k] = FIELD.one(), FIELD.one()
            for (r, c), value in zip(free, entries):
                (a, b)[r][c] = value
            yield a, b


def columns(u, v):
    return [sum((u**(k-1-s)*v**(i+s) for s in range(k-i)), FIELD.zero()) for i, k in PAIRS]


def norm_pairs(j, field):
    q, gap = 1 << j, 1024 >> j
    z = FIELD.gen()
    beta = (z**5+z**2+1)/(z**3+z)
    source_columns, compact_columns = columns(z**q, z), columns(beta**gap, z)
    constants = [c for c in ELEMENTS if c**q == c]
    degree = 2*j
    stride = degree+1
    powers = [mask_of(H0**(gap*l)*H1**(gap*(degree-l))) for l in range(degree+1)]
    denominator = H1.pow_mod(1024*degree, field)
    target = polynomial(P)
    subspaces, hits = 0, 0
    orbits, pairs = set(), set()
    for a, b in pencils(constants):
        subspaces += 1
        minors = [a[i]*b[k]+a[k]*b[i] for i, k in PAIRS]
        incident = any(sum((p*c for p, c in zip(minors, col)), FIELD.zero()).is_zero()
                       for col in (source_columns, compact_columns))
        hits += incident
        if j == 4 and not incident:
            continue
        conjugate = minors
        orbit = []
        for _ in range(j):
            orbit.append(tuple(map(code, conjugate)))
            conjugate = [c**2 for c in conjugate]
        key = min(orbit)
        if key in orbits:
            continue
        orbits.add(key)
        if RING(a).gcd(RING(b)) != RING.one():
            continue

        # Pack the bivariate form by (i,l) -> stride*i+l. No carry between
        # variables is possible in the product of the j conjugate forms.
        encoded = [FIELD.zero() for _ in range(2*stride+3)]
        for (i, k), c in zip(PAIRS, minors):
            for s in range(k-i):
                encoded[(k-1-s)*stride+i+s] += c
        form, norm = RING(encoded), RING.one()
        for _ in range(j):
            norm *= form
            form = RING([c.frobenius() for c in form])
        if any(not (c.is_zero() or c.is_one()) for c in norm):
            raise ArithmeticError("cubic-pencil norm did not descend")
        monomials = [divmod(i, stride) for i, c in enumerate(norm) if c.is_one()]
        source = reduce(xor, (1 << (q*i+l) for i, l in monomials), 0)
        compact = reduce(xor, (powers[l] << i for i, l in monomials), 0)
        if (source, compact) in pairs:
            continue
        pairs.add((source, compact))
        s, d = polynomial(source), polynomial(compact)
        if (not s or not d or d.pow_mod(q, field) != denominator*s % field
                or bool(not (s % target) or not (d % target)) != (j == 4)):
            raise ArithmeticError("incorrect field identity or octic incidence")
    expected = (357, 0, 196, 147) if j == 2 else (70161, 4881, 4418, 4156)
    if (subspaces, hits, len(orbits), len(pairs)) != expected:
        raise ArithmeticError("incomplete cubic-pencil census")
    return sorted(pairs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    backend = parser.parse_args().backend.resolve()
    field = polynomial(read_table()[0])
    fixed = fixed_masks()
    if len(fixed) != 1304957 or P in fixed:
        raise ArithmeticError("incorrect fixed logarithm catalogue")
    partners = original_partners(fixed)
    for partner, result in zip(partners, native(backend, "ranks", partners), strict=True):
        # The sole five-dimensional span has one decomposable kernel point.
        # The two cubics it represents have a quadratic common factor.
        expected = (6, -1, 5, 2) if partner == 0x1100c6d95f5 else (6, -1, 6, -1)
        if tuple(map(int, result.split())) != expected:
            raise ArithmeticError("a partner admits a coprime cubic compact numerator")

    small = norm_pairs(2, field)
    larger_degrees = {row[-1] for row in KUMMER}
    degree_lists = native(backend, "q4", [d for _, d in small])
    if (len(KUMMER) != 25 or min(larger_degrees) <= 4*(2*5*64+2)
            or any(larger_degrees.intersection(map(int, line.split())) for line in degree_lists)):
        raise ArithmeticError("a compact factor could be a Kummer partner")

    through_octic = norm_pairs(4, field)
    pivots, forbidden = set(), fixed | set(partners) | {P}
    proofs = native(backend, "private", [d for _, d in through_octic])
    for line in proofs:
        mask, exponent = line.split()
        h, e = int(mask, 16), int(exponent)
        if h in forbidden or h in pivots or h.bit_length()-1 <= 80 or gcd(16*e, COFACTOR) != 1:
            raise ArithmeticError("incorrect private unit pivot")
        pivots.add(h)
    if min(h.bit_length()-1 for h in pivots) != 368:
        raise ArithmeticError("unexpected minimum private pivot degree")
    print("Verified 357 and 70,161 pencil spaces, 4,156 private compact pivots, "
          "and all 360 partner exclusions. The octic logarithm varies by every residue modulo C.")


if __name__ == "__main__":
    main()
