"""Check every q=4096 nonzero-radius Hermitian circle through the unresolved octic.

Supply the two native backends and the verified partner CSV used by
check_1229_octic_norms.py. All further finite-field calculations use python-flint.
"""

import argparse
import csv
from collections import Counter
from math import gcd
from pathlib import Path

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_poly

from check_1229_octic_norms import (
    COFACTOR, OCTIC, circle_equations, coefficients, fixed_masks, pencil_equations,
    read_offsets, read_table, variation,
)


Q = 4096
BINARY = fmpz_mod_poly_ctx(2)
SMALL_CENTERS = {
    12026308: (4610158, 4, 0x1015A5AE0F, {25: 1, 7555: 1, 1229501: 1}),
    15849899: (4605985, 4, 0x15D3C7FF63, {7: 2, 7953: 1, 1589727: 1}),
}


def digits(mask):
    return [(mask >> j) & 1 for j in range(mask.bit_length())]


def bits(value):
    return sum(int(v) << j for j, v in enumerate(value.to_list()))


def binary_mask(poly):
    mask = 0
    for i, c in enumerate(poly):
        if c == 1:
            mask |= 1 << i
        elif c != 0:
            raise ArithmeticError("binary coefficient norm failed to descend")
    return mask


def factor_mask(mask):
    factors = nmod_poly(digits(mask), 2).factor()[1]
    return {sum(int(c) << i for i, c in enumerate(f)): e for f, e in factors}


def full_degree_basis(field, degree):
    """Find a power basis of the subfield of degree 12 or 24 inside this binary field."""
    for mask in range(2, 256):
        t = field(digits(mask)) ** (((1 << field.degree()) - 1) // ((1 << degree) - 1))
        if t.frobenius(degree) != t or any(t.frobenius(degree // p) == t for p in (2, 3)):
            continue
        basis = [field.one()]
        for _ in range(1, degree):
            basis.append(basis[-1] * t)
        return basis
    raise ArithmeticError("unable to construct the required subfield")


def in_binary_span(columns, target):
    pivots = {}
    for row in columns:
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
    while target and target.bit_length() in pivots:
        target ^= pivots[target.bit_length()]
    return target == 0


def check_full_degree_inputs(prior):
    eligible = [p for p in prior if 48 <= p.bit_length() - 1 <= 216
                and (p.bit_length() - 1) % 24 == 0]
    census = Counter(p.bit_length() - 1 for p in eligible)
    if census != {48: 53, 72: 33, 96: 32, 120: 27, 144: 25, 168: 14, 192: 13, 216: 12}:
        raise ArithmeticError("incorrect list of external degree-24-multiple inputs")
    for mask in eligible:
        field = fq_default_ctx(modulus=BINARY(digits(mask)), var="t")
        t = field.gen()
        v = t ** 4
        u = (t ** 5 + t * t + 1) / (t ** 3 + t)
        center = full_degree_basis(field, 24)
        radius = full_degree_basis(field, 12)
        columns = [bits(v * z + u * z.frobenius(12)) for z in center]
        columns.extend(bits(z) for z in radius)
        if in_binary_span(columns, bits(u * v)):
            raise ArithmeticError(f"the external factor {mask} lies on a normalized Hermitian form")
    return len(eligible)


def proper_subfield_rows(prior):
    field = fq_default_ctx(modulus=BINARY(digits(0x100001b)), var="w")
    polynomials = fq_default_poly_ctx(field)
    x = polynomials.gen()
    theta = field.gen()
    order = Q * Q - 1
    if any(theta ** (order // p) == 1 for p in (3, 5, 7, 13, 17, 241)):
        raise ArithmeticError("incorrect primitive generator of the degree-24 field")

    def elements(d):
        step = theta ** (order // ((1 << d) - 1))
        z = field.one()
        yield field.zero()
        for _ in range((1 << d) - 1):
            yield z
            z *= step

    octic = polynomials(digits(OCTIC))
    a = next(z for z in elements(8) if octic(z) == 0)
    centers = {bits(z) for d in (8, 12) for z in elements(d)} - {bits(a)}
    if len(centers) != 4335:
        raise ArithmeticError("incorrect proper-subfield center count")
    h0, h1 = x ** 5 + x ** 2 + 1, x ** 3 + x
    cache = {}
    counts = Counter()
    new = {}
    for mask in centers:
        b = field(digits(mask))
        r = (a + b) * (a + b).frobenius(12)
        d = next(i for i in (1, 2, 3, 4, 6, 8, 12, 24)
                 if b.frobenius(i) == b and r.frobenius(i) == r)
        # A conjugate in this field need not pass through the chosen octic root.
        # It always gives the same binary coefficient norm.
        key = min((bits(b.frobenius(i)), bits(r.frobenius(i))) for i in range(d))
        if key not in cache:
            numerator = (h0 + b * h1) * (x ** 4 + b.frobenius(12)) + r * h1
            norm = polynomials.one()
            for i in range(d):
                norm *= polynomials([z.frobenius(i) for z in numerator])
            norm_bits = binary_mask(norm)
            if norm_bits.bit_length() - 1 != 9 * d:
                raise ArithmeticError("incorrect numerator norm degree")
            cache[key] = (norm_bits, factor_mask(norm_bits))
        norm_bits, factors = cache[key]
        nonlinear = {p for p in factors if 24 % (p.bit_length() - 1)}
        if any((p.bit_length() - 1) % d for p in nonlinear):
            raise ArithmeticError("nonlinear factor violates the circle field-of-definition bound")
        if not nonlinear:
            counts[d, "split"] += 1
        elif nonlinear <= prior:
            counts[d, "retained"] += 1
            new[mask] = (bits(r), d, norm_bits, factors)
        else:
            counts[d, "private"] += 1
    expected = {(2, "private"): 1, (4, "private"): 10, (4, "retained"): 2,
                (4, "split"): 3, (8, "private"): 236, (8, "split"): 3,
                (12, "private"): 4056, (12, "split"): 24}
    if counts != expected or new != SMALL_CENTERS:
        raise ArithmeticError("incorrect proper-subfield numerator census")
    torus_step = theta ** (Q - 1)
    minpolys = {}
    rows = []
    for bmask, (rmask, d, _, factors) in sorted(new.items()):
        center = field(digits(bmask)).frobenius(22)
        radius = field(digits(rmask)).frobenius(22)
        scale = radius ** (Q // 2)
        z = field.one()
        source = Counter()
        for _ in range(Q + 1):
            t = center + scale * z
            if (t + center) * (t + center).frobenius(12) != radius:
                raise ArithmeticError("incorrect source point")
            tmask = bits(t)
            if tmask not in minpolys:
                orbit = []
                poly = polynomials.one()
                u = t
                while not orbit or u != t:
                    orbit.append(bits(u))
                    poly *= x + u
                    u *= u
                minimal = binary_mask(poly)
                minpolys.update((v, minimal) for v in orbit)
            source[minpolys[tmask]] += 1
            z *= torus_step
        norm_source = {}
        for p, m in source.items():
            value, rem = divmod(d * m, p.bit_length() - 1)
            if rem:
                raise ArithmeticError("nonintegral source norm multiplicity")
            norm_source[p] = value
        if sum((p.bit_length() - 1) * m for p, m in norm_source.items()) != d * (Q + 1):
            raise ArithmeticError("incomplete source coefficient norm")
        row = coefficients(norm_source, factors, 1024)
        if not row.get(OCTIC):
            raise ArithmeticError("octic coefficient vanishes")
        rows.append(row)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pencil_backend", type=Path)
    parser.add_argument("circle_backend", type=Path)
    parser.add_argument("laws", type=Path)
    args = parser.parse_args()
    read_offsets(args.laws)
    with args.laws.open(newline="") as stream:
        prescribed = {int(row["mask"]): -int(row["slope"]) % COFACTOR
                      for row in csv.DictReader(stream)}
    prescribed[OCTIC] = 1
    modulus, _ = read_table()
    pencils = pencil_equations(args.pencil_backend.resolve(), modulus)
    circles = circle_equations(args.circle_backend.resolve(), args.pencil_backend.resolve(), modulus)
    fixed = fixed_masks()
    prior = fixed | set(prescribed) | {p for row in pencils for p in row}
    screened = check_full_degree_inputs(prior)
    new = proper_subfield_rows(prior)
    kept = circles + new
    occurrences = Counter(p for law in kept for p in law)
    private = [sum(p not in prior and p.bit_length() == 25 and occurrences[p] == 1
                   and gcd(c, COFACTOR) == 1 for p, c in law.items()) for law in kept]
    pivots = variation(pencils + kept, fixed, prescribed)
    if (len(fixed), len(prior), len(kept), min(private), max(private),
        private[-2:], pivots) != (1304957, 1308547, 29, 612, 3704, [616, 613], 631):
        raise ArithmeticError("incorrect private columns or extended null certificate")
    print(f"{screened} full-degree inputs excluded and all 4335 proper-subfield centers checked.")
    print("Of 16777215 centers, 72 split and 2 further centers have externally covered nonlinear factors.")
    print(f"All 619 Dickson and {len(kept)} retained circle equations pass the octic variation with {pivots} pivots.")


if __name__ == "__main__":
    main()
