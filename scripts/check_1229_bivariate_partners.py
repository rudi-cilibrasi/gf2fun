"""Verify binary bivariate identities for the degree-1229 pentanomial descent.

Run with uv run --no-project --with python-flint==0.9.0 python
scripts/check_1229_bivariate_partners.py. Add --combined --workers 4
to compare with the independently certified affine-subspace partners.
The --export-laws option writes the verified residues for transfer searches.
"""

import argparse
import csv
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations
from math import gcd
from pathlib import Path

from flint import fmpz_mod_poly_ctx

from check_1229_subspace_partners import OCTIC, certificate_field, verified_partner_laws
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


ARCHIVE = DATA / "degree-1229-bivariate-partners.json"


@cache
def prime_polynomial(mask):
    p = polynomial(mask)
    binary = fmpz_mod_poly_ctx(2)
    if p.degree() < 1 or not binary([int(v) for v in p.coeffs()]).is_irreducible():
        raise ArithmeticError("a listed polynomial factor is reducible")
    return p


def verify_factors(entries, expected):
    product = polynomial(1)
    multiplicities = {}
    for label, exponent in entries:
        mask = int(label, 16)
        if exponent < 1 or mask in multiplicities:
            raise ValueError("invalid multiplicity or repeated factor")
        multiplicities[mask] = exponent
        product *= prime_polynomial(mask)**exponent
    if product != expected:
        raise ArithmeticError("the factors do not give the indicated specialization")
    return multiplicities


def verify_form(row):
    j, a, b, label, left_factors, right_factors = row
    code = int(label, 16)
    if not 1 <= j <= 10 or a < 1 or b < 1 or not 0 < code < 1 << ((a+1)*(b+1)):
        raise ValueError("invalid binary form")
    field, _, base, logs = certificate_field()
    q, z = 1 << j, 1 << (10-j)
    h0, h1 = polynomial(37), polynomial(10)
    left = polynomial(0)
    right = polynomial(0)
    for i in range(a+1):
        coefficient = (code >> (i*(b+1))) & ((1 << (b+1))-1)
        if coefficient:
            v = polynomial(coefficient)
            left += polynomial(1 << i)*v**q
            right += h0**(z*i)*h1**(z*(a-i))*v
    if right.pow_mod(q, field) != (left*h1.pow_mod(1024*a, field)) % field:
        raise ArithmeticError("the full field identity failed")
    exponents = Counter(verify_factors(left_factors, left))
    right_exponents = verify_factors(right_factors, right)
    exponents.subtract({p: q*e for p, e in right_exponents.items()})
    exponents[2] += 1024*a
    exponents[3] += 2048*a
    missing = {p for p, e in exponents.items() if e and p not in logs}
    if OCTIC not in missing or len(missing) != 2:
        raise ArithmeticError("expected exactly the octic and one partner")
    partner, = missing-{OCTIC}
    u, v = exponents[OCTIC], exponents[partner]
    if gcd(u*v, COFACTOR) != 1:
        raise ArithmeticError("nonunit exponent")
    total = -sum(e*logs[p] for p, e in exponents.items() if e and p not in missing)
    field_value = (polynomial(OCTIC).pow_mod(u % GROUP, field)
                   *polynomial(partner).pow_mod(v % GROUP, field)) % field
    if field_value.pow_mod(KNOWN, field) != base.pow_mod(total % COFACTOR, field):
        raise ArithmeticError("the projected logarithm failed")
    if any(polynomial(partner).pow_mod(GROUP//p, field) == 1 for p in PRIMES):
        raise ArithmeticError("a partner failed a known prime-index test")
    offset = total*pow(u, -1, COFACTOR) % COFACTOR
    slope = u*pow(v, -1, COFACTOR) % COFACTOR
    full_order = gcd(total, COFACTOR) == 1 and all(
        field_value.pow_mod(GROUP//p, field) != 1 for p in PRIMES)
    return partner, slope, offset, full_order


def verify_frobenius_offsets(offsets):
    """Check disjoint Frobenius orbits modulo every prime dividing the cofactor."""
    if offsets.count(0) != 1:
        raise ArithmeticError("the zero offset must occur once")
    powers = [pow(value, N, COFACTOR) for value in offsets]
    product = 1
    for left, right in combinations(powers, 2):
        product = product*(left-right) % COFACTOR
    if gcd(product, COFACTOR) != 1:
        raise ArithmeticError("two Frobenius orbits meet modulo a cofactor prime")
    return 1+(len(offsets)-1)*N


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--combined", action="store_true")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--export-laws", type=Path, help="write the verified mask, slope and failure offset as CSV")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("workers must be positive")
    rows = json.loads(ARCHIVE.read_text())["forms"]
    laws = verified_partner_laws(args.workers) if args.combined else {}
    baseline = set(laws)
    field, _, _, _ = certificate_field()
    if any(polynomial(OCTIC).pow_mod(GROUP//p, field) == 1 for p in PRIMES):
        raise ArithmeticError("octic failed a known-prime test")
    new_offsets = {}
    full = 0
    if args.workers == 1:
        verified = map(verify_form, rows)
    else:
        with ProcessPoolExecutor(args.workers) as pool:
            verified = list(pool.map(verify_form, rows))
    for p, slope, offset, primitive in verified:
        if p in new_offsets or (p in laws and laws[p] != (slope, offset)):
            raise ArithmeticError("duplicate or inconsistent binary partner")
        new_offsets[p] = offset
        laws[p] = slope, offset
        full += primitive
    if len(rows) != 121 or full != len(rows):
        raise ArithmeticError("the 121 full-order binary combinations did not all verify")
    if args.combined and len(laws) != 335:
        raise ArithmeticError("the two constructions must give 335 distinct partners")
    offsets = [0, *(offset for _, offset in laws.values())]
    if any(gcd(x-y, COFACTOR) != 1 for x, y in combinations(offsets, 2)):
        raise ArithmeticError("two failure residues meet at a cofactor prime")
    values = {mask_of(polynomial(p) % field) for p in [OCTIC, *laws]}
    if len(values) != len(offsets):
        raise ArithmeticError("the field values are not distinct")
    orbit_size = verify_frobenius_offsets(offsets)
    if args.export_laws:
        with args.export_laws.open("w", newline="") as stream:
            writer = csv.writer(stream)
            writer.writerow(("mask", "slope", "offset"))
            writer.writerow((OCTIC, 0, 0))
            writer.writerows((p, slope, offset) for p, (slope, offset) in sorted(laws.items()))
    print(f"Verified {len(rows)} binary forms and {full} full-order combinations.")
    print(f"New partners relative to starting set: {len(set(new_offsets)-baseline)}.")
    print(f"Pairwise coprime indices for {len(values)} distinct values, including the octic.")
    print(f"At least {len(values)-14} are primitive locally, or {len(values)-13} with the PrimeNet record.")
    print(f"The Frobenius orbits give {orbit_size} distinct failure residues at every cofactor prime.")


if __name__ == "__main__":
    main()
