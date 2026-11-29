"""Replay the affine subspace identities for the degree-1229 octic partners.

Run with uv run --no-project --with numpy --with python-flint==0.9.0 python
scripts/check_1229_subspace_partners.py --workers 4
"""

import argparse
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations
from math import gcd

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_octic_relations import coefficient_norm, verify_product
from check_1229_power_images import split_log_table
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


ARCHIVE = DATA / "degree-1229-subspace-partners.json"
OCTIC = 0x15f
LOCAL_PRIME_BOUND = 8317007399072301057
CONSTANTS = fq_default_ctx(modulus=fmpz_mod_poly_ctx(2)([1, 1, 0, 0, 1]), var="v")
RING = fq_default_poly_ctx(CONSTANTS)
T = RING.gen()
H0, H1 = T**5 + T**2 + 1, T**3 + T


@cache
def scalar(mask):
    return CONSTANTS([(mask >> i) & 1 for i in range(4)])


@cache
def certificate_field():
    field_mask, logs = split_log_table()
    field = polynomial(field_mask)
    x = polynomial(2)
    y = x.pow_mod(1024, field)
    if (y**5+y**2+1+(y**3+y)*x) % field != 0:
        raise ArithmeticError("the generator fails the q=1024 field identity")
    if x.pow_mod(GROUP, field) != 1 or any(x.pow_mod(GROUP//p, field) == 1 for p in PRIMES):
        raise ArithmeticError("the generator fails a known-prime test")
    return field, x, x.pow_mod(KNOWN, field), logs


def coefficient_degree(values):
    values = set(values)
    if values <= {0, 1}:
        return 1
    if values <= {0, 1, 6, 7}:
        return 2
    return 4


def norm(poly, degree):
    if degree == 4:
        return coefficient_norm(poly)
    conjugate, result = poly, RING.one()
    for _ in range(degree):
        result *= conjugate
        conjugate = RING([a**2 for a in conjugate.coeffs()])
    if conjugate != poly or any(a not in (0, 1) for a in result.coeffs()):
        raise ArithmeticError("coefficient norm did not descend to F2")
    return polynomial(sum(1 << i for i, a in enumerate(result.coeffs()) if a == 1))


def pencil(j, h, c, degree, encoded):
    coefficients = [(encoded >> (4*i)) & 15 for i in range(21)]
    m = max(i for i, a in enumerate(coefficients) if a)
    if (not 1 <= j <= m or not -1 <= h < 16 or not 0 <= c < 16 or encoded >> 84
            or coefficients[0] != 1 or degree != coefficient_degree([max(h, 0), c, *coefficients])):
        raise ValueError("malformed affine subspace pencil")
    additive = sum((scalar(a)*T**(1 << i) for i, a in enumerate(coefficients) if a), RING.zero())
    affine = additive + scalar(c)
    if T.pow_mod(1 << 20, affine) != T:
        raise ArithmeticError("affine source fails the exact splitting test")

    ell, z = max(j-10, 0), max(10-j, 0)
    low = 1 << max(i for i in range(j) if coefficients[i])
    high = 1 << (m-j)
    a, b, u, v = H0**(1 << z), H1**(1 << z), T**(1 << ell), RING.one()
    source = affine
    if h >= 0:
        shift = T + scalar(h)
        source = scalar(c)*shift**(1 << m) + sum(
            (scalar(k)*shift**((1 << m)-(1 << i)) for i, k in enumerate(coefficients) if k), RING.zero())
        a, b = b, a + scalar(h)**(1 << ell)*b
        u, v = RING.one(), u + scalar(h)**(1 << (ell+j))

    lower = scalar(c)**(1 << ell)*b**low
    upper = RING.zero()
    for i, k in enumerate(coefficients):
        if not k:
            continue
        k1 = scalar(k)**(1 << ell)
        if i < j:
            power = 1 << i
            lower += k1*a**power*b**(low-power)
        else:
            power = 1 << (i-j)
            upper += k1*u**power*v**(high-power)
    numerator = lower*v**high + upper*b**low
    return norm(source, degree), norm(numerator, degree), norm(T+scalar(h), degree) if h >= 0 else None, ell, 1 << z, low


def check_row(row):
    j, h, c, degree, code, entries = row
    source, numerator, shift, ell, z, low = pencil(j, h, c, degree, int(code, 16))
    _, factored = source.factor()
    if any(p.degree() > 20 for p, _ in factored):
        raise ArithmeticError("unexpected factor degree in a split norm source")
    field, x, base, logs = certificate_field()
    source_log = sum(logs[mask_of(p)]*e for p, e in factored) % COFACTOR
    if source.pow_mod(KNOWN, field) != base.pow_mod(source_log, field):
        raise ArithmeticError("split source logarithm failed direct field projection")
    shift_log = 0
    if shift is not None:
        shift_log = sum(logs[mask_of(p)]*e for p, e in shift.factor()[1]) % COFACTOR
        if shift.pow_mod(KNOWN, field) != base.pow_mod(shift_log, field):
            raise ArithmeticError("shift logarithm failed direct field projection")
    product = polynomial(1)
    listed = {}
    binary = fmpz_mod_poly_ctx(2)
    for mask, exponent in entries:
        mask = int(mask, 16)
        if mask in listed or not isinstance(exponent, int) or exponent < 1:
            raise ValueError("invalid factor listing")
        poly = polynomial(mask)
        if poly.degree() < 1 or not binary([int(v) for v in poly.coeffs()]).is_irreducible():
            raise ArithmeticError(f"reducible listed factor {mask:#x}")
        product *= poly**exponent
        listed[mask] = exponent
    if numerator != product or OCTIC not in listed:
        raise ArithmeticError("binary factor product differs from the reconstructed numerator")
    partners = {mask for mask in listed if mask != OCTIC and mask not in logs}
    if len(partners) != 1:
        raise ArithmeticError("expected one unlisted partner")
    partner, = partners
    p_power, d_power = listed[OCTIC], listed[partner]
    if p_power % d_power or p_power // d_power not in (1, 2):
        raise ArithmeticError("unexpected octic-to-partner multiplicity ratio")
    shift_factor = polynomial(1) if shift is None else shift**low
    right = (source * shift_factor).pow_mod(1 << ell, field)
    if (gcd(p_power*d_power, COFACTOR) != 1 or
            numerator.pow_mod(1 << j, field) != right*polynomial(10).pow_mod((1 << j)*degree*z*low, field) % field):
        raise ArithmeticError("unprojected norm identity failed")
    residual = polynomial(1)
    known_sum = 0
    for mask, exp in listed.items():
        if mask not in (OCTIC, partner):
            residual *= polynomial(mask)**exp
            known_sum += logs[mask]*exp
    if residual.pow_mod(KNOWN, field) != base.pow_mod(known_sum % COFACTOR, field):
        raise ArithmeticError("numerator cofactors failed direct field projection")
    law = (pow(2, ell-j, COFACTOR)*(source_log+low*shift_log)
           + degree*z*low*(logs[2]+2*logs[3])-known_sum) % COFACTOR
    vp, vd = polynomial(OCTIC), polynomial(partner)
    group_value = (vp**p_power*vd**d_power) % field
    if group_value.pow_mod(KNOWN, field) != base.pow_mod(law, field):
        raise ArithmeticError("projected field identity failed")
    if any(vd.pow_mod(GROUP//p, field) == 1 for p in PRIMES):
        raise ArithmeticError("partner failed an individual known-prime test")
    full_product = all(group_value.pow_mod(GROUP//p, field) != 1 for p in PRIMES)
    if not full_product:
        raise ArithmeticError("partner product failed a known-prime test")
    return partner, p_power // d_power, law*pow(p_power, -1, COFACTOR) % COFACTOR, full_product


def verified_partner_laws(workers=1):
    """Return D_mask -> (slope, failure offset), including the degree-976 partner."""
    data = json.loads(ARCHIVE.read_text())
    rows = data["pencils"]
    field, _, _, _ = certificate_field()
    if any(polynomial(OCTIC).pow_mod(GROUP//p, field) == 1 for p in PRIMES):
        raise ArithmeticError("octic failed an individual known-prime test")
    with ProcessPoolExecutor(workers) as pool:
        results = list(pool.map(check_row, rows))
    laws = {}
    for partner, slope, offset, _ in results:
        if partner in laws and laws[partner] != (slope, offset):
            raise ArithmeticError("conflicting laws for one partner")
        laws[partner] = (slope, offset)
    histogram = Counter(mask.bit_length()-1 for mask in laws)
    slopes = Counter(slope for slope, _ in laws.values())
    if len({tuple(row[:5]) for row in rows}) != 237 or len(rows) != 237 or slopes != {1: 212, 2: 2}:
        raise ArithmeticError("the archived pencils differ from the published census")
    print(f"Verified {len(rows)} pencils, {len(laws)} distinct subspace partners. Partner degrees: {dict(sorted(histogram.items()))}")
    print(f"Normalized slopes for subspace partners: {dict(sorted(slopes.items()))}")
    print(f"{sum(full for _, _, _, full in results)} pencil products passed all four known-prime tests.")
    prior_partner, prior_offset = verify_product()
    if prior_partner in laws:
        raise ArithmeticError("the degree-976 partner duplicates a subspace partner")
    laws[prior_partner] = (1, prior_offset)
    if len({mask_of(polynomial(mask) % field) for mask in [OCTIC, *laws]}) != len(laws)+1:
        raise ArithmeticError("some of the certified field values coincide")
    offsets = [0, *(offset for _, offset in laws.values())]
    for u, v in combinations(offsets, 2):
        if gcd(u-v, COFACTOR) != 1:
            raise ArithmeticError("two failure offsets coincide modulo a cofactor prime")
    if LOCAL_PRIME_BOUND**15 <= COFACTOR or (1 << 68)**14 <= COFACTOR:
        raise ArithmeticError("insufficient prime bound")
    print(f"All {len(offsets)*(len(offsets)-1)//2} pairs of the {len(offsets)} distinct values have coprime indices.")
    print(f"At least {len(offsets)-14} octic or partner values are primitive from the local bound.")
    print(f"The published 68-bit trial-factoring bound gives at least {len(offsets)-13} primitive values.")
    return laws


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if args.workers <= 0:
        parser.error("workers must be positive")
    verified_partner_laws(args.workers)


if __name__ == "__main__":
    main()
