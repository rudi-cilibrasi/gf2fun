"""Verify the degree-736 partner of the octic 0x15f and the primitive partner ratio.

Run with uv run --no-project --with python-flint==0.9.0 \
    python scripts/check_1229_linearized_relations.py
"""
import argparse
import csv
import gzip
from math import gcd

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_factor_base_orders import read_table
from check_1229_octic_relations import coefficient_norm, factors, verify_product
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial


def main():
    constants = fq_default_ctx(modulus=fmpz_mod_poly_ctx(2)([1,1,0,0,1]), var='v')
    ring = fq_default_poly_ctx(constants)
    t = ring.gen()

    def scalar(mask):
        return constants([(mask >> i) & 1 for i in range(4)])

    h, c = scalar(4), scalar(3)
    coefficients = {i: scalar(a) for i, a in [(0,1), (5,9), (7,5), (8,1), (9,10), (10,11)]}
    additive = sum((a*t**(1 << i) for i,a in coefficients.items()), ring.zero())
    if t.pow_mod(1 << 20, additive+c) != t:
        raise ArithmeticError('the affine source does not divide T^(2^20)+T')
    u = c*(t+h)**1024 + sum((a*(t+h)**(1024-(1 << i)) for i,a in coefficients.items()), ring.zero())

    h0, h1 = t**5+t**2+1, t**3+t
    b = h0**32 + h*h1**32
    v = t+h**32
    g = h1**32*v**32 + b*(c*v**32 + sum(
        (a*v**(32-(1 << (i-5))) for i,a in coefficients.items() if i), ring.zero()))
    source, output, linear = map(coefficient_norm, [u, g, t+h])
    mask, table = read_table()
    field = polynomial(mask)
    x, den = polynomial(2), polynomial(10)
    if output.pow_mod(32, field) != source*linear*den.pow_mod(4096, field) % field:
        raise ArithmeticError('the unprojected linearized norm identity failed')
    source_factors = factors(source)
    if len(source_factors) != 206 or any(a not in table for a in source_factors):
        raise ArithmeticError('the fully split norm source has unexpected factors')
    if factors(linear) != {0x13: 1}:
        raise ArithmeticError('the projectivity denominator has the wrong norm')
    output_factors = factors(output)
    partner = max(output_factors)
    octic = 0x15f
    if partner.bit_length() != 737 or output_factors != {0x1f:1, octic:1, 0x1bf469:1, partner:1}:
        raise ArithmeticError('the compact numerator has unexpected factors or multiplicities')

    source_log = sum(table[a]*e for a,e in source_factors.items())
    product_log = (pow(32,-1,COFACTOR)*(source_log+table[0x13]+4096*(table[2]+2*table[3]))
                   -table[0x1f]-table[0x1bf469]) % COFACTOR
    old_partner, old_log = verify_product()
    product = polynomial(octic)*polynomial(partner) % field
    ratio = polynomial(partner)*polynomial(old_partner).xgcd(field)[1] % field
    for value, exponent in [(product, product_log), (ratio, (product_log-old_log) % COFACTOR)]:
        if (gcd(exponent, COFACTOR) != 1 or value.pow_mod(KNOWN, field) != x.pow_mod(KNOWN*exponent, field)
                or value.pow_mod(GROUP, field) != 1 or any(value.pow_mod(GROUP//p, field) == 1 for p in PRIMES)):
            raise ArithmeticError('a primitive-product or quotient certificate failed')
    if any(polynomial(partner).pow_mod(GROUP//p, field) == 1 for p in PRIMES):
        raise ArithmeticError('the degree-736 partner failed a known prime-index test')
    print(f'D736 = {partner:#x}\nProjected logarithm of P(x)D736(x) = {product_log}')
    print('P(x)D736(x) and D736(x)/D976(x) both have full order.')


def check_factor_base():
    modulus_mask, _ = read_table()
    field = polynomial(modulus_mask)
    base = polynomial(2).pow_mod(KNOWN, field)
    masks = set()
    orders = {}
    with gzip.open(DATA/'degree-1229-linearized-logs.csv.gz', 'rt') as stream:
        reader = csv.DictReader(stream)
        if reader.fieldnames != ['mask', 'exponent']:
            raise ArithmeticError('unexpected linearized logarithm archive header')
        for row in reader:
            mask, exponent = int(row['mask'], 16), int(row['exponent'])
            poly = polynomial(mask)
            if (mask in masks or not 0 <= exponent < COFACTOR or gcd(exponent, COFACTOR) != 1
                    or [(f.degree(), e) for f, e in poly.factor()[1]] != [(poly.degree(), 1)]
                    or poly.pow_mod(KNOWN, field) != base.pow_mod(exponent, field)):
                raise ArithmeticError(f'invalid projected logarithm for {mask:#x}')
            masks.add(mask)
            index = 1
            for prime in PRIMES:
                if poly.pow_mod(GROUP//prime, field) == 1:
                    index *= prime
            orders[index] = orders.get(index, 0) + 1
    if len(masks) != 173:
        raise ArithmeticError('incomplete linearized logarithm archive')
    print(f'Full group indices of 173 factors from split linearized sources are {orders}.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--factor-base', action='store_true', help='also check the 173 archived individual logarithms')
    args = parser.parse_args()
    main()
    if args.factor_base:
        check_factor_base()
