"""Check the two secondary multiplicative-order restrictions at degree 1229.

The default checks the product gcds and recovers a planted prime at two prescribed first collisions.
With --replay the two product and terminal residues are recomputed from z.
"""
import argparse
import json
from math import gcd
from pathlib import Path

import gmpy2

from check_1229_semismooth import COFACTOR, later_base


DATA = Path(__file__).resolve().parents[1] / 'data/degree-1229-secondary-orders.json'
LENGTHS = {'2': 2**27, 'C': 2**17}


def orbit_product(base, multiplier, length, modulus):
    modulus = gmpy2.mpz(modulus)
    base = gmpy2.mpz(base)
    x = base
    product = gmpy2.mpz(1)
    if multiplier == 2:
        for _ in range(length):
            x = x*x % modulus
            product = product*(x-base) % modulus
    else:
        for _ in range(length):
            x = gmpy2.powmod(x, multiplier, modulus)
            product = product*(x-base) % modulus
    return int(x), int(product)


def check(record, replay):
    z = later_base(10**15)
    if (int(record['cofactor']) != COFACTOR or int(record['base']) != z or
            gcd(z*(z-1), COFACTOR) != 1 or set(record['orbits']) != set(LENGTHS)):
        raise ArithmeticError('incorrect underlying cofactor or stage base')
    # 2 has order 11 at 23 and order 23 at 47. Modulo 11, the orders
    # of 2 and 23*47 (= 47 modulo 11) are 10 and 5 respectively.
    control = 23*47
    for b, j in [(2, 10), (control, 5)]:
        if (gcd(orbit_product(2, b, j-1, control)[1], control) != 1 or
                gcd(orbit_product(2, b, j, control)[1], control) != 23):
            raise ArithmeticError('failed to recover the planted prime at its first collision')
    for label, length in LENGTHS.items():
        row = record['orbits'][label]
        terminal, product = int(row['terminal']), int(row['product'])
        if (row['length'] != length or not 0 < terminal < COFACTOR or
                not 0 < product < COFACTOR or gcd(product, COFACTOR) != 1):
            raise ArithmeticError(f'incorrect {label} orbit receipt or gcd')
        if replay:
            b = 2 if label == '2' else COFACTOR
            if orbit_product(z, b, length, COFACTOR) != (terminal, product):
                raise ArithmeticError(f'{label} orbit computation differs')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    check(json.loads(DATA.read_text()), args.replay)
    print(f'For p=1+2458*t*q dividing C with p <= 2^73, ord_q(2) > {LENGTHS["2"]} and ord_q(C/p) > {LENGTHS["C"]}.')


if __name__ == '__main__':
    main()
