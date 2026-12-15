"""Check an integer-polynomial certificate for each remaining stripped-return list."""
import argparse
import gzip
import json
import re
import subprocess
from collections import Counter
from math import gcd, prod

import gmpy2
from flint import fmpz_poly

from check_1229_bridge import C, DATA, E, J, R, U, V, STEP, require, signed_orders
from check_1229_joint_orders import L as PREVIOUS_L, Z as PREVIOUS_Z
from check_1229_repeat import bounds, classes, options

W = 366333312000000018112000000000000
T = STEP*W
BUDGET = C//(T*(STEP*U)**11)
CERT = DATA/'degree-1229-stripped-lists.json.gz'


def lists():
    require(BUDGET == 4571626672131 and T*(STEP*V)**11*87178291200 > C, 'prefix bounds')
    require(BUDGET < 8131356979200 and BUDGET//15637224960 < 300, 'upper limits')
    for a in classes:
        v = options(a, 299)

        def extend(i, row):
            left = 10-len(row)
            if left == 0:
                for duplicate in row:
                    if prod(row)*duplicate > BUDGET:
                        break
                    yield row+[duplicate]
                return
            for j in range(i, len(v)+1-left):
                if prod(row)*prod(v[j:j+left])*(row or v)[0] > BUDGET:
                    break
                yield from extend(j+1, row+[v[j]])

        for t in extend(0, []):
            value = prod(1+STEP*a*j for j in t) % 120
            u = next(i for i in range(1, 121)
                     if any((value*(1+STEP*i*r)-C) % 120 == 0
                            for r in range(1, 60) if gcd(r, 60) == 1))
            if u*prod(t) > BUDGET or set(range(1, 7)) <= {j % 7 for j in t}:
                continue
            yield a, u, t


def verify_one(case, record):
    a, u, t = case
    residue, minimum, values, center, radius, m, coeffs = record
    require((residue, minimum, values) == case and m >= 1, 'case')
    lo = U+1+(a-U-1) % 60
    hi = int(gmpy2.iroot(C//(T*STEP**11*u*prod(t)), 11)[0])
    require(center % 60 == a and center-60*radius <= lo and
            center+60*radius+60 > hi and radius >= 1, 'coverage')
    f = prod(fmpz_poly([1+STEP*j*center, STEP*j*60]) for j in t)
    inverse = pow(int(f[11]), -1, C)
    monic = fmpz_poly([int(x)*inverse % C for x in f])
    lower = prod(1+STEP*j*lo for j in t)
    require(0 < sum(abs(x)*radius**i for i, x in enumerate(coeffs)) < lower**m,
            'evaluation bound')
    g = fmpz_poly(coeffs)
    quotient = g
    for k in range(m, 0, -1):
        quotient, remainder = divmod(quotient, monic)
        require(all(int(x) % C**k == 0 for x in remainder), 'membership')
    for p in range(2, 101):
        if any(p % j == 0 for j in range(2, int(p**0.5)+1)):
            continue
        v = [x % p for x in reversed(coeffs)]
        for t in range(p):
            y = 0
            for x in v:
                y = (y*t+x) % p
            if not y:
                break
        else:
            return p
    raise ValueError('no root exclusion')


def propose(case, executable):
    """Generate an alternative certificate. Correctness only uses verify_one."""
    a, u, t = case
    lo = U+1+(a-U-1) % 60
    hi = int(gmpy2.iroot(C//(T*STEP**11*u*prod(t)), 11)[0])
    radius = max(1, ((hi-lo)//60+1)//2)
    center = lo+60*radius
    f = prod(fmpz_poly([1+STEP*j*center, STEP*j*60]) for j in t)
    inverse = pow(int(f[11]), -1, C)
    monic = fmpz_poly([int(x)*inverse % C for x in f])
    for m, dimension, bits in [(2, 37, 44), (3, 50, 49), (4, 61, 52), (5, 74, 54)]:
        if radius > 2**bits:
            continue
        powers = [monic**k*C**(m-k) for k in range(m+1)]
        rows = []
        for i in range(dimension):
            k = min(i//11, m)
            poly = powers[k].left_shift(i-11*k)
            row = [poly[j]*radius**j if j <= i else 0 for j in range(dimension)]
            rows.append('['+' '.join(map(str, row))+']')
        source = '['+'\n'.join(rows)+']\n'
        output = subprocess.check_output([executable], input=source, text=True)
        coeffs = list(map(int, re.findall(r'-?\d+', output)))[:dimension]
        require(len(coeffs) == dimension and all(x % radius**j == 0
                for j, x in enumerate(coeffs)), 'scaled vector')
        record = [a, u, t, center, radius, m, [x//radius**j for j, x in enumerate(coeffs)]]
        try:
            verify_one(case, record)
            return record
        except (ArithmeticError, ValueError):
            continue
    raise ValueError('no usable vector')


def check_sizes():
    bounds()
    l, z = PREVIOUS_L, PREVIOUS_Z
    require(l == 7112*10**12 and z == 2226*10**12+1, 'previous floors')
    threshold = STEP*z*l
    require(threshold*STEP*R[0]*E*J**10 > C, "two exceptional factors")
    require(threshold**2*J**10 > C and threshold*2**(76*11) > C, 'unique factor')
    require(threshold*(STEP*V)**11*87178291200 > C, 'prefix test')
    budget = C//(threshold*(STEP*U)**11)
    require(budget//15637224960 == 6765 and budget//609851773440 == 173,
            'small multipliers')
    require(W//l == 51509183352080992 and W//z == 164570221024258694
            and W//z < min(U, 35500000000**2) and U//l == 135, 'remaining primes')
    require((STEP*signed_orders()*z*U*l)**1000 > 2**412484, 'period')


def verify():
    check_sizes()
    cases = list(lists())
    require(len(cases) == 635 and {a for a, u, t in cases} == {13}, 'case count')
    with gzip.open(CERT) as stream:
        records = json.load(stream)
    require(len(records) == len(cases), 'record count')
    moduli = [verify_one(case, record) for case, record in zip(cases, records)]
    dimensions = Counter((row[5], len(row[6])) for row in records)
    require(dimensions == {(2, 37): 34, (3, 50): 533, (4, 61): 68} and
            max(moduli) == 73, 'certificate summary')
    print('Certificates by exponent and dimension', dimensions)
    print(len(cases), 'lists excluded, greatest test prime', max(moduli))
    return cases


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--regenerate', type=int, help='zero-based index for a fresh vector')
    parser.add_argument('--flatter', default='flatter')
    args = parser.parse_args()
    cases = verify()
    if args.regenerate is not None:
        require(0 <= args.regenerate < len(cases), 'case index')
        case = cases[args.regenerate]
        record = propose(case, args.flatter)
        print('Regenerated certificate verified modulo', verify_one(case, record))
