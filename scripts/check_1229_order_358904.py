"""Check the order bound and multiplier restrictions in degree 1229.

Use --replay to regenerate all 147 products with GMP-ECM 7.0.5.
"""
import argparse
import gzip
import json
from math import gcd, lcm, prod
from pathlib import Path

from check_1229_order_358376 import SHAPE, evaluation_sets
from check_1229_order_358801 import CERT as PREVIOUS, check_row, replay
from check_1229_order_358840 import (
    C, DATA, KNOWN, STEP, U, V as PREVIOUS_V, later_base, require, signed_orders,
)
from check_1229_shapes_76 import QFACTORS

CERT = DATA/'degree-1229-order-358904.json.gz'
V = 2583314525586683106
J = 6349787103892067074549


def windows(args):
    with gzip.open(PREVIOUS) as stream:
        old = json.load(stream)['windows'][-1]
    with gzip.open(CERT) as stream:
        rows = json.load(stream)
    base = later_base(10**15)
    require(base == pow(3, STEP*lcm(*range(1, 3843)), C), 'stage-one base')
    wheel, _, size, count = SHAPE
    first, shifts = evaluation_sets(wheel, count)
    residues = {0}
    for group in first:
        residues = {(a+b) % 15 for a in residues for b in group}
    require(wheel % 15 == 0 and len(shifts) == count and prod(map(len, first)) == size,
            'wheel shape')
    require({2*(s-a) % 15 for s in shifts[49:] for a in residues} == {8, 11, 13, 14},
            'untested residues')
    require(check_row(47, old, base)[1] == PREVIOUS_V, 'previous endpoint')
    require(len(rows) == 3, 'missing prefix')
    end = PREVIOUS_V
    archive = dict(enumerate(rows, 48))
    for i, row in archive.items():
        lo, hi = check_row(i, row, base)
        require(lo <= end+1 and hi > end, 'gap in coverage')
        end = hi
        print('Prefix', i, lo, hi)
        if args.replay:
            replay(i, args=args, base=base, archive=archive)
    require(end == V < 3*U and J == 1+STEP*V < 2**74, 'prime bound')
    require((KNOWN*J)**1000 > 2**358904 and J**14 > C, 'survivor bound')
    require(J**11*2**146 > C, 'at most one factor above 2^73')


def shapes():
    largest = C//(J+1)**12
    require(largest == 12427220103601927489761 < 2**74, 'largest prime')
    require((largest-1)//STEP//(U+1) == 5 and C % 120 == 7, 'cap and residue')
    require(2*(J-1) > largest, 'all q for t >= 3 must be <= V')
    classes = set()
    for r in range(60):
        if gcd(r, 60) != 1:
            continue
        for t in range(1, 6):
            if t > 1 and r % 15 not in (8, 11, 13, 14):
                continue
            p = 1+STEP*t*r
            if p % 8 in (1, 7) and gcd(p, 15) == 1:
                classes.add((t, r, p % 120))
    require(classes == {(1, 7, 47), (1, 19, 23), (1, 31, 119),
                        (3, 13, 103), (3, 29, 7), (3, 53, 103),
                        (4, 13, 17), (4, 43, 17),
                        (5, 11, 71), (5, 23, 71), (5, 59, 71)}, 'residue table')
    x, y, z = (1+STEP*t*U for t in (3, 4, 5))
    require(J < x < y < z and min(y**4*J**9, z**2*J**11, y*y*z*J**10,
                                     y*y*x**5*J**6) > C, 'multiplicities')
    require(KNOWN*J**11 > 2**1083, 'equal-period order bound')
    require(largest < 6*STEP*U and 6**13 < U and 6*U < J, 'count by size')
    require(U**2 > 3**8 and V < 3*U, 'singletons only')
    # The 2-adic valuation of ord_p(3) is 3 for multiplier four
    # and at most 1 otherwise. For t = 4 the residue is 17 mod 24,
    # so 3 is a quadratic nonresidue.
    for t, r, s in classes:
        if t == 4:
            require(s % 24 == 17 and (STEP*t*r) % 16 == 8, 'high valuation')
        else:
            require(s % 4 == 3, 'low valuation')
    print('Prime bound', J, 'largest in thirteen-factor case', largest)


def periods():
    a = signed_orders()
    require(1+STEP*12*U < 2**76 and 12**13 < U and 12*U < J, 'larger range')
    require(all(f < U or f > 12*U for f in QFACTORS), 'larger coprimality range')
    for r in (1, 5, 7, 11):
        seen = set()
        for t in range(1, 12):
            p = 1+STEP*t*r
            if p % 8 not in (1, 7) or p % 3 == 0:
                continue
            if t % 2:
                part = int(t % 3 == 0)
                require(p % 12 == (7 if part else 11), 'odd multiplier')
            else:
                part = 2
                require(t in (4, 8) and p % 12 == 5, 'even multiplier')
            require(part not in seen, 'shared q in one part')
            seen.add(part)
    require(a == prod(QFACTORS)*16*3*5*7*19*227*1987 and a % lcm(1, 3, 4, 5) == 0,
            'known period factors')
    require(all(f < U or f > V*6 for f in QFACTORS) and U > 1987 and
            6*V*STEP > 2**74, 'coprimality with q')
    for k, exponent in enumerate((308, 308, 368, 368, 427, 489, 550, 611,
                                  672, 733, 794, 856, 917), 1):
        h = max((k+1)//2, k-2)
        b = max(0, k-5)
        require(STEP*a*U**(h-b)*V**b > 2**exponent, 'period bound')
        print('Distinct primes', k, 'period above 2^'+str(exponent))


def model():
    """Exercise the split on auxiliary primes, with no claim that they divide C."""
    from itertools import product
    from flint import fmpz

    s = STEP*signed_orders()
    f = s*lcm(*range(1, 12))
    q = 876814524056824333
    primes = [1+STEP*t*q for t in (3, 4, 7)]
    modulus = prod(primes)**3
    require(all(fmpz(p).is_prime() for p in primes+[q]) and U < q < 12*U and
            gcd(modulus, KNOWN) == 1, 'auxiliary primes')

    def period(m):
        # Order modulo lcm(K, m). The K component already forces s.
        v = s*q*prod(primes)**2
        require(pow(3, v, m) == 1 % m, 'model exponent')
        for p in primes+[q]:
            while v % (s*p) == 0 and pow(3, v//p, m) == 1 % m:
                v //= p
        return v

    def normalized(m):
        v = period(m)
        h = v//gcd(v, f)
        return h//gcd(h, modulus)

    for powers in product(range(4), repeat=3):
        m = prod(p**e for p, e in zip(primes, powers, strict=True))
        v = period(m)
        w = v//(v & -v)
        a = gcd(modulus, (pow(3, w, modulus)-1)**13)
        b = gcd(modulus, (pow(3, 2*w, modulus)-1)**13)
        parts = (a, b//a, modulus//b)
        value = prod(normalized(m//gcd(m, modulus//d)) for d in parts)
        k = sum(e > 0 for e in powers)
        require(value == q**k and U**k <= value < U**(k+1), 'model count')
    print('Checked 64 auxiliary triple-collision examples')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--replay', action='store_true')
    parser.set_defaults(maxmem=None, transcripts=None)
    windows(parser.parse_args())
    shapes()
    periods()
    model()
