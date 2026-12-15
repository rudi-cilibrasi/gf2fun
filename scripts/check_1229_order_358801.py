"""Verify degree-1229 order and cubing bounds, at multiplier three.

Use --replay to regenerate both prefixes
with GMP-ECM 7.0.5. The default checks all 98 archived products.
"""
import argparse
import gzip
import json
from math import gcd
from pathlib import Path

from check_1229_cubing_100 import END, verify
from check_1229_order_358795 import (
    C, CERT as PREVIOUS, DATA, KNOWN, STEP, U, V as PREVIOUS_V, check_row,
    later_base, replay, require, signed_orders,
)

CERT = DATA/'degree-1229-order-358801.json.gz'
V = 2470214521812805986
J = 5909630702675133211705


def windows(args):
    with gzip.open(PREVIOUS) as stream:
        old = json.load(stream)['windows']
    with gzip.open(CERT) as stream:
        record = json.load(stream)
    base = later_base(10**15)
    require(check_row(45, old[-1], base)[1] == PREVIOUS_V, 'earlier prefix')
    require(len(record['windows']) == 2, 'missing interval')
    end = PREVIOUS_V
    archive = dict(enumerate(record['windows'], 46))
    for i, row in archive.items():
        lo, hi = check_row(i, row, base)
        require(lo <= end+1 and hi > end, 'gap in prefix coverage')
        end = hi
        if args.replay:
            replay(i, args=args, base=base, archive=archive)
    require(end == V and 3*U < V < 4*U and J == 1+STEP*3*U, 'threshold')
    require(1+STEP*V == 6071787294615877113589 < 2**76, 'upper end')
    classes = []
    for t in range(1, 4):
        for r in range(1, 60, 2):
            if r % 15 not in (8, 11, 13, 14):
                continue
            p = 1+STEP*t*r
            if p % 8 in (1, 7) and gcd(p, 15) == 1:
                classes.append((t, r, p % 120))
    require(classes == [(3, 13, 103), (3, 29, 7), (3, 53, 103)], 'classes')
    require((KNOWN*J)**1000 > 2**358801 and (J+1)**14 > C, 'order bound')
    bound = (KNOWN*(J+1)**2)**1000
    require(bound > max(2**431124, 46703**1000*2**415613), 'conditional bounds')
    require(END*U > 2**109 and END < U and C > (1+STEP*V)**13, 'multiple bound')
    cap = 1+4*STEP*U
    require(cap == 7879507603566844282273 < 2**76 and 4*U < 3*V, 'injectivity')
    require((J+1)**7*cap**6 > C, 'eight factors')
    a = signed_orders()
    require(STEP*a*U**2 > 2**368 and STEP*a*U**3 > 2**427, 'two and three')
    print('Prime divisors above', J, 'and survivor orders above 2^358.801')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--multiple', type=int, help='test a possible multiple of a small factor label')
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    windows(args)
    if args.multiple is not None:
        s = args.multiple
        require(1 <= s <= END*U, 'multiple out of range')
        y = verify(argparse.Namespace(mixed=False, replay=False))
        g = gcd(pow(y, s, C)-1, C)
        if 1 < g < C:
            print('Proper factor', g)
        else:
            print('No label from the stated prime interval divides this integer.')
