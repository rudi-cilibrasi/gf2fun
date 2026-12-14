"""Verify degree-1229 order and cubing bounds, including marked groups.

Use --replay to regenerate both prefixes
with GMP-ECM 7.0.5. The default checks all 98 archived products.
"""
import argparse
import gzip
import json
from math import gcd
from pathlib import Path

from check_1229_order_358749 import (
    C, CERT as PREVIOUS, DATA, KNOWN, STEP, U, V as PREVIOUS_V, check_row,
    insert, later_base, replay, require, signed_orders,
)

CERT = DATA/'degree-1229-order-358795.json.gz'
V = 2394814522122730926
J = 5886454095377672616109


def windows(args):
    with gzip.open(PREVIOUS) as stream:
        old = json.load(stream)['windows']
    with gzip.open(CERT) as stream:
        record = json.load(stream)
    base = later_base(10**15)
    require(check_row(43, old[-1], base)[1] == PREVIOUS_V, 'earlier prefix')
    require(len(record['windows']) == 2, 'missing interval')
    end = PREVIOUS_V
    archive = dict(enumerate(record['windows'], 44))
    for i, row in archive.items():
        lo, hi = check_row(i, row, base)
        require(lo <= end+1 and hi > end, 'gap in prefix coverage')
        end = hi
        if args.replay:
            replay(i, args=args, base=base, archive=archive)
    require(end == V < 3*U and J == 1+STEP*V < 2**75, 'prime bound')
    require((KNOWN*J)**1000 > 2**358795, 'order bound')
    for b, k in ((73, 10), (74, 12), (75, 13), (76, 13)):
        require((J+1)**(k-1)*2**(b*(14-k)) > C, 'multiplicity bound')
    print('Prime divisors above', J, 'and survivor orders above 2^358.795')


def groups():
    largest = C//(J+1)**12
    cap = (largest-1)//STEP//(U+1)
    require(largest == 30848839080348602408671 < 2**75 and cap == 15, 'largest factor')
    require(largest < 292303250881593716244481 < 502212296816697928581121,
            'exceptional root comparison')
    bound = KNOWN*(J+1)**2
    require(bound**1000 > 46703**1000 * 2**415602 and bound > 2**431,
            'conditional order bounds')
    require((J+1)**14 > C and V**8 < U**9, 'group count inequalities')
    options = {}
    for r in range(1, 60):
        if gcd(r, 60) != 1:
            continue
        lower = U if r % 15 in (8, 11, 13, 14) else V
        subsets = {(0, 1): 1}
        for t in range(1, cap+1):
            p = 1+STEP*r*t
            if p % 8 not in (1, 7) or gcd(p, 15) != 1:
                continue
            x = 1+STEP*t*lower
            require(x >= J, 'unexpected small multiplier')
            for (k, v), w in list(subsets.items()):
                if k < 13 and w*x*J**(12-k) < C:
                    insert(subsets, (k+1, v*p % 120), w*x)
        for (k, v), w in subsets.items():
            if k:
                insert(options, (k, v, lower), w)
    require(len(options) == 31, 'single-group states')
    # State: total prime count, product mod 120, number of marked
    # groups using V, number of primes in marked groups, marked groups.
    states = {(0, 1, 0, 0, 0): 1}
    for _ in range(13):
        nxt = states.copy()
        for (k, v, lower), w in options.items():
            for (n, r, b, m, h), z in states.items():
                if n+k <= 13 and w*z*J**(13-n-k) < C:
                    insert(nxt, (n+k, r*v % 120, b, m, h), z*w)
                    insert(nxt, (n+k, r*v % 120, b+(lower == V), m+k, h+1), z*w)
        states = nxt
    require(len(states) == 22390, 'combined states')
    a = signed_orders()
    for count, expected, exponent in (
            (1, (1, 0), 308), (4, (2, 0), 368), (6, (3, 0), 427), (7, (4, 0), 487),
            (9, (5, 0), 546), (10, (6, 0), 605), (11, (7, 0), 665),
            (12, (8, 0), 724), (13, (9, 0), 784)):
        value, h, b = min((U**(h-b)*V**b, h, b) for n, r, b, m, h in states
                          if n == 13 and r == C % 120 and m >= count)
        require((h, b) == expected and STEP*a*value > 2**exponent, 'marked group bound')
        print('Order contains at least', count, 'cofactor primes, period above 2^'+str(exponent))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--replay', action='store_true')
    parser.set_defaults(maxmem=None, transcripts=None)
    windows(parser.parse_args())
    groups()
