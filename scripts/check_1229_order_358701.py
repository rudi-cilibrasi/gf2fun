"""Verify degree-1229 order and cubing bounds, including marked groups.

Use --replay to regenerate both complete windows and both prefixes
with GMP-ECM 7.0.5. The default checks all 274 archived products.
"""
import argparse
import gzip
import json
from math import gcd
from pathlib import Path

from check_1229_cubing_103 import (
    C, FULL, OLD, STEP, KNOWN, U as PREVIOUS_U, check_full, insert, run_window, signed_orders,
)
from check_1229_order_358652 import (
    CERT as PREVIOUS, DATA, V as PREVIOUS_V, check_row, later_base, replay, require,
)

CERT = DATA/'degree-1229-order-358701.json.gz'
U = 801414524366033796
V = 2244014522742580806
J = 5515787696901263621149


def windows(args):
    with gzip.open(OLD) as stream:
        earlier = json.load(stream)['windows']
    with gzip.open(PREVIOUS) as stream:
        old = json.load(stream)['windows']
    with gzip.open(CERT) as stream:
        record = json.load(stream)
    base = later_base(10**15)
    require(check_row(39, old[-1], base)[1] == PREVIOUS_V, 'earlier prefix')
    require(len(record['complete']) == len(record['windows']) == 2, 'missing interval')
    end = PREVIOUS_U
    for i, row in enumerate(record['complete'], 6):
        lo, hi = FULL[i:i+2]
        end = check_full(row, base, lo, hi, end)
        require(row['count'] == 88 and row['effective'] == earlier[i]['effective'] and
                all(row['products'][j-1] == v for j, v in earlier[i]['selected']),
                'inconsistent continuation')
        if args.replay:
            require(run_window(args, f'full{i}', lo, hi, base, 12500) == row, 'window replay')
    require(end == U, 'uniform endpoint')
    end = PREVIOUS_V
    archive = dict(enumerate(record['windows'], 40))
    for i, row in archive.items():
        lo, hi = check_row(i, row, base)
        require(lo <= end+1 and hi > end, 'gap in prefix coverage')
        end = hi
        if args.replay:
            replay(i, args=args, base=base, archive=archive)
    require(end == V < 3*U and J == 1+STEP*V < 2**75, 'prime bound')
    require((KNOWN*J)**1000 > 2**358701, 'order bound')
    for b, k in ((73, 9), (74, 11), (75, 12), (76, 13)):
        require((J+1)**(k-1)*2**(b*(14-k)) > C, 'multiplicity bound')
    print('Prime divisors above', J, 'and survivor orders above 2^358.701')


def groups():
    largest = C//(J+1)**12
    cap = (largest-1)//STEP//(U+1)
    require(largest == 67327650996005797231146 < 2**76 and cap == 34, 'largest factor')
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
    require(len(options) == 50, 'single-group states')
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
    require(len(states) == 24131, 'combined states')
    a = signed_orders()
    for count, expected, exponent in (
            (1, (1, 0), 308), (4, (2, 0), 368), (6, (3, 0), 427), (7, (4, 0), 487),
            (9, (5, 0), 546), (11, (6, 0), 605), (12, (7, 1), 666), (13, (8, 2), 727)):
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
