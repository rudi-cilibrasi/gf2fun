"""Check the survivor order and cubing period bounds in degree 1229.

Use --replay to regenerate the new window products with GMP-ECM 7.0.5.
"""
import argparse
import gzip
import json
from math import isqrt, lcm, prod
from pathlib import Path

import gmpy2

from check_1229_order_358376 import SHAPE, evaluation_sets
from check_1229_order_358904 import CERT as PREVIOUS, check_row, replay, V as PREVIOUS_V
from check_1229_staged_return import U
from check_1229_cubing_100 import (
    B, BLOCK, CERT as OLD, CUT, EARLIER, END, H, PRIOR, RECORD, WIDTH, audit,
    balanced_product, check_full, prime_interval, run_window, wheel_primes,
)
from check_1229_order_358840 import (
    C, DATA, KNOWN, STEP, later_base, require, signed_orders,
)
from check_1229_shapes_76 import QFACTORS

CERT = DATA/'degree-1229-order-358966.json.gz'
V = 2696414525121795696
J = 6627786902749373820769


def windows(args):
    with gzip.open(PREVIOUS) as stream:
        old = json.load(stream)[-1]
    with gzip.open(CERT) as stream:
        rows = json.load(stream)['prefixes']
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
    require(check_row(50, old, base)[1] == PREVIOUS_V, 'previous endpoint')
    require(len(rows) == 3, 'missing prefix')
    end = PREVIOUS_V
    archive = dict(enumerate(rows, 51))
    for i, row in archive.items():
        lo, hi = check_row(i, row, base)
        require(lo <= end+1 and hi > end, 'gap in coverage')
        end = hi
        print('Prefix', i, lo, hi)
        if args.replay:
            replay(i, args=args, base=base, archive=archive)
    require(end == V < 3*U and J == 1+STEP*V < 2**74, 'prime bound')
    require((KNOWN*J)**1000 > 2**358966 and J**14 > C, 'survivor bound')
    require(C//(J+1)**12 == 7431244083891082579601 < 2**73, 'largest prime')
    require(3*U > V and (1+3*STEP*U)**7*J**6 > C, 'at most five threes')


BOUND = 13_400_000_000
MID = 81*10**14


def earlier():
    rows = json.loads(PRIOR.read_text())['blocks']
    with gzip.open(OLD) as stream:
        previous = json.load(stream)['windows']
    rows[:27] = previous[:27]
    rows.extend(previous[27:])
    with gzip.open(RECORD) as stream:
        recent = json.load(stream)
    require(len(rows) == 144, 'old intervals')
    for i, row in enumerate(rows):
        lo = H+1+i*WIDTH if i < 102 else isqrt(EARLIER)+1+(i-102)*WIDTH
        yield lo, recent.get(f'o{i}', row)
    for i, lo in enumerate(range(B+1, CUT+1, WIDTH)):
        yield lo, recent[f'b{i}']


def composite(args):
    y = audit(argparse.Namespace(bases=False, replay=False))
    with gzip.open(CERT) as stream:
        records = json.load(stream)['blocks']

    def check(label, base, high):
        row = records.pop(label)
        check_full(row, base, H, high, H)
        require(max(wheel_primes(row['wheel'])) < H, 'wheel too large')
        if args.replay:
            require(run_window(args, label, H, high, base, 240) == row, 'block replay')
        return row['count']

    total = 0
    changed = 0
    for i, (lo, row) in enumerate(earlier()):
        high = BOUND**2//lo
        if row['effective'][1] < high:
            total += check(f'o{i}', int(row['base']), high)
            changed += 1
    require(changed == 64 and len(records) == 43, 'extension count')
    for i, lo in enumerate(range(CUT+1, BOUND+1, WIDTH)):
        hi = min(BOUND, lo+WIDTH-1)
        label = f'b{i}'
        z = int(records[label]['base'])
        if args.bases or args.replay:
            u = y
            for x in range(lo, hi+1, BLOCK):
                e = balanced_product(prime_interval(x, min(x+BLOCK-1, hi)))
                u = int(gmpy2.powmod(u, e, C))
            require(u == z, 'new prime product')
        total += check(label, z, max(40*10**9, BOUND**2//lo))
    require(not records and BOUND**2 < H**3, 'composite bound')
    print('Additional block products', total)


def periods():
    a = signed_orders()
    small = 16*3*5*7*19*227*1987
    require(a == small*prod(QFACTORS), 'known orders')
    s = STEP*a
    large = STEP*min(QFACTORS)*END
    require((1+STEP*BOUND**2)**12 > C and 1+STEP*BOUND**2 < large,
            'least prime cutoff')
    require(BOUND**2//END == 152687 < 307395 and BOUND**2//MID == 22167,
            'least prime multipliers')
    for floor, cap, limit in ((END, 777, 307395), (MID, 112, 3842)):
        value = small*lcm(*range(1, cap+1))
        require(U//floor == cap and max(cap, 1987) < limit, 'small multiplier')
        for p in range(2, max(cap, 1987)+1):
            if gmpy2.is_prime(p):
                require(p**gmpy2.remove(value, p)[1] <= limit, 'prime power')
    require(END > 307395 and U < BOUND**2 and (H+1)**41 > C//STEP, 'stripping')
    require((s*U*END)**1000 > 2**358831 and s*U*MID > 2**361, 'period pair')
    require(s*U**5*V**8 > 2**1037 and s*C < J*STEP**12*2**984, 'period gap')
    print('Prime divisors above', J, 'and survivor orders above 2^358.966')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--bases', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    windows(args)
    composite(args)
    periods()
