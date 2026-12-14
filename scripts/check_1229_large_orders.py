"""Verify the dichotomy for orders modulo every prime dividing C.

Use --bases to regenerate the 102 starting residues. Use --replay
to regenerate both starting residues and GMP-ECM 7.0.5 products.
"""
import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from math import gcd, isqrt

import gmpy2

from check_1229_both_sides import require
from check_1229_cube_period import END, signed_orders, window
from check_1229_floor_70 import END as U
from check_1229_selective_floor import check_full
from check_1229_semismooth import (
    ARCHIVE, BLOCK, COFACTOR, STEP, UNIVERSAL_LIMIT as H,
    balanced_product, prime_interval, run_window,
)

DATA = ARCHIVE.with_name('degree-1229-large-orders.json')
LIMIT = 2**65
WIDTH = 60_000_000


def check_block(item, *, args, z):
    i, row = item
    lo = H+1+i*WIDTH
    hi = min(lo+WIDTH-1, isqrt(LIMIT))
    upper = max(40*10**9, LIMIT//lo)
    base = int(row['base'])
    if args.bases or args.replay:
        for x in range(lo, hi+1, BLOCK):
            exponent = balanced_product(prime_interval(x, min(x+BLOCK-1, hi)))
            z = int(gmpy2.powmod(z, exponent, COFACTOR))
        require(z == base, f'base mismatch at {i}')
    check_full(row, base, H, upper, H)
    if args.replay:
        got = run_window(args, f'block{i}', H, upper, base, 240)
        require(got == row, f'window mismatch at {i}')
    return row['count']


def check_orders(args):
    a = signed_orders()
    window(a, args)
    z = int(json.loads(ARCHIVE.read_text())['windows']['linear']['base'])
    y = pow(z, a, COFACTOR)
    require(gcd(pow(y, COFACTOR-1, COFACTOR)-1, COFACTOR) == 1,
            'possible common order')
    rows = json.loads(DATA.read_text())
    require(H == 10**7 and H**3 > LIMIT and H*END > LIMIT and
            (isqrt(LIMIT)-H+WIDTH-1)//WIDTH == len(rows) == 102,
            'incorrect block partition')
    check = partial(check_block, args=args, z=z)
    if args.workers == 1:
        count = sum(map(check, enumerate(rows)))
    else:
        with ProcessPoolExecutor(args.workers) as pool:
            count = sum(pool.map(check, enumerate(rows)))
    require(count == 217, 'wrong product count')
    require(2**75 < STEP*LIMIT+1 and COFACTOR < 2**(75*13)
            and U == 499830699913303522, 'small factor cutoff')
    for bound, bits in [(H, 319), (END, 343), (U, 355)]:
        require(STEP*a*END*bound > 2**bits, 'period bound')
    print(len(rows), 'intervals,', count, 'unit products, period bounds verified')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bases', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--ecm', default='ecm')
    parser.set_defaults(maxmem=None, transcripts=None)
    check_orders(parser.parse_args())
