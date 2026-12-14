"""Check the lcm bound on the degree-1229 cubing period.

--bases recomputes 102 prime products in exponents, --replay also
regenerates all new GMP-ECM 7.0.5 products. Use --extra alone to repeat
just the eleven shorter windows starting from the archived residues.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import partial
import json
from math import gcd, isqrt

from check_1229_both_sides import require
from check_1229_cube_period import END, signed_orders, window
from check_1229_large_orders import DATA as OLD, H, LIMIT, U, WIDTH, check_block
from check_1229_selective_floor import check_full
from check_1229_semismooth import ARCHIVE, COFACTOR, STEP, run_window

DATA = ARCHIVE.with_name('degree-1229-common-period.json')


def verify(args):
    a = signed_orders()
    window(a, argparse.Namespace(replay=False))
    z = int(json.loads(ARCHIVE.read_text())['windows']['linear']['base'])
    y = pow(z, a, COFACTOR)
    require(gcd(pow(y, COFACTOR-1, COFACTOR)-1, COFACTOR) == 1, 'common order')
    data = json.loads(DATA.read_text())
    rows, extra = data['blocks'], data['extra']
    require(H == 10**7 and H**3 > LIMIT and
            (isqrt(LIMIT)-H+WIDTH-1)//WIDTH == len(rows) == 102,
            'bad partition')
    # Raising to A commutes with each interval's exponent.
    for original, current in zip(json.loads(OLD.read_text()), rows, strict=True):
        require(pow(int(original['base']), a, COFACTOR) == int(current['base']),
                'inconsistent interval powers')
    check = partial(check_block, args=args, z=y)
    if args.workers == 1:
        count = sum(map(check, enumerate(rows)))
    else:
        with ProcessPoolExecutor(args.workers) as pool:
            count = sum(pool.map(check, enumerate(rows)))
    require(count == 217, 'wrong product count')
    cap = END**2//LIMIT
    require(cap == 659906798 < H+len(extra)*WIDTH <= min(isqrt(LIMIT), 10**9)
            and len(extra) == 11 and cap < H**2 and H**5 > END**2
            and END**2 < H**3*(H+WIDTH), 'quotient bounds')
    for i, row in enumerate(extra):
        base = pow(int(rows[i]['base']), COFACTOR-1, COFACTOR)
        check_full(row, base, H, 10**9, H)
        require(row['count'] == 3, 'wrong auxiliary window size')
        if args.replay or args.extra:
            got = run_window(args, f'extra{i}', H, 10**9, base, 100)
            require(got == row, f'auxiliary replay mismatch at {i}')
    require(STEP*a*END**2 > 2**343 and STEP*a*END*U > 2**355 and
            (2**76-1)//STEP < LIMIT, 'period bound')
    print('Verified 217 block products, 33 auxiliary products and both period bounds.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bases', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--extra', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--ecm', default='ecm')
    parser.set_defaults(maxmem=None, transcripts=None)
    verify(parser.parse_args())
