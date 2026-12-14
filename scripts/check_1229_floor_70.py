"""Check 6 selective P-1 windows, one complete window and primitive translates.

Use --replay for the new computations with GMP-ECM 7.0.5. Each large
prefix requires about 6.5 GiB. See check_1229_both_sides.py and its
dependencies for replays of the previous fifteen windows.
"""
import argparse
import json
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from functools import partial
from math import gcd, isqrt
from pathlib import Path

from check_1229_both_sides import check_minus, require
from check_1229_floor_69 import END as PREVIOUS
from check_1229_primitive_runs import FIELD, RECIPROCALS, sumset
from check_1229_selective_floor import check_full, check_partial, replay
from check_1229_semismooth import COFACTOR, STEP, later_base, run_window
from check_degree_1229 import KNOWN

DATA = Path(__file__).resolve().parents[1]/'data'/'degree-1229-floor-70.json'
EDGES = tuple((274+37*i)*10**15 for i in range(7))
LAST = (496710*10**12, 499710*10**12)
END = 499_830_699_913_303_522
FLOOR = 1_228_583_860_386_900_057_077


def audit(record):
    end = check_minus(argparse.Namespace(replay=False))
    base = later_base(10**15)
    require(end == PREVIOUS and int(record['cofactor']) == COFACTOR
            and len(record['windows']) == 6, 'incorrect inputs')
    for i, row in enumerate(record['windows']):
        low, high = check_partial(row, base, *EDGES[i:i+2])
        require(low <= end+1 and high > end, 'gap or redundant interval')
        require(len(row['selected']) == 33 and row['selected'][-1][0] == 49
                and Counter(p for j, p in row['excluded']) == {3:44, 5:11},
                'wrong selective block counts')
        end = high
    require(end == 496714522121776176, 'wrong prefix endpoint')
    end = check_full(record['final'], base, *LAST, end)
    require(end == END and end < 3*PREVIOUS and (1+2*STEP) % 8 == 5
            and 4*STEP % 8 == 0, 'wrong competing bound')
    require(1+STEP*end == FLOOR and 2**70 < FLOOR < 2**73
            and KNOWN*FLOOR > 2**356, 'wrong order bound')
    print(f'All 228 new products checked. Every prime divisor of C exceeds {FLOOR}.')
    for j, k in ((73, 3), (74, 5), (75, 7)):
        require((FLOOR+1)**(k-1)*2**(j*(14-k)) > COFACTOR, 'small factor count')
    require(COFACTOR < (2**102-1)*(FLOOR+1)**12
            and 2**102 < 6*(2**73+1)*10**8
            and COFACTOR < 2**200*(FLOOR+1)**11
            and {COFACTOR*i % 48 for i in (1, 23)} == {31, 41}
            and min(gcd(a+s, 48) for a in (31, 41) for s in (-1, 1)) == 6,
            'two-sided Lucas cutoff')
    return base


def translates():
    m = KNOWN*FLOOR
    size = sumset(m, 5)

    def loss(t):
        moment = (Fraction(2*FIELD, m*m)+(4*t-2)*(isqrt(FIELD)+1)+1)/size
        scale = 10**24
        error = Fraction(1+isqrt(isqrt(int(moment*scale**4))), scale)
        require(error**4 > moment, 'fourth root rounded down')
        return Fraction(t, size)+RECIPROCALS+17*error

    # The previous bound on the sum of reciprocals remains valid.
    bad = loss(1)+loss(2)+2*loss(4)
    require(bad < Fraction(999575, 10**6) and (1-bad)*size > 2**630,
            'insufficient primitive spaces')
    require((1-5*loss(1))*size > 2**638, 'insufficient translates')
    print('Over 2^630 dimension-three inputs and over 2^638 common translates of five offsets.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ecm', default='ecm')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('specify at least one worker')
    record = json.loads(DATA.read_text())
    base = audit(record)
    translates()
    if args.replay:
        job = partial(replay, args=args, base=base, archive=record['windows'],
                      full_count=0, edges=EDGES)
        with ThreadPoolExecutor(args.workers) as pool:
            list(pool.map(job, range(6)))
        args.maxmem = args.transcripts = None
        row = run_window(args, 'last', *LAST, base, 6500)
        require(row == record['final'], 'wrong full-window replay')
