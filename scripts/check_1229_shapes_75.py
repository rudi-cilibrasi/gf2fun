"""Check the factorization constraints on (p-1)/2458 through p = 2^75.

--bases repeats the twelve interval exponents. --replay also recomputes
the fourteen new P-1 searches with GMP-ECM 7.0.5. For the initial low
base and earlier products use check_1229_semismooth.py and the replays
referenced by check_1229_both_sides.py.
"""
import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from math import isqrt, lcm
from pathlib import Path

import gmpy2

from check_1229_both_sides import require
from check_1229_neighbor_cover import BOUND, audit as check_signs
from check_1229_selective_floor import check_full
from check_1229_semismooth import (
    ARCHIVE, B1, BLOCK, COFACTOR, MAX_INDEX, STEP, Y, balanced_product,
    later_base, maximal_power, prime_interval, run_window,
)

DATA = Path(__file__).resolve().parents[1]/'data'/'degree-1229-shapes-75.json'
J = (2**75-1)//STEP
H2 = int(gmpy2.iroot(J, 3)[0])
Y2 = isqrt(J)
PARTS = 12
EDGES = [Y+(Y2-Y)*i//PARTS for i in range(PARTS+1)]
BIG = (Y+1, J//(Y+1), 100)
STAGES = [(H2+1, 4*B1, 450), (4*B1, 4*10**14, 2100)]


def pair_base(i):
    z = gmpy2.powmod(3, 6*STEP, COFACTOR)
    for lo in range(EDGES[i]+1, EDGES[i+1]+1, BLOCK):
        hi = min(lo+BLOCK-1, EDGES[i+1])
        z = gmpy2.powmod(z, balanced_product(prime_interval(lo, hi)), COFACTOR)
    return int(z)


def augmented_base(initial):
    units = balanced_product(maximal_power(p, J) for p in prime_interval(2, H2))
    return int(gmpy2.powmod(initial, units, COFACTOR))


def audit(record, args):
    end = check_signs()
    windows = json.loads(ARCHIVE.read_text())['windows']
    require(int(record['cofactor']) == COFACTOR and record['edges'] == EDGES
            and len(record['pairs']) == PARTS and len(record['stages']) == 2,
            'wrong inputs')
    require(J//(Y+1)**2 == 3 and H2**3 <= J < (H2+1)**3
            and Y2**2 <= J < (Y2+1)**2 and H2 < Y < Y2,
            'wrong block bounds')
    if args.bases or args.replay:
        with ProcessPoolExecutor(args.workers) as pool:
            bases = list(pool.map(pair_base, range(PARTS)))
    else:
        bases = [int(row['base']) for row in record['pairs']]
    require(len(set(bases)) == PARTS, 'duplicate interval residues')
    jobs = []
    for i, (row, x) in enumerate(zip(record['pairs'], bases, strict=True)):
        jobs.append((f'pair{i}', row, x, BIG, 5))
    first = augmented_base(int(windows['low']['base']))
    for i, x in enumerate((first, later_base(B1))):
        jobs.append((f'stage{i}', record['stages'][i], x, STAGES[i], (4, 16)[i]))
    for label, row, x, (lo, hi, memory), count in jobs:
        check_full(row, x, lo, hi, lo-1)
        require(row['count'] == count, 'wrong product count')
        if args.replay:
            require(run_window(args, label, lo, hi, x, memory) == row,
                    'P-1 replay differs from stored products')
    require(J//(4*B1+1) == MAX_INDEX//(B1+1) == 2955727
            and J//(4*10**14+1) == MAX_INDEX//(10**14+1) == 38424,
            'complement exceeds the next exponent')
    high = windows['high']['effective'][1]
    require(windows['high']['effective'][0] <= 4*10**14
            and high == 1066786155735732 and high**2 > J,
            'wrong upper interval')
    limit = MAX_INDEX//(10**15+1)
    common = lcm(*range(1, limit+1))
    require(limit == 3842 and J//(high+1) == 14407 and J//(end+1) == 55,
            'wrong multiplier bounds')
    large = [t for t in range(1, J//(high+1)+1) if common % t and t % 4 != 2]
    require(len(large) == 1291 and min(large) == 3847 and max(large) == 14407
            and [t for t in large if t % 24 == 0] == [12288],
            'unexpected exceptional multipliers')
    require([t for t in range(1, 56) if t % 24 == 0] == [24, 48]
            and STEP % 8 == 2 and STEP % 48 == 10, 'wrong congruence conditions')
    require(J//(BOUND+1) == 12124 and 1+STEP*12288*(BOUND+1) > 2**75,
            'Lucas bound does not eliminate 12288')
    classes = []
    for a in (1, 7, 17, 23, 25, 31, 41, 47):
        cap = J//((high if a == 23 else BOUND)+1)
        def hits(t):
            return any((1+STEP*t*q) % 48 == a for q in range(1, 24, 2) if q % 3)
        small = [t for t in range(1, 56) if hits(t)]
        extra = [t for t in large if t <= cap and hits(t)]
        classes.append((len(small), len(extra), max(extra, default=0)))
    require(classes == [(2, 0, 0), (9, 26, 12081), (4, 2, 8192), (19, 1171, 14407),
                        (2, 0, 0), (9, 26, 12081), (5, 0, 0), (19, 933, 12119)],
            'class table mismatch')
    print(f'80 new products checked. For p <= 2^75, q > {high}.')
    print(f'If t divides lcm(1,...,{limit}), then q > {end} and t <= 55.')
    print('Only t = 24 or 48 can give p = 1 mod 48.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bases', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', default='ecm')
    parser.add_argument('--workers', type=int, default=1)
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('workers must be positive')
    audit(json.loads(DATA.read_text()), args)
