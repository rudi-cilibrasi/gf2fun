"""Audit six selective GMP-ECM 7.0.5 windows above the previous nine.

Pass --replay to recompute the new prefixes (6.5 GiB per concurrent window).
For earlier windows see check_1229_small_factor_floor.py --replay.
"""
import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path

from check_1229_selective_floor import check_partial, replay
from check_1229_semismooth import COFACTOR, STEP, later_base
from check_1229_small_factor_floor import verify_archive
from check_degree_1229 import KNOWN

DATA = Path(__file__).resolve().parents[1]/'data'/'degree-1229-floor-69.json'
EDGES = tuple((124+25*i)*10**15 for i in range(7))
END = 274_724_490_443_556_468
FLOOR = 675_272_797_510_261_798_345


def audit(record):
    previous = verify_archive()
    base = later_base(10**15)
    end = (previous-1)//STEP
    if int(record['cofactor']) != COFACTOR or len(record['windows']) != 6:
        raise ValueError('incorrect modulus or number of intervals')
    for i, row in enumerate(record['windows']):
        low, high = check_partial(row, base, *EDGES[i:i+2])
        if low > end+1 or high <= end:
            raise ValueError('gap or redundant interval')
        if (len(row['selected']) != 30 or row['selected'][-1][0] != 40 or
                len(row['excluded']) != 30 or any(p != 3 for j, p in row['excluded'])):
            raise ValueError('incorrect residue exclusion')
        end = high
    # For q odd and t=2, p is 5 mod 8, impossible for odd order of 2.
    if (end != END or (1+STEP*2) % 8 != 5 or STEP*4 % 8 or
            1+STEP*end != FLOOR or FLOOR >= 1+3*(previous-1)):
        raise ArithmeticError('incorrect t=1 cutoff or competing bound')
    if not (2**69 < FLOOR < 2**73 and 2**355 < KNOWN*FLOOR < 2**356):
        raise ArithmeticError('incorrect order bound')
    print(f'All six partial windows checked. Every prime p dividing C exceeds {FLOOR}.')
    print('Every four-prime survivor has root order above 2^355.')
    return base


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
    if args.replay:
        job = partial(replay, args=args, base=base, archive=record['windows'],
                      full_count=0, edges=EDGES)
        with ThreadPoolExecutor(args.workers) as pool:
            list(pool.map(job, range(6)))
        print('Replayed all six prefixes.')
