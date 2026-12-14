"""Check the degree-1229 divisor bounds and completed P-1 windows.

Use --replay for all six large windows. Each concurrent GMP-ECM 7.0.5
process needs about 6.5 GiB. Earlier intervals have separate replays.
"""
import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from math import gcd, lcm, prod
from pathlib import Path

from check_1229_both_sides import require
from check_1229_floor_70 import DATA as PARTIAL, EDGES, END, FLOOR, PREVIOUS
from check_1229_multiplier_classes import DATA as EXTRA
from check_1229_neighbors_75 import DATA as NEIGHBORS, minus
from check_1229_selective_floor import check_full
from check_1229_semismooth import (
    B1, COFACTOR, H, MAX_INDEX, STEP, Y, later_base, maximal_power, prime_interval, run_window,
)
from check_degree_1229 import KNOWN

DATA = PARTIAL.with_name('degree-1229-stripped.json')


def complete(args):
    minus(json.loads(NEIGHBORS.read_text())['window'], argparse.Namespace(minus=False))
    old = json.loads(PARTIAL.read_text())
    extra = json.loads(EXTRA.read_text())
    base = later_base(10**15)
    end = PREVIOUS
    record = json.loads(DATA.read_text())
    windows = []
    for i, (row, previous, additional) in enumerate(zip(
            record, old['windows'], extra, strict=True)):
        selected = previous['selected'] + additional['selected']
        missing = [j for j, r in previous['excluded'] if r == 3]
        entries = sorted(selected + [[j, v] for j, v in zip(missing, row['missing'], strict=True)])
        require(len(missing) == 44 and [j for j, v in entries] == list(range(1, 89)),
                'inconsistent previous receipts')
        full = dict(zip(('wheel', 'length', 'first_size', 'count', 'start'),
                        previous['parameters'], strict=True))
        full.update(base=str(base), effective=previous['effective'], requested=previous['requested'],
                    sha256=row['sha256'], products=[str(v) for j, v in entries])
        end = check_full(full, base, *EDGES[i:i+2], end)
        windows.append(full)
    require(end+1 >= old['final']['effective'][0] and old['final']['effective'][1] == END,
            'last window does not connect')
    if args.replay:
        def replay(i):
            row = run_window(args, f'full{i}', *EDGES[i:i+2], base, 12500)
            require(row == windows[i], 'completed window differs')
        with ThreadPoolExecutor(args.workers) as pool:
            list(pool.map(replay, range(6)))
    print('Verified 528 products in the six completed windows.')


def consequences():
    limits = [10**14, 4*10**14, 4120699807673212]
    divisors = [MAX_INDEX//(a+1) for a in (B1, 10**14, 10**15)]
    residuals = [END//(a+1) for a in limits]
    require(divisors == [2955727, 38424, 3842] and residuals == [4998, 1249, 121],
            'wrong exponent cuts')

    def power(r, cut):
        return maximal_power(r, cut) if r <= cut else 1

    factors = [min(power(r, a)//power(r, b) for a, b in zip(divisors, residuals))
               for r in prime_interval(2, divisors[-1])]
    g = prod(factors)
    require(g.bit_length() == 859 and g % lcm(*range(1, 62)) == 0,
            'wrong common exponent')
    require(END < (10**7+1)**3 and END < (Y+1)**2 and END < (10**7+1)*B1
            and H > 4998 and MAX_INDEX > 3842*4998, 'two-prime reduction')
    require(gcd(KNOWN, COFACTOR) == 1 and KNOWN < 2**349 and
            (FLOOR+1)**2 > 1+STEP*END*lcm(*range(1, 49)) > 2**75,
            'composite divisor bound')
    for bits, cap, count in zip(range(71, 76), (1, 3, 7, 15, 30),
                                (1, 2, 5, 11, 22), strict=True):
        require((2**bits-1)//STEP//(END+1) == cap, 'wrong cap')
        possible = [t for t in range(1, cap+1) if t % 4 != 2]
        require(len(possible) == count, 'wrong multiplier count')
        print(f'At {bits} bits, {count} multipliers through {cap}.')
    for h, minimum in [(24, 7), (120, 9), (480, 10)]:
        bound = 1+STEP*h*(END+1)
        require(g % h == 0 and gcd(STEP//2, h) == 1
                and bound < 2**100
                and (FLOOR+1)**(minimum-1)*bound**(14-minimum) > COFACTOR,
                'wrong class bound')
        print(f'At least {minimum} below {bound} if Omega(C)=13, all outside 1 mod {2*h}.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--ecm', default='ecm')
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('positive worker count required')
    complete(args)
    consequences()
