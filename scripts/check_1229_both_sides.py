"""Verify the fifteen P-1 intervals and the P+1 restrictions on small primes.

Use --replay to regenerate the six P-1 continuations with GMP-ECM 7.0.5.
The first nine intervals and P+1 windows have separate replay switches.
"""
import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from check_1229_plus_cover import verify_plus
from check_1229_floor_69 import DATA as PARTIAL, EDGES, END, FLOOR
from check_1229_selective_floor import check_full
from check_1229_semismooth import COFACTOR, STEP, later_base, run_window
from check_1229_small_factor_floor import verify_archive

DATA = Path(__file__).resolve().parents[1]/'data'/'degree-1229-both-sides.json'


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def check_minus(args):
    end = (verify_archive()-1)//STEP
    base = later_base(10**15)
    record = json.loads(DATA.read_text())
    partial = json.loads(PARTIAL.read_text())
    windows = record['windows']
    require(int(record['cofactor']) == COFACTOR and len(windows) == 6, 'wrong inputs')
    for i, (row, old) in enumerate(zip(windows, partial['windows'], strict=True)):
        end = check_full(row, base, *EDGES[i:i+2], end)
        params = [row[k] for k in ('wheel', 'length', 'first_size', 'count', 'start')]
        require(row['count'] == 60 and params == old['parameters'] and
                all(row['products'][j-1] == v for j, v in old['selected']),
                'mismatch with the selective receipt')
    require(end == END and 1+STEP*end == FLOOR, 'wrong endpoint')
    if args.replay:
        def replay(i):
            row = run_window(args, f'extension-{i+1}', *EDGES[i:i+2], base, 12500)
            require(row == windows[i], 'replay mismatch')
        with ThreadPoolExecutor(args.workers) as pool:
            list(pool.map(replay, range(len(windows))))
    return end


def consequences(end, bound):
    scale = STEP*(end+1)
    limit = 2**73
    require((limit-1)//scale == 13 and STEP % 8 == 2, 'wrong t bound')
    possible = [t for t in range(1, 14)
                if any((1+STEP*t*r) % 8 in (1, 7) for r in (1, 3, 5, 7))]
    require(possible == [1, 3, 4, 5, 7, 8, 9, 11, 12, 13] and
            all(STEP*t % 48 for t in possible), 'wrong residue restriction')
    require((10**8+1)**3 > limit+1, 'possible third large prime on the plus side')
    require((limit+1)//(bound+1) == 7_450_450 and
            (limit+1)//(10**8+1)**2 == 944_473, 'wrong even multiplier limits')
    for t in possible:
        for q in range(1, 24, 2):
            p = 1+STEP*t*q
            if q % 3 and p % 3 and p % 8 in (1, 7):
                require((p % 8 == 7) == bool(t % 2) and
                        (p % 3 == 2) == bool(t % 3), 'wrong divisibility of v')
    require((1+scale)*(limit+1)**12 > COFACTOR, 'failed second-prime bound')
    pairs = [(t, u) for t in possible for u in possible
             if (1+scale*t)*(1+scale*max(t,u))**12 <= COFACTOR]
    require(pairs == [(t, u) for t in possible[:7] for u in possible[:7+(t == 1)]],
            'wrong first two coefficients')
    print('Possible t through 2^73:', possible)
    print('At most', len(pairs), 'ordered pairs for the two least factors if Omega(C)=13.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', default='ecm')
    parser.add_argument('--workers', type=int, default=1)
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('specify a positive worker count')
    end = check_minus(args)
    plus_args = argparse.Namespace(replay=False)
    _, bound = verify_plus(plus_args)
    require(bound == 1_267_672_796_495_470, 'wrong plus-side threshold')
    consequences(end, bound)
    print(f'For every p dividing C through 2^73, q > {end} and R(p+1) > {bound}.')
