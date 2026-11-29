"""Check the least prime divisor bound for the degree-1229 cofactor.

The default audit verifies the stored products, interval geometry, derived
base, and integer bounds. Add --replay to recompute the new products using
GMP-ECM 7.0.5. The first four windows need about 3.2 GiB each and the wider windows need
about 6.5 GiB each. The initial
order bounds have their own full replay in check_1229_semismooth.py.
"""
import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from math import gcd
from pathlib import Path

from check_1229_semismooth import (
    ARCHIVE, COFACTOR, MAX_INDEX, STEP, check_archive, check_window_numbers,
    effective_interval, later_base, product_digest, run_window,
)
from check_degree_1229 import KNOWN


DATA = Path(__file__).resolve().parents[1] / 'data/degree-1229-small-factor-floor.json'
# The earlier cofactor-shape certificate excludes prime orders through 10^15.
EDGES = tuple(k * 10**14 for k in (10, 27, 44, 61, 78, 300, 530, 760, 990, 1240))
CHECKPOINT_WINDOWS = 4
# End, maximum number of factors, minimum number below 2^73 at that maximum,
# minimum binary order exponents for all irreducibles and for the four-test survivors.
CLAIMS = {
    4: (7_982_688_651_255_528, 14, 9, 335, 350),
    9: (124_724_492_279_140_068, 13, 2, 339, 354),
}


def check_windows(windows, base):
    if len(windows) not in CLAIMS:
        raise ValueError('incomplete set of continuation windows')
    end = EDGES[0]
    for lower, upper, row in zip(EDGES, EDGES[1:], windows):
        if row['requested'] != [lower, upper] or int(row['base']) != base:
            raise ValueError('incorrect window bounds or base')
        products = list(map(int, row['products']))
        if (not products or len(products) != row['count'] or
                product_digest(products) != row['sha256']):
            raise ValueError('missing or altered stage-two products')
        actual = effective_interval(row['wheel'], row['length'], row['first_size'],
                                    row['count'], row['start'])
        if actual != tuple(row['effective']) or actual[0] > end + 1:
            raise ValueError('invalid effective interval or gap between windows')
        check_window_numbers(base, lower, upper, *actual, row['wheel'], products)
        end = max(end, actual[1])
    return end


def replay_window(args, base, i):
    memory = 6500 if i < 4 else 12500
    return run_window(args, f'floor-{i+1}', EDGES[i], EDGES[i+1], base, memory)


def verify_archive(*, archive=DATA, checkpoint=False, replay=False, ecm="ecm", workers=1, transcripts=None):
    """Audit the local least-prime-factor floor and return its strict lower bound."""
    prior = json.loads(ARCHIVE.read_text())
    check_archive(prior)
    for label in ('middle', 'high'):
        row = prior['windows'][label]
        if later_base(row['requested'][0]) != int(row['base']):
            raise ArithmeticError(f'incorrect initial {label} base')
    if prior['windows']['high']['requested'][1] != EDGES[0]:
        raise ArithmeticError('the initial certificate does not reach the continuation')
    record = json.loads(archive.read_text())
    if int(record['cofactor']) != COFACTOR:
        raise ValueError('incorrect degree-1229 cofactor')
    base = later_base(EDGES[0])
    if MAX_INDEX // (EDGES[0]+1) != 3842 or gcd(base-1, COFACTOR) != 1:
        raise ArithmeticError('the derived base fails the prime-order reduction')
    archived = record['windows']
    if checkpoint:
        if len(archived) < CHECKPOINT_WINDOWS:
            raise ValueError('incomplete four-window checkpoint')
        selected = archived[:CHECKPOINT_WINDOWS]
    else:
        if len(archived) != len(EDGES)-1:
            raise ValueError('incorrect archive size')
        selected = archived
    end = check_windows(selected, base)
    if replay:
        if transcripts:
            transcripts.mkdir(parents=True, exist_ok=True)
        options = argparse.Namespace(ecm=ecm, transcripts=transcripts, maxmem=None)
        with ThreadPoolExecutor(workers) as pool:
            rows = list(pool.map(partial(replay_window, options, base), range(len(selected))))
        if rows != selected:
            raise ArithmeticError('replayed stage-two products or geometry differ from the archive')
    expected_end, maximum, small, all_bits, survivor_bits = CLAIMS[len(selected)]
    floor = 1 + STEP*end
    if end != expected_end or floor != int(record['floors'][str(len(selected))]) or floor >= 2**73:
        raise ArithmeticError('incorrect factor floor')
    if not (floor+1)**maximum <= COFACTOR < (floor+1)**(maximum+1):
        raise ArithmeticError('incorrect upper bound on the number of prime factors')
    if ((KNOWN//46703*floor).bit_length()-1, (KNOWN*floor).bit_length()-1) != (all_bits, survivor_bits):
        raise ArithmeticError('incorrect minimum root orders')
    large = maximum-small
    if not (floor+1)**small * (2**73+1)**large <= COFACTOR < (floor+1)**(small-1) * (2**73+1)**(large+1):
        raise ArithmeticError('incorrect number of factors below 2^73 at maximal multiplicity')
    if len(selected) == CHECKPOINT_WINDOWS:
        if (not 2**64 < floor or MAX_INDEX//(end+1) != 481 or
                not (1+9*STEP*(end+1))**14 <= COFACTOR < (1+10*STEP*(end+1))**14):
            raise ArithmeticError('incorrect checkpoint threshold or coefficient bounds')
    elif (not 2**68 < floor or MAX_INDEX//(end+1) != 30 or
          not (1+21*STEP*(end+1))**13 <= COFACTOR < (1+22*STEP*(end+1))**13):
        raise ArithmeticError('incorrect full threshold or coefficient bounds')
    count = sum(len(row['products']) for row in selected)
    print(f'{len(selected)} windows and {count} coprime products verified. Every prime p | C exceeds {floor}.')
    print(f'For p <= 2^73, p=1+2458*t*q with q prime > {end} and t <= {MAX_INDEX//(end+1)}.')
    print(f'C has at most {maximum} prime factors with multiplicity. At this maximum at least {small} are below 2^73.')
    print(f'The minimum order exceeds 2^{all_bits} across all irreducibles and 2^{survivor_bits} across the four-test survivors.')
    return floor


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checkpoint', action='store_true', help='verify just the first four windows')
    parser.add_argument('--replay', action='store_true', help='recompute the selected stage-two products')
    parser.add_argument('--archive', type=Path, default=DATA)
    parser.add_argument('--ecm', default='ecm')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--transcripts', type=Path)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers must be positive')
    verify_archive(**vars(args))


if __name__ == '__main__':
    main()
