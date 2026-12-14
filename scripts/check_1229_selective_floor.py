"""Check the selective 13-factor certificate for the degree-1229 cofactor.

Add --replay to recompute the complete windows and the necessary prefixes
of the remaining GMP-ECM 7.0.5 windows. Each larger window needs 6.5 GiB.
"""
import argparse
import json
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from itertools import product
from math import prod
from pathlib import Path

from check_1229_semismooth import (
    ARCHIVE, COFACTOR, STEP, check_archive, check_window_numbers, effective_interval,
    extract_products, later_base, product_digest, run_window, stage_parameters, wheel_primes,
)
from check_1229_small_factor_floor import DATA as INITIAL, check_windows
from check_degree_1229 import KNOWN


DATA = INITIAL.with_name('degree-1229-selective-floor.json')
EDGES = tuple(k * 10**14 for k in (10, 27, 44, 61, 78, 300, 530, 760, 990, 1240))
FLOOR = 226_198_321_198_506_413_101


def prime_factors(n):
    for p in wheel_primes(n):
        while n % p == 0:
            yield p
            n //= p


def progressions(length, stride):
    """The prime-length summands of the centered progression stride*R_length/2."""
    for p in prime_factors(length):
        terms = [stride*(2*i-p+1) for i in range(p)]
        if any(v % 2 for v in terms):
            raise ArithmeticError('nonintegral centered progression')
        yield [v//2 for v in terms]
        stride *= p


def evaluation_sets(wheel, count):
    """Rebuild the prime-power CRT sets and the stable extraction in sets_long.c."""
    groups = []
    for r in wheel_primes(wheel):
        stride = wheel//r
        while stride % r == 0:
            groups.extend(progressions(r, stride))
            stride //= r
        if r % 4 == 3:
            groups.extend(progressions(2, (r+1)//2 * stride))
            groups.extend(progressions((r-1)//2, stride))
        else:
            groups.extend(progressions(r-1, 2*stride))
    # Each nonzero component belongs to a single CRT prime power. Its local
    # sumset must contain every unit class and no nonunit class.
    for r in wheel_primes(wheel):
        power = r
        while wheel % (power*r) == 0:
            power *= r
        local = {0}
        for group in groups:
            if any(v % power for v in group):
                if any(v % (wheel//power) for v in group):
                    raise ArithmeticError('a CRT component couples two prime powers')
                local = {(a+b) % power for a in local for b in group}
        if local != {a for a in range(power) if a % r}:
            raise ArithmeticError('a local CRT component does not cover its units')
    first, second = [], []
    remaining = count
    for group in sorted(groups, key=len):
        if remaining % len(group) == 0:
            second.append(group)
            remaining //= len(group)
        else:
            first.append(group)
    shifts = sorted(map(sum, product(*second)))
    if remaining != 1 or len(set(shifts)) != count:
        raise ArithmeticError('invalid evaluation-set extraction')
    return first, shifts


def classify(wheel, first_size, count):
    first, shifts = evaluation_sets(wheel, count)
    if prod(map(len, first)) != first_size:
        raise ArithmeticError('wrong cardinality for the first set')
    # For an excluded block the indicated prime divides 1+2458*q for all its q.
    excluded = {}
    for r in wheel_primes(wheel):
        residues = {0}
        for group in first:
            residues = {(a+b) % r for a in residues for b in group}
        for j, shift in enumerate(shifts, 1):
            if all((1+2*STEP*(shift-a)) % r == 0 for a in residues):
                excluded.setdefault(j, r)
    return shifts, excluded


def from_prefix(output, base, lower, upper):
    wheel, length, first_size, count, start = stage_parameters(output)
    lo, hi = effective_interval(wheel, length, first_size, count, start)
    if (not re.search(r'^GMP-ECM 7\.0\.5 .*\[P-1\]$', output, re.MULTILINE) or
            f'\nInput number is {COFACTOR} ' not in output or f'\nx={base}\n' not in output or
            f'\nUsing B1=1, B2={lo}-{hi}, polynomial x^1, x0={base}\n' not in output):
        raise ValueError('wrong native parameters or stage-one residue')
    shifts, excluded = classify(wheel, first_size, count)
    selected = []
    parts = re.split(r'^Multi-point evaluation (\d+) of (\d+):$', output, flags=re.MULTILINE)
    for pos in range(1, len(parts), 3):
        j, n = map(int, parts[pos:pos+2])
        if j != (pos+2)//3 or n != count:
            raise ValueError('incorrect order of native evaluation blocks')
        values = extract_products(parts[pos+2])
        if not values and pos+3 == len(parts):
            break
        if len(values) != 1:
            raise ValueError('missing or ambiguous native product')
        if j not in excluded:
            selected.append([j, str(values[0])])
    row = {'requested': [lower, upper], 'parameters': [wheel, length, first_size, count, start],
           'effective': [lo, hi], 'shifts': shifts, 'excluded': [list(t) for t in sorted(excluded.items())],
           'selected': selected, 'sha256': product_digest(int(v) for _, v in selected)}
    check_partial(row, base, lower, upper)
    return row


def check_partial(row, base, lower, upper):
    wheel, length, first_size, count, start = row['parameters']
    shifts, excluded = classify(wheel, first_size, count)
    bounds = effective_interval(wheel, length, first_size, count, start)
    if (row['requested'] != [lower, upper] or row['effective'] != list(bounds) or
            row['shifts'] != shifts or row['excluded'] != [list(t) for t in sorted(excluded.items())]):
        raise ValueError('incorrect CRT decomposition, interval, or excluded blocks')
    indices = [j for j, _ in row['selected']]
    if indices != [j for j in range(1, count+1) if j not in excluded]:
        raise ValueError('missing or misindexed selected products')
    numbers = [int(v) for _, v in row['selected']]
    if product_digest(numbers) != row['sha256']:
        raise ValueError('altered selected product residues')
    check_window_numbers(base, lower, upper, *bounds, wheel, numbers)
    return bounds


def check_full(row, base, lower, upper, previous_end):
    if (int(row['base']) != base or row['requested'] != [lower, upper] or
            row['effective'][0] > previous_end+1):
        raise ValueError('incorrect full-window continuation')
    numbers = list(map(int, row['products']))
    bounds = effective_interval(*(row[k] for k in ('wheel', 'length', 'first_size', 'count', 'start')))
    if (list(bounds) != row['effective'] or len(numbers) != row['count'] or
            product_digest(numbers) != row['sha256']):
        raise ValueError('incorrect full-window products or geometry')
    check_window_numbers(base, lower, upper, *bounds, row['wheel'], numbers)
    return bounds[1]


def replay(i, *, args, base, archive, full_count, edges=EDGES):
    lo, hi = edges[i:i+2]
    if i < full_count:
        row = run_window(args, f'selective-{i+1}', lo, hi, base, 6500 if i < 4 else 12500)
    else:
        command = [args.ecm, '-v', '-v', '-pm1', '-x0', str(base), '-maxmem', '12500', '1', f'{lo}-{hi}']
        last = archive[i]['selected'][-1][0]
        lines = []
        seen = 0
        with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, env={**os.environ, 'OMP_NUM_THREADS': '1'}) as process:
            process.stdin.write(f'{COFACTOR}\n')
            process.stdin.close()
            try:
                for line in process.stdout:
                    lines.append(line)
                    if line.startswith('Product of R[i] = '):
                        seen += 1
                        if seen == last:
                            break
            finally:
                if process.poll() is None:
                    process.terminate()
        row = from_prefix(''.join(lines), base, lo, hi)
    if row != archive[i]:
        raise ArithmeticError(f'replayed window {i+1} disagrees with its receipt')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--five-window', action='store_true', help='use only five full windows and four partial windows')
    parser.add_argument('--archive', type=Path, default=DATA)
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--ecm', default='ecm')
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers must be positive')
    args.maxmem = args.transcripts = None
    prior = json.loads(ARCHIVE.read_text())
    check_archive(prior)
    for label in ('middle', 'high'):
        r = prior['windows'][label]
        if later_base(r['requested'][0]) != int(r['base']):
            raise ArithmeticError('incorrect initial prime-order base')
    base = later_base(EDGES[0])
    record = json.loads(args.archive.read_text())
    first = json.loads(INITIAL.read_text())['windows'][:4]
    end = check_windows(first, base)
    fifth = record['full_window']
    if int(record['cofactor']) != COFACTOR:
        raise ValueError('incorrect degree-1229 cofactor')
    full = end = check_full(fifth, base, *EDGES[4:6], end)
    partial_rows = record['partial_windows']
    if len(partial_rows) != 4:
        raise ValueError('missing partial windows')
    for i, row in enumerate(partial_rows, 5):
        low, high = check_partial(row, base, *EDGES[i:i+2])
        if low > end+1:
            raise ArithmeticError('gap in the selective intervals')
        end = max(end, high)
    floor = 1+STEP*min(end, 3*full)
    if (floor != FLOOR or int(record['floor']) != floor or not 2**67 < floor < 2**73 or
            not (floor+1)**13 <= COFACTOR < (floor+1)**14 or
            ((KNOWN//46703*floor).bit_length()-1, (KNOWN*floor).bit_length()-1) != (338, 354)):
        raise ArithmeticError('incorrect selective floor or consequences')
    archive = [*first, fifth, *partial_rows]
    full_count, all_bits = 5, 338
    if not args.five_window and 'sixth_window' in record:
        sixth = record['sixth_window']
        full = check_full(sixth, base, *EDGES[5:7], full)
        if any(sixth['products'][j-1] != value for j, value in partial_rows[0]['selected']):
            raise ArithmeticError('sixth-window products differ between receipts')
        floor = 1+STEP*min(end, 3*full)
        if (floor != int(record['six_window_floor']) or floor != 306_572_802_022_126_287_145 or
                floor <= 2**68 or floor != 1+STEP*end or
                ((KNOWN//46703*floor).bit_length()-1, (KNOWN*floor).bit_length()-1) != (339, 354)):
            raise ArithmeticError('incorrect six-window selective floor')
        archive[5] = sixth
        full_count, all_bits = 6, 339
    if args.replay:
        worker = partial(replay, args=args, base=base, archive=archive, full_count=full_count)
        with ThreadPoolExecutor(args.workers) as pool:
            list(pool.map(worker, range(len(archive))))
    print(f'All primes dividing C exceed {floor}. At most 13 prime factors count with multiplicity.')
    print(f'{full_count} full windows. Selected product counts {[len(r["selected"]) for r in archive[full_count:]]}.')
    print(f'Minimum orders exceed 2^{all_bits} across all irreducibles and 2^354 across the four-test survivors.')


if __name__ == '__main__':
    main()
