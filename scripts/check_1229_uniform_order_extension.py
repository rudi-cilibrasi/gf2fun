"""Audit the degree-1229 projected-order intervals and check the new consequences.

Build check_1229_order_interval_relations.cpp with NTL and OpenMP. Pass
--backend PATH to recompute the eleven new scans and their endpoint controls.
--also-previous repeats the original 22 scans as well. Each new scan uses
a 2 GiB Bloom filter. The default checks coverage and stored counts only.
"""
import argparse
import csv
from collections import Counter
from math import comb
from pathlib import Path

from check_factor_base import polynomial
from period_coordinate import mask_of
from check_1229_uniform_order import (
    DATA, FIELDS, KNOWN, N, TABLE, WHEEL, collision, controls, jobs, require,
    run, width,
)
from check_1229_primitive_runs import PREVIOUS, SURVIVORS, images, loss, sumset

EXTENSION = DATA/'degree-1229-uniform-order-extension.csv'
BABY_BITS, GIANT_BITS = 28, 33
END = PREVIOUS+(width(BABY_BITS) << GIANT_BITS)
D = 1+2*N*END
MINIMUM = KNOWN//46703*D


def records(path):
    with path.open(newline='') as source:
        reader = csv.DictReader(source)
        require(reader.fieldnames == list(FIELDS), 'unexpected order columns')
        for row in reader:
            require(None not in row, 'extra data in row')
            yield tuple(int(row[k]) for k in FIELDS)


def audit(backend=None, also_previous=False):
    collision()
    covered = {}
    for (taps, offset, b, j), row in zip(jobs(), records(TABLE), strict=True):
        require(row[:-2] == (*taps, offset, b, j) and covered.get(taps, 0) == offset,
                'gap in previous intervals')
        require(0 < row[-2] <= 1 << j and row[-1] == int(taps[0] == 339 and offset == 0),
                'wrong previous fingerprint counts')
        if also_previous:
            require(run(backend, taps, offset, b, j) == row[-2:], 'old scan mismatch')
        covered[taps] = offset+(width(b) << j)
    require(len(covered) == 11 and set(covered.values()) == {PREVIOUS}, 'wrong old coverage')
    require(PREVIOUS % WHEEL == width(BABY_BITS) % WHEEL == 0, 'wrong stride')
    positives = 0
    for taps, row in zip(covered, records(EXTENSION), strict=True):
        require(row[:-2] == (*taps, PREVIOUS, BABY_BITS, GIANT_BITS), 'wrong interval')
        require(0 < row[-2] <= 1 << GIANT_BITS and row[-1] == 0,
                'unexpected fingerprint result')
        positives += row[-2]
        if backend:
            controls(backend, taps)
            got = run(backend, taps, PREVIOUS, BABY_BITS, GIANT_BITS)
            require(got == row[-2:], 'extension scan mismatch')
            print(taps, got, flush=True)
    require(positives == 7671898, 'wrong Bloom positive count')
    require(END == 16760415977723658240 and D > 2**75, 'wrong projected bound')
    require(KNOWN % 46703 == 0 and SURVIVORS > MINIMUM > 2**346, 'wrong root bound')
    print(f'11 new intervals, {positives} positives, projected order >= {D}')


def support_counts():
    # Check the support formula independently by factoring the actual
    # linearized polynomials and comparing valuations before cancellation.
    factors = {}
    for f in range(1, 128):
        linearized = polynomial(sum(1 << (1 << j) for j in range(7) if f & (1 << j)))
        factors[f] = {mask_of(p): e for p, e in linearized.factor()[1]}
    counts = Counter()
    for f in range(1, 128):
        for g in range(1, f):
            if not ((f | g) & 1):
                continue
            a, b = factors[f], factors[g]
            roots = sum(p.bit_length()-1 for p in a.keys() | b.keys()
                        if a.get(p) != b.get(p))
            counts[roots] += 1
    require(sum(counts.values()) == comb(127, 2)-comb(63, 2)
            and min(counts) == 1 and max(counts) == 126, 'wrong quotient census')
    return counts


def consequences():
    images(MINIMUM, 6, 12, 687)
    counts = support_counts()
    for m, k, bits in [(MINIMUM, 10, 687), (SURVIVORS, 14, 709)]:
        size = sumset(m, 6)
        require(all(pow(2, i, N) != 1 for i in range(1, k)), 'possible splitting-field overlap')
        bad = sum(c*loss(m, size, t) for t, c in counts.items())
        # Each w in U_6 already occurs as w^2/w, and all other sums
        # follow from the ones with coefficient of T equal to one.
        bad += sum((1 << (i-1))*loss(m, size, 1 << i) for i in range(6, k))
        require((1-bad)*size > 2**bits, 'quotient count too small')
        print(f'6048 quotient tests together with dimension {k}, count > 2^{bits}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', type=Path)
    parser.add_argument('--also-previous', action='store_true')
    args = parser.parse_args()
    if args.also_previous and not args.backend:
        parser.error('--also-previous needs --backend')
    audit(args.backend, args.also_previous)
    consequences()
