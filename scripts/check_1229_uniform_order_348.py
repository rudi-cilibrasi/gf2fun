"""Check the fourth rectangular scan, sumset growth and primitive covers.

The default checks coverage and counts. With --backend PATH to the compiled
check_1229_order_interval_relations.cpp, replay all eleven new searches
(4 GiB filter each) and the endpoint controls. Use --also-previous for
the earlier 33 rectangles.
"""
import argparse
from fractions import Fraction
from math import isqrt
from pathlib import Path

from check_1229_floor_70 import FLOOR
from check_1229_primitive_runs import FIELD, floor_root, sumset
from check_1229_uniform_order import (
    DATA, GROUP, KNOWN, N, PRIMES, RESIDUES, WHEEL, controls, model_inputs,
    require, run, width,
)
from check_1229_uniform_order_extension import END as START, audit, records

TABLE = DATA/'degree-1229-uniform-order-348.csv'
B, J = 29, 34
END = START+(width(B) << J)
D = 1+2*N*END
P, Q, R, S = PRIMES
M = KNOWN//Q*D


def intervals(backend, previous):
    audit(backend if previous else None, previous)
    require(START % WHEEL == width(B) % WHEEL == 0 and
            width(B)//WHEEL*RESIDUES == 536739840, 'wrong wheel')
    total = equal = 0
    for (taps, mask), row in zip(model_inputs('exceptions'), records(TABLE), strict=True):
        require(row[:-2] == (*taps, START, B, J) and PRIMES[mask-1] in (P, Q),
                'wrong projected interval')
        require(0 <= row[-1] <= row[-2] <= 2**J, 'inconsistent counts')
        total += row[-2]
        equal += row[-1]
        if backend:
            controls(backend, taps)
            got = run(backend, taps, START, B, J)
            require(got == row[-2:], 'replay mismatch')
            print(taps, got, flush=True)
    print('New Bloom positives and equal fingerprints:', total, equal)
    require((total, equal) == (15340788, 5), 'wrong totals')
    require(END == 67839778957452902400 and D > 2**77 and
            KNOWN*FLOOR > M > 2**348, 'wrong order bound')


def grow(size, m, j):
    t = 4*j+2
    return floor_root(size**t*m*GROUP//(GROUP+(size-1)*(m-1)), t)


def basis(m, indices, target):
    six = sumset(m, 6)
    sizes = {5: sumset(m, 5), 6: six, 7: grow(six, m, 6)}
    product = 1
    for j in indices:
        v = sizes[j]
        product *= v*m*GROUP//(GROUP+(v-1)*(m-1))
    require(len(indices) == 4 and sum(4*j+2 for j in indices) == target,
            'wrong number of summands')
    require(product*m*m > FIELD**4, 'nonconstant Fourier contribution too large')
    print(f'Every element is a sum of {target} powers.')


def consequences():
    basis(M, [7]*4, 120)
    basis(KNOWN*FLOOR, [5, 6, 6, 6], 100)
    size = grow(sumset(M, 6), M, 6)
    require(size > 2**709, 'seven-power sumset')
    error = Fraction(92, 10**9)
    require((Fraction(2*FIELD, M*M)+3*(isqrt(FIELD)+1))/size < error**4,
            'character mean')
    d = 785535015
    lost = Fraction(1, size)+13*(Fraction(d, FLOOR)+(isqrt(d)+1)*error)
    require(lost < Fraction(34, 1000), 'inactive large primes')
    orbit = Fraction(2*N, Q)-(isqrt(2*N)+1)*error
    require(orbit-lost > Fraction(18, 1000), 'missing prime orbit')
    keep = 1-Fraction(2**40*d, FLOOR)
    known = (1-Fraction(d, R))*(1-Fraction(d, S))
    require(keep > 0 and known > 0 and M < KNOWN//Q*FLOOR**2, 'CRT factors')
    for active, lower in [(1, size), (13, sumset(KNOWN//Q*FLOOR**2, 6))]:
        # For the second case |7H| >= |6H| by a fixed translation.
        count = lower*Fraction(18, 1000)/Q*known*keep**active
        print('Guaranteed starts exceed 2^', int(count).bit_length()-1)
        require(count > 2**686, 'insufficient starts')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', type=Path)
    parser.add_argument('--also-previous', action='store_true')
    args = parser.parse_args()
    if args.also_previous and not args.backend:
        parser.error('--also-previous needs --backend')
    intervals(args.backend, args.also_previous)
    consequences()
