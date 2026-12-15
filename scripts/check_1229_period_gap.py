"""Degree 1229 order bound and forbidden interval for exact cubing periods.

--replay regenerates four 49-product prefixes with GMP-ECM.
--interval-backend takes the compiled direct search for all three roots.
--normalized Q takes the exact period divided by S and lists possible
small orders. Add --taps to test the listed orders on a four-test survivor.
"""
import argparse
import gzip
import json
import subprocess
import sys

from math import gcd, lcm, prod
from pathlib import Path

from check_degree_1229 import check_known_order
from check_1229_bridge import C, DATA, KNOWN, STEP, U, V as PREVIOUS, signed_orders
from check_1229_shapes_76 import QFACTORS
from check_1229_twelve import SHAPE, check_row, evaluation_sets, replay, require
from check_1229_arbitrary_return import field, prime, PRIMES

CERT = DATA/'degree-1229-period-gap.json.gz'
V = 2998014523882095936
J = 1+3*STEP*U
CUT = 1+9*STEP*U
OMITTED = {8, 11, 13, 14}


def multipliers(a):
    return [t for t in (3, 4, 5, 7, 8) if (1+STEP*t*a) % 8 in (1, 7)
            and gcd(1+STEP*t*a, 15) == 1]


def bounds():
    wheel, _, size, count = SHAPE
    first, shifts = evaluation_sets(wheel, count)
    residues = {0}
    for group in first:
        residues = {(a+b) % 15 for a in residues for b in group}
    require(wheel % 15 == 0 and prod(map(len, first)) == size and len(shifts) == count,
            'shape')
    require({2*(s-a) % 15 for s in shifts[49:] for a in residues} == OMITTED
            and all(gcd(1+STEP*q, 15) > 1 for q in OMITTED), 'residues')
    require(3*U < V < 4*U and CUT < min(2**76, J**2), 'cutoffs')
    require(STEP % 8 == 2 and STEP == 2458 and J == 7096206533025397096921,
            'floor')
    require((KNOWN*J)**1000 > 2**359065 and (KNOWN*J**2)**1000 > 2**431652
            and (KNOWN*C)**1000 < 2**430538*J**11000, 'orders')
    table = {a: multipliers(a) for a in range(60) if a % 15 in OMITTED
             and gcd(a, 60) == 1}
    require(table == {11: [5], 13: [3, 4, 7], 23: [5, 8], 29: [3, 8],
                      41: [], 43: [4], 53: [3, 8], 59: [5, 8]}, 'multiplier table')
    A = signed_orders()
    require(A == 16*3*5*7*19*227*1987*prod(QFACTORS) and max(QFACTORS[:2]) < U
            and 9*U < QFACTORS[2] and all(map(prime, QFACTORS)), "large prime factors")
    require(all(A % t == 0 for t in (1, 3, 4, 5, 7, 8)), 'period multiplier')
    S = STEP*A
    require(S == lcm(*(p-1 for p in PRIMES)) and prod(PRIMES) == KNOWN, "exponent")
    require(sum(gcd(a, KNOWN) == 1 for a in range(3, 2**20, 2)) == 524262, "columns")
    require((KNOWN*CUT)**1000 > 2**360650 and (S*3*U)**1000 < 2**310428
            and (S*V)**1000 > 2**310481, 'gap')
    print('Prime floor', J, 'order multiplier cutoff', CUT)


def verify(args):
    base = pow(3, STEP*lcm(*range(1, 3843)), C)
    with gzip.open(CERT) as f:
        rows = dict(enumerate(json.load(f), 58))
    require(len(rows) == 4, 'prefix count')
    end = PREVIOUS
    for i, row in rows.items():
        lo, hi = check_row(i, row, base)
        require(lo <= end+1 <= hi, 'interval overlap')
        end = hi
        if args.replay:
            replay(i, args=args, base=base, archive=rows)
        print(i, lo, hi)
    require(end == V, 'final endpoint')


def direct(backend):
    width = 1021020*((1 << 29)//184320)
    end = 1+STEP*width*(1 << 32)
    require(width == 2973210240 and end > CUT and gcd(C, end) == 1
            and (KNOWN*end)**1000 > 2**361210, 'direct interval')
    for taps in [(1, 2, 627), (1, 3, 740), (1, 26, 873)]:
        check_known_order(field(taps)[1])
        if backend:
            script = Path(__file__).with_name('check_1229_order_interval_relations.py')
            subprocess.run([sys.executable, script, backend, '--baby-bits', '29',
                            '--giant-bits', '32', '--taps', *map(str, taps)], check=True)


def candidates(q):
    if not U < q < 9*U or not prime(q):
        return []
    if q > V:
        ts = [1]
    elif q < 3*U and q % 15 in OMITTED:
        ts = multipliers(q)
    else:
        return []
    return [1+STEP*t*q for t in ts if t*q < 9*U and (1+STEP*t*q) % 8 in (1, 7)
            and gcd(1+STEP*t*q, 15) == 1]


def test(q, taps):
    possible = [p for p in candidates(q) if C % p == 0 and prime(p)]
    print('Possible orders given this exact normalized period', [KNOWN*p for p in possible])
    if taps:
        x, f = field(taps)
        require(x.pow_mod(KNOWN, f) != 1 and all(
            x.pow_mod((KNOWN*C)//p, f) != 1 for p in PRIMES), 'four-test survivor')
        for p in possible:
            if x.pow_mod(KNOWN*p, f) == 1:
                print('Verified order', KNOWN*p)
                return
        print('No match for the supplied period and order range')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--normalized', type=int)
    parser.add_argument('--taps', type=int, nargs=3)
    parser.add_argument('--interval-backend', type=Path)
    args = parser.parse_args()
    if args.taps and args.normalized is None:
        parser.error('--taps requires --normalized')
    bounds()
    verify(args)
    direct(args.interval_backend)
    if args.normalized is not None:
        test(args.normalized, args.taps)
