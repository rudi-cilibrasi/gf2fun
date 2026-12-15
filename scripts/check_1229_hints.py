"""Degree 1229: deterministic splitting inputs and complete recovery inputs.

Use --split for a list of primes, --multiple for a positive integer
covering the complete recovery input, and --time with --multiple
for a covered divisor. --replay repeats the GMP-ECM interval.
"""
import argparse
import gzip
import json
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
from random import Random

import gmpy2

from check_1229_arbitrary_return import (
    BITS, C, GROUP, J, N, STEP, U, crt, exact_order, field, prime, recover,
    require, show_blocks, strip, PRIMES,
)
from check_1229_joint_orders import (
    CERT as PREVIOUS, DATA, H as LOWER, Q as PRIOR_LIMIT, check_full,
    run_window, wheel_primes,
)
from check_1229_progression import search

CERT = DATA/'degree-1229-hints.json'
H = 2**27
CUT = 2**16
LIMIT = 2**BITS
SPLIT = 2**42
FIRST = (14, 9, 6, 5, 3, 3, 2, 2, 1, 1, 1)
WHOLE = (16, 20, 21, 21, 21, 21, 20, 19, 19, 18, 14)
COVERED = (13, 16, 15, 13, 11, 9, 7, 6, 4, 2, 0)


def verify_window(args):
    with gzip.open(PREVIOUS) as stream:
        z = int(json.load(stream)['two']['base'])
    row = json.loads(CERT.read_text())
    end = check_full(row, z, LOWER, SPLIT, LOWER)
    require(end >= SPLIT and row['count'] == 3 and max(wheel_primes(row['wheel'])) < LOWER,
            'order window')
    require(gcd(z-1, C) == 1 and LOWER**2 > SPLIT, 'initial and composite orders')
    if args.replay:
        require(run_window(args, 'twice42', LOWER, SPLIT, z, 900) == row, 'replay')
    return z


def expense(k, base):
    return J if k == 0 else max(J, base*min(H**(k+1), LIMIT**k))


@lru_cache(maxsize=None)
def minimum(count, total, cap, base):
    """Least cost of a nonincreasing tail with a prescribed sum."""
    if total == 0:
        return J**count
    if total > count*cap:
        return C+1
    return min(expense(k, base)*minimum(count-1, total-k, k, base)
               for k in range((total+count-1)//count, min(total, cap)+1))


def bounds():
    require(STEP == 2458 and N == 1229 and J**13 > C, 'factor count')
    require(PRIOR_LIMIT == 670000000 and LOWER == 10**7 and LOWER**41 > C,
            'projected prime powers')
    require(LOWER**2 > PRIOR_LIMIT and H < CUT**2 and CUT**29 > 2**460, 'powers')
    require(C < (STEP*2**460)**2 and J > STEP*U, 'retained factors')
    for i, k in enumerate(FIRST, 2):
        require((STEP*min(PRIOR_LIMIT**(k+2), SPLIT**(k+1)))**i > C, 'first split')
    for base, bits, table in [(STEP, 748, WHOLE), (STEP*U, 495, COVERED)]:
        for i, count in enumerate(table, 2):
            total = count+1
            least = min(expense(k, base)**2*minimum(i-2, total-k, k, base)
                        for k in range(1, total+1))
            require(least > C, 'retained count')
            require(C**(i-1) < (base**(i-1)*2**bits)**i, 'integer length')
    print('Bounds for factor counts 2 through 12 checked')


def split(n, z, primes, bits=42, power=40):
    """Test prime prefixes, then search for the least positive residual order."""
    require(gcd(z-1, n) == gcd(z, n) == 1, 'base')
    for q in primes:
        require(prime(q), 'expected a prime')
        z = pow(z, q**power, n)
        d = gcd(z-1, n)
        if d > 1:
            require(d < n, 'orders share a prime')
            return d
    # Use successive blocks to bound storage. All local orders are odd.
    k = min(bits-1, 37)
    for j in range(1 << (bits-1-k)):
        t = search(n, z, 1+(j << (k+1)), 2, k)
        if t is not None:
            d = gcd(pow(z, t, n)-1, n)
            require(1 < d < n, 'common least order')
            return d
    return None


@lru_cache(maxsize=None)
def supplement():
    # One copy of each prime through H, then all needed higher powers through CUT.
    v = gmpy2.primorial(H)
    for j in range(2, 461):
        end = min(CUT, int(gmpy2.iroot(2**460, j)[0]))
        v *= gmpy2.primorial(end)
    return strip(v)


def solve(n, multiple, time=1, root=2, draw=None, remaining=None):
    require(multiple > 0 and time > 0, 'positive input')
    if n == 1:
        return []
    e = supplement()*gmpy2.mpz(strip(multiple))**29*strip(time)
    kwargs = {} if draw is None else {'draw': draw}
    return recover(n, e, root=root, remaining=remaining, **kwargs)


def controls():
    # Local orders 77, 91, 17, with repeated factors in the modulus.
    ps = [463, 547, 103]
    def element(p, order):
        return next(pow(i, (p-1)//order, p) for i in range(2, p)
                    if all(pow(i, (p-1)//r, p) != 1 for r in (7, 11, 13, 17)
                           if order % r == 0))
    z = crt(ps, [element(p, t) for p, t in zip(ps, (77, 91, 17))])
    n = ps[0]**2*ps[1]*ps[2]
    require(split(n, z, [7], 4) % ps[0] == 0, 'remaining order 11')
    require(split(n, z, [7, 13, 11, 17], 4) == ps[1], 'prefix split')
    require(split(n, z, [7, 17], 4) == ps[2], 'single prime split')
    require(split(n, z, [19], 4) is None, 'missing prime')
    print('Prefix, residual and negative tests passed')


def large_control():
    a, b = 274877907761, 40002463
    ps = [1+STEP*a**2, 1+STEP*b**3]
    require(all(map(prime, [a, b, *ps])), 'planted primes')
    roots = [next(pow(x, (p-1)//N, p) for x in range(2, 100)
                  if pow(x, (p-1)//N, p) != 1) for p in ps]
    factors = solve(prod(ps), a*b*19, root=crt(ps, roots), draw=Random(19).randrange)
    require(factors == sorted(ps), 'padded input')
    print('Full exponent and planted primes checked')


def run(args):
    bounds()
    controls()
    z = verify_window(args)
    if args.large:
        large_control()
    if args.split:
        factor = split(C, z, args.split)
        if factor is None:
            print('No hit from this list')
        else:
            require(1 < factor < C and C % factor == 0, 'proper divisor')
            print('Verified divisor', factor)
    if args.multiple is None:
        return
    n, time = C, 1
    if args.time is not None:
        time = args.time
        require(time > 0, 'positive time')
        exponent = pow(3, time, GROUP)
        n = gcd(C, exponent-1)
        if args.taps:
            x, f = field(args.taps)
            require(x.pow_mod(exponent, f) == x, 'not a return')
    blocks = []
    factors = solve(n, args.multiple, time, remaining=blocks)
    if factors is None:
        show_blocks(blocks)
        return
    require(prod(factors) == n and all(map(prime, factors)), 'factor check')
    print('Verified primes', factors)
    if args.taps:
        order = exact_order(x, f, list(PRIMES)+factors)
        print('Exact order', order, 'primitive', order == GROUP)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--split', type=int, nargs='+')
    mode.add_argument('--multiple', type=int)
    parser.add_argument('--time', type=int)
    parser.add_argument('--taps', type=int, nargs=3)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--large', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.set_defaults(transcripts=None, maxmem=None)
    args = parser.parse_args()
    if args.taps and args.time is None or args.time is not None and args.multiple is None:
        parser.error('--taps requires --time and --time requires --multiple')
    run(args)
