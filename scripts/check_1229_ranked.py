"""Check the degree-1229 prime bound and recover orders from cubing returns.

--large exercises the final wheel on a planted 217-bit semiprime.
--time takes a positive raw cubing time. Inconclusive partitions are reported.
"""
import argparse
import gzip
import json
from math import gcd, lcm, prod
from pathlib import Path
from random import Random
from secrets import randbelow

import gmpy2

from check_1229_arbitrary_return import (
    DRAWS, GROUP, N, PRIMES, crt, exact_order, field, powers, prime, recover,
)
from check_1229_bridge import (
    C, DATA, E, KNOWN, STEP, U as PREVIOUS, check_full, read, require, run_window,
)
from check_1229_last_pair import second
from check_1229_order_358376 import requested
from check_1229_period_gap import V

CERT = DATA/'degree-1229-ranked.json.gz'
U = 999914523617577786
J = 1+STEP*V
FOUR, PAIR = C//J**8, C//J**10
TOP = 136810418686
WHEEL = 1021020


def verify(args):
    base = pow(3, STEP*lcm(*range(1, 3843)), C)
    with gzip.open(CERT) as f:
        row = json.load(f)
    old = read('order-358376')['windows'][8]
    require(check_full(row, base, *requested(8), PREVIOUS) == U, 'coverage')
    require(row['effective'] == old['effective'] and row['count'] == 88 and
            row['products'][:49] == old['products'], 'prior prefix')
    if args.replay:
        require(run_window(args, 'w8', *requested(8), base, 12500) == row, 'replay')


def bounds():
    require(3*U > V and J == 7369119699702191810689 < 2**73, 'prime floor')
    require(E == 11204252462017780 and U < min(90*E, 19300000000**2), 'local order')
    require((KNOWN*J)**1000 > 2**359119 and (KNOWN*J**2)**1000 > 2**431761
            and (KNOWN*C)**1000 < 2**429939*J**11000, 'orders')
    require(J**13000 > 2**1823*C**1000, 'separation')
    for k, bits, bound in [(5, 16, 55026), (3, 26, 38285683), (2, 37, TOP)]:
        limit = int(gmpy2.iroot(C//J**(12-k), k)[0])//(STEP*U)
        require(limit == bound < 2**bits, 'rank bound')
    require((FOUR.bit_length(), PAIR.bit_length()) == (362, 217), 'caps')
    require(WHEEL == 2*2*3*5*7*11*13*17 and TOP//WHEEL+1 == 133994 and
            2*2*4*6*10*12*16 == 184320, 'last wheel')
    require(DRAWS == 14 and 73*2**128 < N**DRAWS, 'failure bound')


def ranked(n, m, root=2, draw=randbelow, trace=None):
    require(1 <= n <= C and m > 0, 'input')
    fixed, pending = [], n
    for bits, cap in [(16, C), (26, FOUR), (37, PAIR)]:
        if pending == 1 or pending > cap:
            break
        if trace is not None:
            trace.append(pending)
        if bits == 37:
            blocks = second(pending, m, None, root, draw, bits, 18, wheel=WHEEL, top=TOP)
        else:
            blocks = []
            result = recover(pending, m, root, bits, draw, remaining=blocks)
            if result is not None:
                fixed.extend(result)
                pending = 1
                break
        pending = 1
        for block in blocks:
            factors = powers([block])
            if factors:
                fixed.extend(factors)
            else:
                pending *= block
    require(prod(fixed)*pending == n and all(map(prime, fixed)), 'partition')
    return sorted(fixed), pending


def planted(params, counts):
    # The last two primes share the same large residual order.
    orders = [int(gmpy2.next_prime(x)) for x in params]
    ps, us, roots = [], [], []
    u = U
    for t in orders:
        while True:
            u = int(gmpy2.next_prime(u))
            p = 1+STEP*t*u
            if prime(p):
                break
        ps.append(p)
        us.append(u)
        roots.append(next(v for i in range(2, 500) if (v := pow(i, (p-1)//N, p)) != 1))
    trace = []
    result = ranked(prod(ps), prod(us), crt(ps, roots), Random(1229).randrange, trace)
    require(trace == [prod(ps[-k:]) for k in counts] and
            result == (sorted(ps), 1), 'planted stages')
    print('Recovered', len(ps), 'planted primes, stage sizes', [x.bit_length() for x in trace])
    return trace[-1].bit_length()


def test(m, taps):
    require(m > 0, 'positive time')
    exponent = pow(3, m, GROUP)
    g = gcd(C, exponent-1)
    if taps:
        x, f = field(taps)
        require(x.pow_mod(exponent, f) == x, 'not a return')
        if g < C:
            print('Nonprimitive by proper divisor')
    fixed, pending = ranked(g, m)
    print('Resolved primes', fixed, 'remainder', pending)
    if taps and pending == 1:
        order = exact_order(x, f, list(PRIMES)+fixed)
        print('Exact order', order, 'primitive', order == GROUP)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--large', action='store_true')
    parser.add_argument('--time', type=int)
    parser.add_argument('--taps', type=int, nargs=3)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.set_defaults(transcripts=None, maxmem=None)
    args = parser.parse_args()
    if args.taps and args.time is None:
        parser.error('--taps requires --time')
    verify(args)
    bounds()
    print('Complete through', U, 'prime floor', J)
    if args.large:
        planted([50000, 70000, 80000, 90000, 100000], [5, 4])
        planted([50000, 100000, 100000000, 100000000], [4, 3, 2])
        require(planted([135000000000]*2, [2, 2, 2]) == 217, 'pair size')
    if args.time is not None:
        test(args.time, args.taps)
