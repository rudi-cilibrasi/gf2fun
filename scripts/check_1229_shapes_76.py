"""Verify the degree-1229 prime restrictions and simultaneous power bounds.

--replay runs the four GMP-ECM 7.0.5 windows sequentially.
--derivative rebuilds the polynomial product over Z/C using python-flint.
Earlier windows have separate replay options in their original verifiers.
"""
import argparse
import json
from math import gcd, lcm, prod

import gmpy2
from flint import fmpz, fmpz_mod_poly_ctx

from check_1229_both_sides import require
from check_1229_cube_period import END as E, factorization, signed_orders, spacings
from check_1229_floor_70 import END as U, FLOOR
from check_1229_large_orders import check_orders
from check_1229_power_grid import SIZE, windows
from check_1229_selective_floor import check_full
from check_1229_semismooth import (
    COFACTOR, STEP, balanced_product, maximal_power, prime_interval, run_window,
)
from check_1229_shapes_75 import DATA as OLD
from check_degree_1229 import PRIMES

DATA = OLD.with_name('degree-1229-shapes-76.json')
J = (2**76-1)//STEP
T = 307395
QFACTORS = (357444374852926367, 36202654120499, 2121364923632841668784432462661)
Q = prod(QFACTORS)


def restrictions(record, args):
    # Audit the inherited inputs without replaying older searches.
    prior = argparse.Namespace(replay=False, minus=False, workers=1, bases=False)
    check_orders(prior)
    windows(prior)
    bound = json.loads(OLD.read_text())['stages'][1]['effective'][1]
    require(bound == 405344966936976 and J < 2**65 and J//(10**14+1) == T
            and E > 10**14 and J//(81*10**14+1) == 3795 < 3842, 'wrong cuts')
    base = int(gmpy2.powmod(3, STEP*balanced_product(
        maximal_power(p, T) for p in prime_interval(2, T)), COFACTOR))
    end = 10**14
    require(len(record['windows']) == 4, 'wrong window count')
    for i, row in enumerate(record['windows']):
        lo = (1+20*i)*10**14
        hi = lo+2*10**15
        end = check_full(row, base, lo, hi, end)
        require(row['count'] == 80, 'unexpected product count')
        if args.replay:
            require(run_window(args, f'high{i}', lo, hi, base, 2500) == row,
                    'window replay mismatch')
    cap = J//(U+1)
    require(end >= 81*10**14 and cap == 61 and
            sum(t % 4 != 2 for t in range(1, cap+1)) == 46 and
            (FLOOR+1)**7 * 2**(76*6) > COFACTOR, 'wrong multiplier bounds')
    numerators = [2955727, T, 3842]
    cuts = [U//(x+1) for x in (E, bound, 81*10**14)]
    require(cuts == [3203, 1233, 61], 'wrong residual bounds')

    def power(p, n):
        return maximal_power(p, n) if p <= n else 1

    def exponent(top, bottom):
        return prod(min(power(p, a)//power(p, b) for a, b in zip(top, bottom, strict=True))
                    for p in prime_interval(2, 3842))

    g = exponent(numerators, cuts)
    old = exponent([2955727, 38424, 3842], [4998, 1249, 121])
    require(g.bit_length() == 2378 and g % old == 0 and g % lcm(*range(1, 128)) == 0
            and g % 128 and prod(e+1 for e in factorization(g).values()) > 2**250,
            'incorrect common exponent')
    print('Verified 320 products and a 2378-bit exponent with more than 2^250 divisors.')
    return g


def derivative(g):
    # Compute prime powers once, then use complete multiplicativity.
    values = [0]*SIZE
    values[0] = 1
    for p in prime_interval(3, 2*SIZE-1):
        values[p//2] = int(gmpy2.powmod(p, STEP*g, COFACTOR))
        for k in range(p*p, 2*SIZE, 2*p):
            values[k//2] = -p
    for i, v in enumerate(values):
        if v < 0:
            values[i] = values[-v//2]*values[((2*i+1)//(-v))//2] % COFACTOR
    ring = fmpz_mod_poly_ctx(COFACTOR)
    level = [ring([-v, 1]) for v in values]
    while len(level) > 1:
        level = [a*b for a, b in zip(level[::2], level[1::2], strict=True)]
    value = 1
    for term in level[0].derivative().multipoint_evaluate(values):
        value = value * int(term) % COFACTOR
    return value


def projections():
    spacings(signed_orders())
    d = lcm(*(p-1 for p in PRIMES[:2]))
    require(len(set(QFACTORS)) == 3 and d == 700530 and gcd(d, Q) == 1
            and Q > 2**204 and QFACTORS[1] < QFACTORS[0] < U < J < QFACTORS[2]
            and Q*U > 2**262, 'incorrect period divisors')
    for p, q in zip([PRIMES[2], PRIMES[3], PRIMES[3]], QFACTORS, strict=True):
        require(fmpz(q).is_prime() and (p-1) % (STEP*q) == 0, 'bad prime component')
        residues = {int(gmpy2.powmod(a, (p-1)//q, p)) for a in range(1, 2*SIZE, 2)}
        require(len(residues) == SIZE, 'power collision')
        print(q, len(residues), 'distinct residues')
    m = sum(gcd(a, PRIMES[0]*PRIMES[1]) == 1 for a in range(3, 2*SIZE, 2))
    pairs = 73020
    losses = 2*pairs*m
    initial = losses+pairs*m*(m-1)
    step = (2*pairs+1)*m*m
    require(m == 524262 and (Q-1)//(losses+1) > 2**167 and
            (Q-1-initial+step-1)//step > 2**148 and
            2**148*m*319583 > 2**185, 'packing bounds')
    print('Verified simultaneous separation and packing.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', default='ecm')
    parser.add_argument('--derivative', action='store_true')
    parser.set_defaults(transcripts=None, maxmem=None)
    args = parser.parse_args()
    record = json.loads(DATA.read_text())
    g = restrictions(record, args)
    value = int(record['derivative'])
    require(0 < value < COFACTOR and gcd(value, COFACTOR) == 1, 'derivative gcd')
    if args.derivative:
        require(derivative(g) == value, 'derivative mismatch')
    projections()
