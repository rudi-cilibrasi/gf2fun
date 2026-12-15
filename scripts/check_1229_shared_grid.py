"""A single order grid for twelve independent return signatures.

Use --large for a planted prime in the final giant step or --return-time T
for a proposed return. Requires python-flint and gmpy2.
"""
import argparse
from math import gcd, isqrt, lcm, prod

import gmpy2 as g
from flint import fmpz

from check_1229_order_358840 import C, J, STEP, U, require
from check_1229_return_grid import (
    BINARY, END, KNOWN, N, ODD, PRIMES, ROUNDS, order_blocks, recover,
    saturated, signatures, strip,
)

LIMIT = isqrt(C//(J+1)**10)
CAP = (LIMIT-1)//STEP//(U+1)
WIDTH = isqrt(CAP-1)+1


def smooth(width):
    """All prime powers through width squared with base at most width, except 2 and 1229."""
    value = g.mpz(1)
    for k in range(1, (width*width).bit_length()):
        value *= g.primorial(min(width, g.iroot(width*width, k)[0]))
    return strip(int(value), 1)


def combine(n, values):
    # At each prime use its first value distinct from zero and one.
    remaining, result = n, 1
    for z in values:
        skip = saturated(z*(z-1), remaining)
        part = remaining//skip
        if part != 1:
            other = n//part
            result += other*((z-result)*pow(other, -1, part) % part)
        remaining = skip
        if remaining == 1:
            break
    return result % n


def partition(n, time, samples, width):
    exponent = g.mpz(strip(time, 1))*smooth(width)
    values = [int(g.powmod(a, exponent, n)) for a in samples]
    z = combine(n, (pow(v, 2**BINARY*N**ODD, n) for v in values))
    result = []
    for m, h in order_blocks(z, n, width):
        pieces = [m]
        if h > 0 and gcd(h, STEP) == 1:
            for v in values:
                groups = signatures(v, h, m)
                pieces = [d for x in pieces for y in groups if (d := gcd(x, y)) > 1]
        result.extend(pieces)
    require(prod(result) == n, 'partition product')
    return sorted(result)


def controls():
    require(END*745 <= U < END*746 and U < 10830000000**2, 'smooth multiplier')
    require(LIMIT == 885440202520585183112508449995201 > 2**109, 'prime cutoff')
    require(CAP == 410837069883 and WIDTH == 640966 and WIDTH**2 >= CAP, 'grid bound')
    require((LIMIT-1)//STEP//(END+1) < min(2**BINARY, N**ODD), 'valuation bounds')
    require((LIMIT+1)**2*(J+1)**10 > C and (J+1)**14 > C, 'multiplicities')
    require(78*2**128 < STEP**ROUNDS and J > STEP, 'failure bound')
    for b in (*range(1, 64), 1229, 1230):
        expected = strip(lcm(*range(1, b+1)), 1)
        require(smooth(b) % expected**2 == 0 and expected**3 % smooth(b) == 0, 'smooth exponent')
        if b > 63:
            continue
        factor = smooth(b)
        for h in range(1, b*b+1):
            if gcd(h, STEP) != 1:
                continue
            left = h//gcd(h, factor)
            require(left == 1 or left > b and g.is_prime(left), 'residual order')
    for p in (11, 23, 43, 67, 89, 113):
        for q in (13, 17, 29, 37, 53):
            n = p*p*q
            values = [p, q, 2, 3, 5, 7]
            z = combine(n, values)
            for r in (p, q):
                expected = next(a for a in values if a % r not in (0, 1))
                require((z-expected) % (p*p if r == p else q) == 0, 'local choice')
    # A different round activates each of three nontrivial local orders.
    parts = [46703**2, 90947, 149939]
    n = prod(parts)
    samples = [1+n//m*pow(n//m, -1, m)*2 for m in parts]
    e = smooth(10)*2**BINARY*N**ODD
    z = combine(n, [pow(a, e, n) for a in samples])
    require(list(order_blocks(z, n, 10)) == list(zip(parts, (19, 37, 61))),
            'shared order control')
    require(partition(n, 1, samples, 10) == sorted(parts), 'shared partition')
    time = lcm(*(p-1 for p in PRIMES))
    planted = KNOWN*PRIMES[0]**2
    require(partition(planted, time, [1], 1) == [planted], 'constant control')
    require(partition(planted, time, [3, 5], 1) ==
            sorted([PRIMES[0]**3, *PRIMES[1:]]), 'repeated prime')
    print('Shared grid arithmetic and controls passed.')


def large_control():
    h = int(g.next_prime(WIDTH*(WIDTH-1)))
    k = 2
    while not g.is_prime(k*h+1):
        k += 2
    p = k*h+1
    require(fmpz(h).is_prime() and fmpz(p).is_prime() and h <= WIDTH**2, 'control primes')
    u = pow(2, k, p)
    require(u != 1 and pow(u, h, p) == 1 and gcd(p, C) == 1, 'control order')
    n = C*p**2
    # The first nontrivial sample differs for C and for the planted prime.
    a = 3+C*((1-3)*pow(C, -1, p) % p)
    z = combine(n, [a, u])
    out = list(order_blocks(z, n, WIDTH))
    require(out == [(p**2, h), (C, 0)], 'full-width control')
    print('Separated the square of', p, 'at order', h, 'in the last giant step.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--large', action='store_true')
    parser.add_argument('--return-time', type=int)
    parser.add_argument('--taps', type=int, nargs=3, default=(27, 50, 77))
    args = parser.parse_args()
    controls()
    if args.large:
        large_control()
    if args.return_time is not None:
        recover(args.return_time, args.taps, False, partition, WIDTH)
