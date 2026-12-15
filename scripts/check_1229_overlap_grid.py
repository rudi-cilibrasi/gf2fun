"""Use predecessor factors to shorten the search for a degree-1229 order.

--time takes the actual cubing time. --bits selects the conditional range.
Every reported factorization and root order is checked.
"""
import argparse
from math import gcd, prod
from random import Random

import gmpy2

from check_1229_arbitrary_return import (
    GROUP, PRIMES, N as DEGREE, crt, exact_order, field, prime, recover,
)
from check_1229_removed_orders import A, B, C, J, L, N, STEP, U, require

R = 129002297616911653060056396731


def bounds():
    require(prime(R) and N % R == 0 and N % R**2 != 0, 'predecessor prime')
    require(gcd(N, C*STEP) == 1 and STEP*U < J, 'base')
    for j in (N, R, N//R, C-1, (C-1)//R):
        require(gcd(C, pow(3, j, C)-1) == 1, 'direct gcd')
    for bits, selected in [(29, [STEP*R*L]), (27, [A, A]), (25, [B])]:
        weight = prod(selected)*J**(11-len(selected))
        require(weight*(STEP*U*2**bits)**2 > C*J**2, 'two missed occurrences')
        print('Grid bits', bits, 'selected floors', selected)


def controls(bits):
    # Two primes initially have orders outside the search.
    # Including N^2 in the exponent makes the first one visible.
    limit = 2**bits
    t = next(i for i in range(limit-1, 1, -2) if prime(i))
    extra = int(gmpy2.next_prime(2*limit))
    q = U
    ps, qs = [], []
    for h in [R*t, extra, t, 8]:
        while True:
            q = int(gmpy2.next_prime(q))
            p = 1+STEP*q*h
            if prime(p):
                break
        ps.append(p)
        qs.append(q)
    def element(p, order):
        return next(pow(x, (p-1)//order, p) for x in range(2, 100)
                    if pow(x, (p-1)//order, p) != 1)
    root = crt(ps, [element(p, DEGREE) for p in ps])
    alpha = crt(ps, [element(p, q) for p, q in zip(ps, qs)])
    m = prod(qs)
    n = prod(ps)
    require(gcd(m*N, t*extra) == 1 and pow(alpha, m, n) == 1, 'planted return')
    for bonus in (1, N**2):
        trace = {}
        answer = recover(n, m*bonus, root, bits, Random(1229).randrange, trace)
        if bonus == 1:
            require(answer is None and trace.get(None) == ps[0]*ps[1], 'unresolved pair')
        else:
            require(answer == sorted(ps) and trace == {t: ps[0]*ps[2], None: ps[1], 1: ps[3]},
                    'enlarged exponent')
    print('Planted recovery at', bits, 'bits, last-row prime', t)


def test(m, taps, bits):
    require(m > 0, 'positive time')
    exponent = pow(3, m, GROUP)
    g = gcd(C, exponent-1)
    if taps:
        x, modulus = field(taps)
        require(x.pow_mod(exponent, modulus) == x, 'not a return')
        if g != C:
            print('Nonprimitive by the proper divisor test')
    factors = recover(g, m*N**2, bits=bits)
    if factors is None:
        print('Unresolved divisor', g)
        return
    require(prod(factors) == g and all(map(prime, factors)), 'factorization')
    print('Verified factors of the original gcd', factors)
    if taps:
        order = exact_order(x, modulus, list(PRIMES)+factors)
        print('Order', order, 'primitive', order == GROUP)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--time', type=int)
    parser.add_argument('--taps', type=int, nargs=3)
    parser.add_argument('--bits', type=int, choices=[25, 27, 29], default=29)
    args = parser.parse_args()
    if args.taps and args.time is None:
        parser.error('--taps needs --time')
    bounds()
    for bits in (25, 27, 29):
        controls(bits)
    if args.time is not None:
        test(args.time, args.taps, args.bits)
