"""Check the two-occurrence bound for primes of the degree-1229 predecessor."""
import argparse
import gzip
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from random import Random

import gmpy2

import check_1229_semismooth as mod
from check_1229_overlap_grid import R, controls, test
from check_1229_arbitrary_return import GROUP, PRIMES, crt, exact_order, field, prime, recover
from check_1229_removed_orders import (
    C, DATA, F, H, J, N, STEP, U, check_full, read, require, signed_orders, wheel_primes,
)

CERT = DATA/'degree-1229-two-overlaps.json.gz'
Z = 38226*10**12+1
L = 22612*10**12
A = STEP*Z*L
B = STEP*Z**2*F


def counts():
    """Lower bounds for k prime occurrences with a total of j predecessor factors."""
    floors = [J, A]+[STEP*F*Z**i for i in range(2, 17)]
    require(floors[-1] > C and isqrt(C)**2 != C, 'individual cutoff and nonsquare')
    table = {0: 1}
    totals, exponents = [], []
    for k in range(1, 13):
        updated = {}
        for j, cost in table.items():
            for i, lower in enumerate(floors):
                if cost*lower < C:
                    updated[j+i] = min(updated.get(j+i, C), cost*lower)
        table = updated
        if k == 1:
            continue
        totals.append(max(table))
        local = max(i for i, lower in enumerate(floors) if lower*J**(k-1) < C)
        if k == 2:
            require(local == 14 and floors[14]*A > C, 'two distinct primes')
            local -= 1
        exponents.append(local)
    require(totals == [14,13,12,11,10,8,7,6,4,2,1], 'total counts')
    require(exponents == [13,13,12,10,9,8,6,5,4,2,1], 'removal exponents')
    print('Totals', totals, 'exponents', exponents)


def bounds():
    counts()
    S = STEP*signed_orders()
    for n, b in [(S*L, 303430), (S*L**2, 357758), (S*Z*U**2, 423666),
                 (S*Z**2*U*F, 469426), (S*Z*U*L, 418255)]:
        require(n**1000 > 2**b, 'periods')
    require(C//(STEP*R*L*A*J**8*STEP*U) == 257, 'joint local bound')
    cap = (Z-1)//2
    require(cap < 192*H**2 and 139000000**2 > cap and H*1920000000 > cap,
            'small prime powers and semiprimes')
    require(L < 35500000000**2 and 1000*A**3*J**8 > 1033*C, 'three singles')
    require(B*Z*J**10 > C and B*A*J**9 > C, 'double occurrence')
    require(prime(R) and N % R == 0 and gcd(N//R, R) == 1, "known prime")
    require(STEP*R*Z*L*J**10 > C and
            STEP*R**2*F*J**10 > C, 'no companion at R')
    require((STEP*R*L)**2*J**9 > C, 'unique R occurrence')
    require(C//(STEP*R*L*A*J**9) == 87, 'joint budget')
    require(A**2*(STEP*U*2**26)**2*J**7 > C, 'two single grid')


BONUS = N**2*lcm(*range(1, 258))


def direct_control():
    ps, qs = [], []
    q = U
    for h in (257, R*251, 2**8):
        while True:
            q = int(gmpy2.next_prime(q))
            p = 1+STEP*q*h
            if prime(p):
                break
        ps.append(p)
        qs.append(q)
    root = crt(ps, [next(z for i in range(2, 100)
                          if (z := pow(i, (p-1)//1229, p)) != 1) for p in ps])
    n = prod(ps)
    trace = {}
    factors = recover(n, prod(qs)*BONUS, root, 3, Random(1229).randrange, trace)
    require(trace == {1:n} and factors == sorted(ps), 'direct labels')
    print('Direct recovery passed without a grid')


def direct(m, taps):
    require(m > 0, 'positive time')
    exponent = pow(3, m, GROUP)
    g = gcd(C, exponent-1)
    if taps:
        x, modulus = field(taps)
        require(x.pow_mod(exponent, modulus) == x, 'not a return')
    factors = recover(g, m*BONUS, bits=3)
    if factors is None:
        print('Unresolved divisor', g)
        return
    require(prod(factors) == g and all(map(prime, factors)), 'factorization')
    print('Verified factors of the original gcd', factors)
    if taps:
        order = exact_order(x, modulus, list(PRIMES)+factors)
        print('Order', order, 'primitive', order == GROUP)


def verify(args):
    bounds()
    with gzip.open(CERT) as stream:
        rows = json.load(stream)
    old = read('removed-orders')

    def check(key, base, lo, hi, last, memory, count=20):
        row = rows.pop(key)
        end = check_full(row, base, lo, hi, last)
        require(max(wheel_primes(row['wheel'])) < H and row['count'] == count, 'window')
        if args.replay:
            require(mod.run_window(args, key, lo, hi, base, memory) == row, 'replay')
        return end

    require(mod.COFACTOR == C, 'initial modulus')
    end = old['d38']['effective'][1]
    w = int(old['d38']['base'])
    for i in range(39, 45):
        lo = (112+500*i)*10**12
        end = check(f'd{i}', w, lo, lo+500*10**12, end, 2150)
    require(end >= L, 'reduced order')
    try:
        mod.COFACTOR = N
        end = old['n19']['effective'][1]
        base = int(old['n19']['base'])
        for i in range(20, 38):
            lo = (113+500*i)*10**12
            end = check(f'n{i}', base, lo, lo+500*10**12, end, 2150)
        require(end >= (Z-1)//2, 'predecessor')
        e = lcm(*range(1, 193))*gmpy2.primorial(139000000)
        v = int(gmpy2.powmod(base, e, N))
        check('small', v, H, 1920000000, H, 120, 2)
    finally:
        mod.COFACTOR = C
    require(not rows, 'unexpected rows')
    print('482 unit products verified. Bounds', L, Z)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.set_defaults(transcripts=None, maxmem=None)
    parser.add_argument("--time", type=int, help="raw cubing return for the 26-bit grid")
    parser.add_argument("--taps", type=int, nargs=3)
    parser.add_argument('--direct', action='store_true', help='special case with R and another occurrence')
    args = parser.parse_args()
    verify(args)
    controls(26)
    direct_control()
    if args.time is not None:
        if args.direct:
            direct(args.time, args.taps)
        else:
            test(args.time, args.taps, 26)
