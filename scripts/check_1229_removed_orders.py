"""Check new order ranges modulo the degree-1229 cofactor and its predecessor."""
import argparse
import gzip
import json
from math import gcd, lcm
from pathlib import Path

import gmpy2

import check_1229_semismooth as mod
from check_1229_bridge import C, DATA, J, STEP, U, read, require, signed_orders
from check_1229_joint_orders import H, T, check_full, verify as prior, wheel_primes
from check_1229_stripped_lists import W
from check_1229_stripped_return import N

CERT = DATA/'degree-1229-removed-orders.json.gz'
Z = 20226*10**12+1
L = 19612*10**12
F = 1500*10**12
A = STEP*Z*L
B = STEP*Z**2*F


def bounds():
    s = STEP*signed_orders()
    require(C-1 == STEP*955587*N and Z*L > W, 'product contradiction')
    cap = (Z-1)//2
    require(cap < 102*H**2 and 101000000**2 > cap and H*1020000000 > cap,
            'predecessor orders')
    require(F < H**3 and 40000000**2 > F and H*151000000 > F, 'stripped orders')
    require(L < 35500000000**2 and Z**19 > C, 'composite orders')
    require(gcd(C*STEP, N) == 1 and B*Z*J**10 > C and B*A*J**9 > C,
            'concentrated factors')
    require(A**4*J**7 > C and C//(A**3*J**8) == 10, "distributed factors")
    require(B*J**11 > C and A**2*J**10 > C, 'twelve factors')
    require(int(gmpy2.iroot(C//B, 10)[0])//(STEP*L) == 3730 < 3842,
            'least multiplier')
    require(int(gmpy2.iroot(C//B, 10)[0]) < STEP*19300000000**2, 'prime projection')
    require(A*2**(76*11) > C and 2**76 < STEP*3842*L, 'twelve-factor minimum')
    for value, lower in [(s*L, 303225), (s*Z*U**2, 422748), (s*Z*U*L, 417131),
                         (s*Z**2*U*F, 467590), (s*Z*T, 408411)]:
        require(value**1000 > 2**lower, 'period')


def windows(args, rows, y):
    def check(name, base, lo, hi, last, memory, count):
        row = rows.pop(name)
        end = check_full(row, base, lo, hi, last)
        require(max(wheel_primes(row['wheel'])) < H and row['count'] == count, 'window')
        if args.replay:
            require(mod.run_window(args, name, lo, hi, base, memory) == row, 'replay')
        return end

    require(mod.COFACTOR == C, 'initial modulus')
    w = pow(y, C-1, C)
    end = read('joint-orders')['d13']['effective'][1]
    for i in range(14, 39):
        lo = (112+500*i)*10**12
        end = check(f'd{i}', w, lo, lo+500*10**12, end, 2150, 20)
    require(end >= L, 'reduced order')
    z = pow(y, N**19, C)
    end = H
    for i in range(3):
        lo = i*500*10**12
        end = check(f'f{i}', z, max(H, lo), lo+500*10**12, end, 2150, 20)
    require(end >= F, 'full removal')
    small = int(gmpy2.powmod(z, gmpy2.primorial(40000000), C))
    check('f3', small, H, 151000000, H, 120, 2)
    try:
        mod.COFACTOR = N
        previous = read('stripped-return')['n1']
        base = int(previous['base'])
        end = previous['effective'][1]
        for i in range(2, 20):
            lo = (113+500*i)*10**12
            end = check(f'n{i}', base, lo, lo+500*10**12, end, 2150, 20)
        require(end >= (Z-1)//2, 'predecessor')
        e = lcm(*range(1, 103))*gmpy2.primorial(101000000)
        v = int(gmpy2.powmod(base, e, N))
        check('small', v, H, 1020000000, H, 120, 3)
    finally:
        mod.COFACTOR = C
    require(not rows, 'unexpected records')


def verify(args):
    bounds()
    y = prior(argparse.Namespace(replay=False, bases=False))
    with gzip.open(CERT) as stream:
        rows = json.load(stream)
    require(len(rows) == 48 and sum(r['count'] for r in rows.values()) == 925, 'archive')
    windows(args, rows, y)
    print('925 unit products verified. Bounds', L, Z, F)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.set_defaults(transcripts=None, maxmem=None)
    verify(parser.parse_args())
