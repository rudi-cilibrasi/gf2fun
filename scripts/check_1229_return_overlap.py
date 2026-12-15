"""Check degree-1229 return bounds after removing the overlap with C-1.

--replay regenerates the four new GMP-ECM windows. --multiple s tests
the exponent s on y and the reduced exponent on y^(C-1).
"""
import argparse
import gzip
import json
from math import gcd
from pathlib import Path

import gmpy2

import check_1229_semismooth as mod
from check_1229_eleven_return import E as PREVIOUS, J
from check_1229_excess import (
    B, C, DATA, H, STEP, U, W, check_full, require, signed_orders, verify as prior,
    wheel_primes,
)

CERT = DATA/'degree-1229-return-overlap.json.gz'
E = 11204252462017780
T = H*W**2
Z = 2*H**2+1
N = (C-1)//(STEP*955587)


def stage_one():
    z = 4
    for i in range(1, (H**2).bit_length()):
        cutoff = min(H, int(gmpy2.iroot(H**2, i)[0]))
        z = gmpy2.powmod(z, gmpy2.primorial(cutoff), N)
    return int(z)


def verify(args):
    y = prior(argparse.Namespace(bases=False, replay=False))
    require(C-1 == N*STEP*3*17*41*457 and N % 2 and STEP < H, 'small factors')
    with gzip.open(CERT) as stream:
        rows = json.load(stream)

    def check(name, base, lo, hi, end, memory, count):
        row = rows.pop(name)
        result = check_full(row, base, lo, hi, end)
        require(max(wheel_primes(row['wheel'])) < H and row['count'] == count, 'window')
        if args.replay:
            require(mod.run_window(args, name, lo, hi, base, memory) == row, 'replay')
        return result

    end = PREVIOUS
    for i in range(6, 9):
        lo = (6690+500*i)*10**12
        end = check(f'd{i}', y, lo, lo+500*10**12, end, 2150, 20)
    require(end == E and mod.COFACTOR == C, 'continuation')
    try:
        mod.COFACTOR = N
        check('cm', stage_one(), H, H**2, H, 1250, 18)
    finally:
        mod.COFACTOR = C
    require(not rows, 'unexpected records')
    require(H < B < W < H**2 and T < min(H**4, B**3) and W**2 < H**3,
            'order comparisons')
    require(J == 6627786902749373820769 and (STEP*Z*H**2)**3*J**9 > C, "multiplicity")
    S = STEP*signed_orders()
    require((S*E)**1000 > 2**302417 and S*U*E > 2**362, 'periods')
    require(U**2 < 10**42 < Z*T and S*Z*T > 2**388, 'overlap bound')
    print('78 unit products verified. Local bound', E, 'overlap bound', Z*T)
    return y


def test(y, s):
    require(s > 0, 'positive exponent required')
    h = s//gcd(s, C-1)
    require(h <= T, 'reduced exponent too large')
    a = gcd(pow(y, s, C)-1, C)
    g = gcd(pow(y, (C-1)*h, C)-1, C)
    require(g % a == 0 and g < C, 'proper divisor')
    if g > 1:
        t = gcd(h, g-1)
        require(t > W, 'common divisor')
        print('Factor', g, 'common multiple', t)
    else:
        print('No reduced order divides', h)
    return a, g


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--multiple', type=int)
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    base = verify(args)
    if args.multiple is not None:
        test(base, args.multiple)
