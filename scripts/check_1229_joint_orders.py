"""Check the connected component bound for the degree-1229 cofactor.

--bases recomputes new interval powers. --replay also repeats the new
GMP-ECM windows. Repeat --multiple to test chains of overlapping divisors.
"""
import argparse
import gzip
import json
from math import gcd, lcm
from pathlib import Path

from check_1229_eleven_stripped import CERT as PREVIOUS
from check_1229_excess import (
    B as OLD, BOUND, C, CERT as EARLY, DATA, H, STEP, WIDTH, Y, check_full,
    power, prior, require, run_window, signed_orders, wheel_primes,
)
from check_1229_short_return import PRIMES, R
from check_1229_stripped_return import Z, verify as earlier

CERT = DATA/'degree-1229-joint-orders.json.gz'
B = 35500000000
T = B**3
L = 7112*10**12
P = H+3*WIDTH
Q = H+11*WIDTH


def bounds():
    require(L**2 > T and H < B < Y < H**2 < L and B**2 < H**4, 'ratios')
    require(319572 == 2*159786 and 319572-2*2**14 == 286804, 'failure counts')
    require(T < min(H**5, H*P**3, H**2*Q**2), 'small triple factors')
    require(B**2//H**2 < P < Q < B, 'composite orders')
    family = 193*103785-547-431
    require(family-12 == 20029515 and family-2 == 20029525, 'Product counts')
    S = STEP*signed_orders()
    require(all(pow(3, S, p) == 1 for p in PRIMES), 'known return')
    rest = S
    for q in (2, 1229, 3, 5, 7, 19, 227, 1987, *R):
        require(rest % q == 0 and any(pow(3, S//q, p) != 1 for p in PRIMES),
                'known order')
        while rest % q == 0:
            rest //= q
    require(rest == 1, 'known factorization')
    require(T**1000 > 2**105141 and (S*T)**1000 > 2**354244, 'joint period')
    require((S*T*Z)**1000 > 2**405227 and T*Z > 10**46, 'overlap')


def verify(args):
    y, _ = earlier(argparse.Namespace(replay=False))
    with gzip.open(CERT) as stream:
        rows = json.load(stream)
    with gzip.open(PREVIOUS) as stream:
        end = json.load(stream)['d5']['effective'][1]
    with gzip.open(EARLY) as stream:
        records = json.load(stream)
    total = sum(v['count'] for v in rows.values())

    def check(name, base, hi, memory, lo=H, last=H):
        row = rows.pop(name)
        result = check_full(row, base, lo, hi, last)
        require(max(wheel_primes(row['wheel'])) < H, 'wheel')
        if args.replay:
            require(run_window(args, name, lo, hi, base, memory) == row, 'replay')
        return result

    w = pow(y, C-1, C)
    for i in range(6, 14):
        lo = (112+500*i)*10**12
        end = check(f'd{i}', w, lo+500*10**12, 2150, lo, end)
    require(end >= L and L//H < OLD and L < H**3, 'direct order range')

    items = list(prior())
    items.extend((lo, records[f'b{i}']) for i, lo in enumerate(range(BOUND+1, OLD+1, WIDTH)))
    require(len(items) == 324, 'earlier intervals')
    for i, lo in enumerate(range(OLD+1, B+1, WIDTH)):
        key = f'b{i}'
        row = rows[key]
        z = int(row['base'])
        if args.bases or args.replay:
            require(z == power(y, lo, min(lo+WIDTH-1, B)), 'interval power')
        check(key, z, max(4*10**10, B**2//lo), 240)
        items.append((lo, row))
    require(len(items) == 594, 'interval count')
    for i, (lo, row) in enumerate(items):
        z = pow(int(row['base']), C-1, C)
        hi = B**2//lo
        if hi <= Y:
            end = check(f'w{i}', z, B, 120)
        else:
            end = check(f'w{i}', z, hi, 240)
        require(end >= max(Y, hi), 'second factor')

    z = int(rows['triple']['base'])
    zz = int(rows['two']['base'])
    if args.bases or args.replay:
        require(z == power(w, H+1, P), 'first primorial')
        require(zz == power(z, H+1, Q), 'second primorial')
    require(check('triple', z, B, 120) >= Y, 'short primorial window')
    check('two', zz, Y, 240)
    require(not rows, 'extra records')
    bounds()
    print(total, 'unit products and joint order bound', T)
    return y


def chains(n, y, exponents, limit, lower):
    """Return the lcm of divisors and gcd of witnesses for each connected group."""
    groups = []
    w = pow(y, n-1, n)
    for s in exponents:
        require(s > 0, 'positive exponent')
        h = s//gcd(s, n-1)
        require(h <= limit, 'exceeds the guaranteed range')
        g = gcd(n, pow(w, h, n)-1)
        require(g < n and g % gcd(n, pow(y, s, n)-1) == 0, 'proper divisor')
        if g == 1:
            continue
        t = gcd(h, g-1)
        separate = []
        for part, common in groups:
            if gcd(part, g) > 1:
                g = lcm(part, g)
                t = gcd(common, t)
            else:
                separate.append((part, common))
        require(g < n and t > lower, 'chain certificate')
        groups = separate+[(g, t)]
    return sorted(groups)


def controls():
    # Orders 77, 91 and 17 modulo 463, 547 and 103, respectively.
    n, y = 463*547*103, 8870162
    for p, order in [(463, 77), (547, 91), (103, 17)]:
        w = pow(y, n-1, p)
        require(pow(w, order, p) == 1 and
                all(pow(w, order//q, p) != 1 for q in (7, 11, 13, 17) if order % q == 0),
                'planted order')
    expected = [(103, 17), (463*547, 7)]
    for exponents in [[77, 91, 17, 1001], [1001, 17, 77, 91], [91, 1001, 77, 17]]:
        require(chains(n, y, exponents, 1001, 5) == expected, 'bridge divisor')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bases', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--multiple', type=int, action='append')
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    controls()
    base = verify(args)
    if args.multiple is not None:
        groups = chains(C, base, args.multiple, T, Y)
        if not groups:
            print('No reduced order divides any tested exponent')
        for divisor, common in groups:
            print('Factor', divisor, 'common multiple', common)
