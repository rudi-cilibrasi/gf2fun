"""Audit the common divisor bound and split a proposed projected multiple."""
import argparse
import gzip
import json
from math import gcd, prod
from pathlib import Path

import gmpy2
from flint import fmpz

from check_1229_order_358966 import (
    BLOCK, BOUND, C, CERT as PREVIOUS, CUT, DATA, H, STEP, U, WIDTH, audit,
    balanced_product, check_full, earlier, prime_interval, require, run_window,
    signed_orders, wheel_primes,
)
from check_1229_return_digits import E as OLD_END
from check_1229_short_return import prime

CERT = DATA/'degree-1229-excess.json.gz'
B = 19_300_000_000
L = B**3
W = 22_375_826_176
Y = 46_773_774_850
E = 5704252518329530


def prior():
    with gzip.open(PREVIOUS) as stream:
        rows = json.load(stream)['blocks']
    for i, (lo, row) in enumerate(earlier()):
        if row['effective'][1] < BOUND**2//lo:
            previous = row
            row = rows.pop(f'o{i}')
            check_full(row, int(previous['base']), H, BOUND**2//lo, H)
        yield lo, row
    for i, lo in enumerate(range(CUT+1, BOUND+1, WIDTH)):
        row = rows.pop(f'b{i}')
        check_full(row, int(row['base']), H, max(40*10**9, BOUND**2//lo), H)
        yield lo, row
    require(not rows, 'unused earlier blocks')


def power(y, lo, hi):
    for x in range(lo, hi+1, BLOCK):
        e = balanced_product(prime_interval(x, min(x+BLOCK-1, hi)))
        y = int(gmpy2.powmod(y, e, C))
    return y


def verify(args):
    y = audit(argparse.Namespace(bases=False, replay=False))
    with gzip.open(CERT) as stream:
        rows = json.load(stream)
    total = sum(row['count'] for row in rows.values())
    require(len(rows) == 564 and total == 1066, 'archive size')
    require(sum(row['count'] for name, row in rows.items() if name.startswith('o'))
            == 476, 'extension products')

    def check(name, base, hi, memory, lo=H, previous=H):
        row = rows.pop(name)
        end = check_full(row, base, lo, hi, previous)
        require(max(wheel_primes(row['wheel'])) < H, 'wheel')
        if args.replay:
            require(run_window(args, name, lo, hi, base, memory) == row, 'replay')
        return end

    end = OLD_END
    for i in range(3, 6):
        lo = (2690+500*i)*10**12
        end = check(f'd{i}', y, lo+500*10**12, 2150, lo, end)
    require(end == E and E**2 > L, 'direct bound')
    w = pow(y, C-1, C)
    end = check('direct', w, 10**13, 1200)
    check('wide', w, H**2, 1800, 10**13, end)
    bases = []
    for i, (lo, row) in enumerate(prior()):
        z = int(row['base'])
        if row['effective'][1] < B**2//lo:
            require(check(f'o{i}', z, B**2//lo, 240) >= Y, 'extended reach')
        else:
            require(row['effective'][1] >= Y, 'retained reach')
        bases.append(z)
    require(len(bases) == 225, 'earlier interval count')
    for i, lo in enumerate(range(BOUND+1, B+1, WIDTH)):
        label = f'b{i}'
        z = int(rows[label]['base'])
        if args.bases or args.replay:
            require(z == power(y, lo, min(lo+WIDTH-1, B)), 'new base')
        require(check(label, z, max(40*10**9, B**2//lo), 240) >= Y, 'new reach')
        bases.append(z)
    require(len(bases) == 324, 'interval count')
    for i, z in enumerate(bases):
        require(check(f'w{i}', pow(z, C-1, C), B, 120) >= W, 'auxiliary reach')
    z = int(rows['double']['base'])
    zz = int(rows['twice']['base'])
    if args.bases or args.replay:
        require(z == power(pow(bases[0], C-1, C), H+1+WIDTH, H+2*WIDTH),
                'two intervals')
        require(zz == power(z, H+1, H+2*WIDTH), 'two intervals squared')
    require(check('double', z, B, 120) >= W and check('twice', zz, B, 120) >= W,
            'small factors')
    require(not rows, 'unused products')
    require(B < W < Y < H**2 < E and B**2 < H**3 and L < H**5, 'factor counts')
    require(H*(H+2*WIDTH)**3 > L and W*H**3 > L, 'denominator bounds')
    require(L < Y*2**68, 'semiprime size')
    S = STEP*signed_orders()
    require(L**2 > 2**205 and (S*L)**1000 > 2**351606, 'unconditional bound')
    require(S*E > 2**301 and S*U*E > 2**361, 'periods')
    print(total, 'new unit products. Projected multiples through', L)
    return y


def split_small(n, y, s, e, low, high):
    """Split the exceptional three-prime multiple into local order classes."""
    require(prime(e) and s % e == 0 and s//e < 2**68, 'exceptional quotient')
    factors = fmpz(s//e).factor()
    require(len(factors) == 2 and all(k == 1 and low < q <= high and prime(q)
                                     for q, k in factors), 'two missing primes')
    u, v = sorted(int(q) for q, _ in factors)
    require(s == e*u*v and gcd(s, n-1) == 1, 'three-prime product')
    g = gcd(pow(y, s, n)-1, n)
    a, b = [gcd(pow(y, e*q, g)-1, g) for q in (u, v)]
    require(a > 1 and b > 1 and gcd(a, b) == 1 and g % (a*b) == 0,
            'order class split')
    return {e*u: a, e*v: b, s: g//(a*b)}


def test(y, s):
    require(1 <= s <= L, 'multiple outside range')
    g = gcd(pow(y, s, C)-1, C)
    if g == 1:
        print('No projected order divides the input.')
        return
    for q in prime_interval(2, H):
        while s % q == 0:
            s //= q
    # Removing small factors preserves the set of primes, but not necessarily
    # their multiplicities in a general modulus.
    g = gcd(pow(y, s, C)-1, C)
    t = gcd(s, g-1)
    excess = t//gcd(t, C-1)
    require(1 < g < C and excess > Y, 'common divisor')
    print('Proper factor', g, 'excess', excess)
    if excess <= H**2:
        print('Factors by projected order', split_small(C, y, s, excess, H, B))


def control():
    # Local orders 33, 55, 165 and 18. Only the first three divide 165.
    ps = [67, 881, 331, 19]
    n = prod(ps)
    y = sum(z*(n//p)*pow(n//p, -1, p) for p, z in zip(ps, [4, 2, 5, 2])) % n
    for p, order in zip(ps, [33, 55, 165, 18]):
        require(pow(y, order, p) == 1 and all(pow(y, order//q, p) != 1
                for q in [2, 3, 5, 11] if order % q == 0), 'planted order')
    g = gcd(pow(y, 165, n)-1, n)
    require(gcd(165, g-1) == 11 and split_small(n, y, 165, 11, 2, 5)
            == {33: 67, 55: 881, 165: 331}, 'planted partition')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bases', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--multiple', type=int)
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    control()
    y = verify(args)
    if args.multiple is not None:
        test(y, args.multiple)
