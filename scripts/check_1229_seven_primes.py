"""Deterministic splitting of C from at most seven selected primes.

--replay repeats the ten new prime products. --large exercises upper-scale
lattices. --primes takes a proposed list, possibly triggering a long search.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import json
from math import gcd, prod

import gmpy2

from check_1229_eleven_stripped import D, scan
from check_1229_four_classes import Q, WIDTH, transition, verify
from check_1229_hints import crt, prime, split
from check_1229_largest_prime import C, DATA, H, STEP, X, intervals, prior, read, require

CERT = DATA/'degree-1229-seven-primes.json'
A = 2500000000
TABLE = {2: 7, 3: 6, 4: 5, 5: 3, 6: 3, 7: 2, 8: 1}


def bases(args):
    start = verify(argparse.Namespace(bases=False, replay=False))
    chain = [start]+list(map(int, json.loads(CERT.read_text())))
    require(len(chain) == 11 and Q+10*WIDTH == A, 'extension')
    require(all(0 < x < C and gcd(x*(x-1), C) == 1 for x in chain), 'units')
    if args.replay:
        jobs = zip(range(Q, A, WIDTH), chain[:-1], chain[1:], strict=True)
        with ProcessPoolExecutor(args.workers) as pool:
            require(list(pool.map(transition, jobs)) == list(range(Q+WIDTH, A+1, WIDTH)),
                    'power chain')
    old, more = read('joint-orders'), read('largest-prime')
    windows = []
    top = A
    starts = [lo for lo, _ in prior()]
    early = [(i, starts[i], starts[i+1]-1) for i in range(213)]
    for i, lo, hi in early+intervals():
        if hi <= A:
            continue
        row = old[f'w{i}'] if i < 594 else more[str(i)]
        x = int(row['base'])
        require(lo <= top+1 <= hi and gcd(x*(x-1), C) == 1, 'interval')
        windows.append(x)
        top = hi
    require(top == X and len(windows) == 795, 'coverage')
    return chain[-1], windows


@lru_cache(maxsize=None)
def blocks(s):
    n = gmpy2.mpz(C)
    base = STEP*A**TABLE[s]
    top = int(gmpy2.iroot(n, s)[0])//base
    cost = gmpy2.mpz(D)**D * 2**(D*(D-1)//2)
    lo = 1
    spans = []
    while lo <= top:
        hi = min(top, 2*lo-1)
        scale = gmpy2.mpz(base*lo)**D
        m = max(i for i in range(1, D) if n**i <= scale)
        target = (scale**(2*m)-1)//(cost*n**(m*(m+1)))
        x = int(gmpy2.iroot(target, D*(D-1))[0])
        require(x >= 1, 'positive radius')
        spans.append((lo, hi, m, x))
        lo = hi+1
    return spans


def bounds():
    require(C < (STEP*2**460)**2 and C < (STEP*2**107)**8, 'input sizes')
    require(D == 24 and STEP == 2458 and H == 10**7 and H**41 > C, 'constants')
    for s, k in TABLE.items():
        if s <= 3:
            spans = blocks(s)
            count = sum(1+(hi-lo)//(2*x) for lo, hi, _, x in spans)
            require((len(spans), count) == {2: (242, 1447922), 3: (116, 2652241)}[s],
                    'lattice count')
            print('Factor count at least', s, 'intervals', count)
        else:
            require(C < (STEP*2**(54*(k+1)))**s, 'single residual')
            require(C < (STEP*H*A**(k+2))**s and A > H, 'no extra factor')
            require(C < (STEP*X**(k+2))**s, 'first power')
            require(C < (STEP*A*2**(38*(k+1)))**s and H**2 > 2**38, 'second power')


def prefix(n, value, primes):
    for r in primes:
        value = pow(value, r**40, n)
        d = gcd(value-1, n)
        if d > 1:
            require(d < n, 'common prime')
            return d, None
    return None, value


def solve(v, windows, primes):
    k = len(primes)
    require(1 <= k <= 7 and len(set(primes)) == k
            and all(r > H and prime(r) for r in primes), 'prime list')
    d, y = prefix(C, v, primes)
    if d:
        return d
    if k >= 6:
        s = 9-k
        base = STEP*prod(r**2 if r <= A else r for r in primes)
        common = gcd(base, C)
        if common > 1:
            return next((r for r in primes if r < C and C % r == 0), None)
        for lo, hi, m, x in blocks(s):
            if (1+lo*base)**s > C:
                break
            d = scan(C, base, m, lo, hi, x)
            if d:
                return d
        return None
    for value in windows:
        d = split(C, value, primes, bits=38)
        if d:
            return d
    return split(C, y, [], bits=54)


def controls(large):
    # Orders 7*11*13 and 17. The interval removes 7, then 13 is supplied.
    p = next(1+1001*i for i in range(2, 1000) if prime(1+1001*i))
    a = next(pow(i, (p-1)//1001, p) for i in range(2, p)
             if all(pow(i, (p-1)//r, p) != 1 for r in (7, 11, 13)))
    n = p**2*103
    b = next(pow(i, 6, 103) for i in range(2, 103) if pow(i, 6, 103) != 1)
    v = crt([p, 103], [a, b])
    require(prefix(n, v, [7, 11, 13])[0] % p == 0, 'prefix')
    require(split(n, pow(v, 7, n), [13], bits=4) % p == 0, 'window')
    require(split(n, v, [13], bits=4) is None, 'negative')
    for s in (2, 3):
        base = STEP*A**TABLE[s]
        lo, _, m, x = blocks(s)[-1 if large else 0]
        target = 1+base*(lo+(3*x if large else 0))
        other = C//target
        while gcd(other, base) > 1:
            other -= 1
        n = target*other
        hit = scan(n, base, m, lo, lo+(4*x if large else 0), x)
        require(hit and 1 < hit < n and n % hit == 0, 'lattice')
    print('Planted splits passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--primes', type=int, nargs='+')
    parser.add_argument('--large', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    bounds()
    v, windows = bases(args)
    controls(args.large)
    if args.primes:
        factor = solve(v, windows, args.primes)
        if factor:
            require(1 < factor < C and C % factor == 0, 'proper split')
        print('Proper divisor or None', factor)
