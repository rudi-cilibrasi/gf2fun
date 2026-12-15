"""Split the degree-1229 cofactor with six selected auxiliary primes.

--replay repeats 4750 prime products. --sample checks the two endpoints
and both sides of the 4 billion checkpoint. --large tests the last lattice.
--primes takes a proposed list and can start a long lattice search.
"""
import argparse
import gzip
import json
from concurrent.futures import ProcessPoolExecutor
from math import gcd, prod

import gmpy2

from check_1229_hints import crt, split
from check_1229_seven_primes import (
    A, C, D, DATA, H, STEP, WIDTH, bases, prefix, prime, require, scan, transition,
)

LIMIT = 50000000000
BASE = STEP*LIMIT**6
CUT = 6898648307307
CERT = DATA/'degree-1229-six-primes.json.gz'


def chain_end(args):
    first, _ = bases(argparse.Namespace(replay=False))
    with gzip.open(CERT) as stream:
        chain = [first]+list(map(int, json.load(stream)))
    require(len(chain) == 4751 and A+4750*WIDTH == LIMIT, 'chain size')
    require(all(0 < x < C and gcd(x*(x-1), C) == 1 for x in chain), 'units')
    if args.replay or args.sample:
        indices = range(4750) if args.replay else [0, 149, 150, 4749]
        jobs = [(A+i*WIDTH, chain[i], chain[i+1]) for i in indices]
        with ProcessPoolExecutor(args.workers) as pool:
            for j, end in enumerate(pool.map(transition, jobs), 1):
                require(end == jobs[j-1][0]+WIDTH, 'transition')
                if j % 250 == 0 or j == len(jobs):
                    print('Replayed', j, 'through', end, flush=True)
    return chain[-1]


def spans():
    n = gmpy2.mpz(C)
    top = int(gmpy2.isqrt(n))//BASE
    cost = gmpy2.mpz(D)**D * 2**(D*(D-1)//2)
    lo = 1
    while lo <= top:
        hi = min(top, lo+lo//16)
        scale = gmpy2.mpz(BASE*lo)**D
        m = max(i for i in range(1, D) if n**i <= scale)
        target = (scale**(2*m)-1)//(cost*n**(m*(m+1)))
        x = int(gmpy2.iroot(target, D*(D-1))[0])
        require(x >= 1, 'radius')
        yield lo, hi, m, x
        lo = hi+1


def lifted(r):
    power = r
    while power < CUT:
        power *= r
    return power


def solve(v, primes, blocks):
    require(1 <= len(primes) <= 6 and len(set(primes)) == len(primes)
            and all(H < r < C and prime(r) for r in primes), 'prime list')
    hit, residual = prefix(C, v, primes)
    if hit:
        return hit
    base = STEP
    for r in primes:
        if C % r == 0:
            return r
        base *= r**2 if r <= LIMIT else r
    if base < BASE:
        if len(primes) != 5:
            return None
        hit = split(C, residual, [], bits=43)
        if hit:
            return hit
        base = STEP*prod(lifted(r) for r in primes)
        require(base >= BASE, 'lifted divisor size')
    for lo, hi, m, x in blocks:
        if (1+base*lo)**2 > C:
            break
        d = scan(C, base, m, lo, hi, x)
        if d:
            return d
    return None


def controls(blocks, large):
    require(D == 24 and H == 10**7 and H**2 > LIMIT and H**41 > C, 'parameters')
    require(gcd(STEP, C) == 1 and (STEP*LIMIT**13)**2 > C, 'size')
    require((CUT-1)**5 < LIMIT**6 < CUT**5 and LIMIT < CUT < min(H**2, 2**43),
            'fifth power threshold')
    require(lifted(H+1) == (H+1)**2 and lifted(CUT) == CUT, 'lifting')
    # The first component has order 7*11, the second has order 13.
    p = next(1+77*i for i in range(2, 500) if prime(1+77*i))
    a = next(z for i in range(2, p) if (z := pow(i, (p-1)//77, p)) != 1
             and pow(z, 7, p) != 1 and pow(z, 11, p) != 1)
    n = p*53
    v = crt([p, 53], [a, pow(2, 4, 53)])
    hit, residual = prefix(n, v, [11])
    require(hit is None and split(n, residual, [], bits=3) == p, 'omitted prime')
    require(prefix(n, v, [11, 7])[0] == p, 'full list')
    count = sum(1+(hi-lo)//(2*x) for lo, hi, _, x in blocks)
    require((len(blocks), count) == (2783, 41249237), 'coverage')
    lo, hi, m, x = blocks[-1 if large else 0]
    t = lo+3*x if large else lo
    require(t <= hi, 'planted target')
    target = 1+BASE*t
    other = C//target
    while gcd(other, BASE) != 1:
        other -= 1
    n = target*other
    d = scan(n, BASE, m, lo, t, x)
    require(d and 1 < d < n and n % d == 0, 'lattice split')
    print('Verified', count, 'centers and planted split')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--sample', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--large', action='store_true')
    parser.add_argument('--primes', type=int, nargs='+')
    args = parser.parse_args()
    v = chain_end(args)
    blocks = list(spans())
    controls(blocks, args.large)
    if args.primes:
        d = solve(v, args.primes, blocks)
        if d:
            require(1 < d < C and C % d == 0, 'proper split')
        print('Proper divisor or None', d)
