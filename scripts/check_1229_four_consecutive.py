"""Certify rank 198 after four consecutive deletions.

Uses the separated frequency keys and multiplier bound of the sharp
rank-198 test. All moment arithmetic is integral.
"""
from collections import Counter
import json
from math import comb
from pathlib import Path

from flint import arb, ctx

from check_degree_1229 import GROUP, N, PRIMES
from check_1229_order_358840 import J

FILE = Path(__file__).resolve().parents[1]/'data/degree-1229-four-consecutive.json'


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def digit(x, p):
    return int(p < 6*x < 2*p)-int(4*p < 6*x < 5*p)


def potential(a, lam, u, *, cap=396, grid=3072, target=966000, allowed=None):
    require(2*len(u) == grid and len(a) == 80 and lam >= 0, 'dimensions')
    ctx.prec = 96
    lower = [round(float((2*arb.pi()*i/grid).cos()*10**12))-1
             for i in range(grid)]
    for i, b in enumerate(lower):
        require(b <= (2*arb.pi()*i/grid).cos()*10**12 < b+3, 'cosine enclosure')
    v = [x+u[(i+1) % len(u)] if odd else 2*x
         for i, x in enumerate(u) for odd in (0, 1)]
    minimum = 10**12
    for i in range(grid):
        x = 2*i+1
        digits = [digit((x << j) % (2*grid), 2*grid) for j in range(7)]
        if allowed is None:
            skip = list(map(abs, digits[:5])) == [1, 0, 0, 0, 0]
        else:
            skip = allowed(digits)
        if skip:
            continue
        for j in (i, i+1):
            cosine = sum(c*(lower[j*k % grid]+(3 if c < 0 else 0))
                         for k, c in zip(range(1, 160, 2), a))
            minimum = min(minimum, cosine//10**12 + lam*(N*abs(digits[0])-cap)//N
                          + (v[j % grid]-v[2*j % grid])//2)
    loss = sum(abs(c)*k*k for k, c in zip(range(1, 160, 2), a))*5//grid**2+1
    print('Endpoints', minimum, 'interpolation loss at most', loss)
    require(minimum-loss >= target, 'interpolation bound')


def moments(a):
    # Work with twice the real cosine polynomial.
    f = {sign*k: c for k, c in zip(range(1, 160, 2), a) for sign in (-1, 1)}
    pairs = Counter()
    for i, x in f.items():
        for j, y in f.items():
            pairs[i+j] += x*y
    high = {k << i: x for i in range(1, 25) for k, x in f.items()}
    cross = sum(b*sum(x*high.get(-s-i, 0) for i, x in high.items())
                for s, b in pairs.items() if s)
    second = N*pairs[0]
    moment = N*sum(x*x for x in pairs.values())+6*comb(N, 2)*pairs[0]**2+6*N*cross
    return second, moment


def fourth(a):
    second, moment = moments(a)
    threshold = 2*N*966000
    require(threshold**2 > second > 0 and moment > second**2, 'moment range')
    require((moment-second**2)*10**7 < 404*(threshold**2-second)**2, 'tail')
    require((396*J-10**7) > 2*N*10**7*97000000000000, 'collision count')
    print('Second and fourth moments', second, moment)


def known(p, j, offsets=(0, 1, 2, 3)):
    # Digits are ordered from high exponents to low exponents.
    d = [digit(j*pow(2, i-1, p) % p, p) for i in range(N)]
    target = j*(GROUP//p)
    value = lambda: sum(c << (N-1-i) for i, c in enumerate(d)) % GROUP
    require(value() == target, 'signed expansion')
    for sign in (1, -1):
        for i in range(N):
            if d.count(sign) <= 198:
                break
            k, l = (i+1) % N, (i+2) % N
            if (d[i], d[k], d[l]) == (-sign, 0, sign):
                d[i], d[k], d[l] = 0, -sign, -sign
    for i, c in enumerate(d.copy()):
        k = (i-1) % N
        if c and not d[k] and d.count(-c) < 198:
            d[k], d[i] = c, -c
    require(value() == target and d.count(1) == d.count(-1) == 198, 'known pair')
    gap = next(i for i in range(N) if not any(d[(i+t) % N] for t in offsets))
    print('Known multiplier', j, 'deletion pattern starts at', gap)


def main():
    a, lam, u = json.loads(FILE.read_text())
    require(len(a) == 80 and all(type(x) is int for x in a+[lam]+u), 'certificate')
    potential(a, lam, u)
    fourth(a)
    for p, j in zip(PRIMES, (1, 11, 3, 1), strict=True):
        known(p, j)


if __name__ == '__main__':
    main()
