"""Check the 396-term signed relation and the two fixed windows."""
from fractions import Fraction as F
import json
from math import comb

import check_1229_balanced_200 as base
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA

FILE = DATA / "degree-1229-signed-windows.json"
HIGH = [k for k in base.HIGH if not any(k[2:])]
LOW = [k for k in base.LOW if not any(k[2:])]
MON = [k for k in base.MON if not any(k[2:])]


def regions():
    yield 0, F(0), 0, False
    for sign in (-1, 1):
        yield 1, F(19,15), sign, sign == 1


def target(poly, cost, region, scale, low):
    v = dict(zip(MON, poly, strict=True))
    expanded = [v.get(k, 0) for k in base.MON]
    padded = [[low[LOW.index(i)][LOW.index(j)] if i in LOW and j in LOW else 0
               for j in base.LOW] for i in base.LOW] if low else []
    return base.target(expanded, [cost[0]], region, scale, padded)


def check_windows(word):
    n = len(word)
    m = n//2
    w = sum(map(abs, word))
    k = (w+1)//2
    assert 0 < w <= m
    f = sum(map(abs, word[:m]))
    for i in range(n):
        g = f-abs(word[i])+abs(word[(i+m) % n])
        if f < k <= g:
            row = word[i:]+word[:i]
            assert row[0] == row[m-1] == row[m+1] == 0 and abs(row[m]) == 1
            assert sum(map(abs, row[1:m-1])) == k-1
            assert sum(map(abs, row[m+2:])) == w-k
            return
        f = g
    raise AssertionError("missing crossing")


def verify():
    scale, poly, cost, rows = json.loads(FILE.read_text())
    assert scale > 0 and len(cost) == 1 and cost[0] > 0
    for reg, (high, low) in zip(regions(), rows, strict=True):
        base.definite(high)
        if reg[0]:
            base.definite(low)
        assert base.expand(high, HIGH) == target(poly, cost, reg, scale, low)
    moments = base.joint()
    lower = (sum(x*moments[k] for k,x in zip(MON, poly, strict=True))
             - cost[0]*F(414,100000))/scale
    assert lower > F(6359,10**8)
    print("Probability lower bound", float(lower))
    assert (F(63,10**6)*base.FLOOR-1)/(2*N) > 31*10**12
    for p, j, w in zip(PRIMES, (1,11,1,1), (390,396,383,342), strict=True):
        word = [0]*N
        for i in range(N):
            x = j*pow(2,i,p) % p
            word[(N-2-i) % N] = int(p < 6*x < 2*p)-int(4*p < 6*x < 5*p)
        assert sum(d << i for i,d in enumerate(word)) % GROUP == j*(GROUP//p)
        assert sum(map(abs, word)) == w
        assert not any(d and word[i-1] for i,d in enumerate(word))
        check_windows(word)
    for n in range(5, 18, 2):
        for x in range(1, 1 << n):
            if not x & (x << 1 | x >> (n-1)):
                check_windows([(x >> i) & 1 for i in range(n)])
    for length, limit in ((612,197), (613,198)):
        count = sum(comb(length-k+1,k)*2**k for k in range(limit+1))
        assert count < 2**(length-2)
        print(length, limit, count.bit_length())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    verify()
