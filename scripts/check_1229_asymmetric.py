"""Exact 199-versus-200 collision proof. Use --replay to repeat cross products."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import json
from math import gcd, prod

import check_1229_balanced_200 as base
from check_1229_balanced_202 import A, evaluate
from check_1229_sparse_exponents import representatives
from check_degree_1229 import N, COFACTOR
from check_factor_base import DATA

FILE = DATA / "degree-1229-asymmetric.json"
CROSS = DATA / "degree-1229-fifth-products.json"
MON = [a for a in base.MON if sum(a) <= 4] + [
    a for a in base.powers(5) if a[0]+a[4] >= 3] + base.harmonic(6)


def triples(width=26):
    # Coefficients at 4r for three signed powers with exponents in [0,width-1].
    terms = [(s << j, s) for j in range(width) for s in (1, -1)]
    table = {}
    for t in product(terms, repeat=3):
        r = sum(x for x, s in t)
        if r % 4:
            continue
        row = table.setdefault(r//4, [0]*4)
        for k in range(4):
            row[k] += prod(s for x, s in t[:k])
    # For unit targets include cancelling pairs outside the window.
    for sign in (-1, 1):
        for q in range(3):
            for s in (-1, 1):
                t = [s, -s]
                t.insert(q, sign)
                for k in range(4):
                    table[sign][k] += (N-width)*prod(t[:k])
    # At frequency zero use one copy per rotation.
    assert all(x % (width-1) == 0 for x in table[0])
    table[0] = [x//(width-1) for x in table[0]]
    return table


def moments(frequencies=A, labels=2189221, shared=23148, split=14, width=26):
    v = base.vector(frequencies)
    values = base.joint(v, labels, split)
    table = triples(width)
    pairs = list(combinations_with_replacement(range(5), 2))
    acc = Counter()
    seen = set()
    for i, a, b in product(range(split+1), v, v):
        r = a + (b << i)
        r = r//(r & -r) if r else 0
        if r not in table:
            continue
        seen.add((a,b) if i == split else r)
        factor = N*(N//2-split+1 if i == split else (1 if r else N))
        for u, w in pairs:
            for l, m in ([(u,w), (w,u)] if i else [(u,w)]):
                x, y = v[a][l]
                z, t = v[b][m]
                real, imag = x*z-y*t, x*t+y*z
                for k, c in enumerate((real, -imag, -real, imag)):
                    acc[u,w,k] += factor*c*table[r][k]
    matches = sum(N//2-split+1 if isinstance(r, tuple) else 1 for r in seen)
    assert matches == 2*shared+1, matches
    for (u,w,k), val in acc.items():
        indices = (u,w)+(0,)*(3-k)+(4,)*k
        p = tuple(indices.count(i) for i in range(5))
        z = F(val, base.SCALE**2 * 50**3)
        assert values.setdefault(p, z) == z
    assert set(values) == set(MON)
    return values


def regions():
    yield 0, F(0), 0, False
    for j, s, t in [(1, 1, F(29,30)), (2, -1, F(5681,1200)),
                    (3, -1, F(5681,1200)), (1, -1, F(91,15))]:
        for z in (-1, 1):
            yield j, t, s*z, z == 1


def target(poly, cost, region, scale, low):
    out = base.target([0]*len(base.MON), cost, region, scale, low)
    out.subtract(dict(zip(MON, poly, strict=True)))
    return out


def verify():
    scale, poly, cost, rows = json.loads(FILE.read_text())
    assert scale > 0 and len(cost) == 2 and min(cost) > 0
    for region, (high, low) in zip(regions(), rows, strict=True):
        base.definite(high)
        if region[0]:
            base.definite(low)
        assert base.expand(high, base.HIGH) == target(poly, cost, region, scale, low)
    values = moments()
    expectation = sum(x*values[k] for k,x in zip(MON, poly, strict=True))
    lower = (expectation-cost[0]*F(414,100000)-2*cost[1]*F(1518,62500))/scale
    print("Probability lower bound", float(lower))
    assert lower > F(22997,10**7)
    assert (F(2299,10**6)*base.FLOOR-1)/2 > 14*10**17
    assert 14*10**17*(N-3*399) > 36*10**15*N
    base.known_primes()


def jobs():
    import gmpy2

    def key(x):
        return int(gmpy2.powmod(x, 2*N, COFACTOR))

    cubic = {key(x) for x in representatives(3)}
    quadratic = {key((a << i)+s*b) for i in range(N//2+1)
                 for a in A for b in A for s in (1, -1)}
    assert len(cubic) == 1000827 and len(quadratic) == 1094611
    assert len(cubic & quadratic) == 23148
    left = sorted(cubic-quadratic)
    right = sorted(quadratic)
    for i, j in product(range(12), repeat=2):
        yield i, j+12, left[i::12], right[j::12]


def check_products(workers):
    rows = json.loads(CROSS.read_text())
    assert [(i,j) for i,j,_ in rows] == list(product(range(12), range(12,24)))
    assert all(0 < x < COFACTOR and gcd(x,COFACTOR) == 1 for _,_,x in rows)
    if workers:
        with ProcessPoolExecutor(workers) as pool:
            # Bound the number of lists queued for serialization.
            from itertools import islice
            tasks = jobs()
            for start in range(0, len(rows), workers):
                assert list(pool.map(evaluate, islice(tasks, workers))) == rows[start:start+workers]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    assert args.workers >= 1
    check_products(args.workers if args.replay else 0)
    verify()
