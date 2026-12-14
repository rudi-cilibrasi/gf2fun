"""Verify the degree-1229 disjoint product test with exact mixed moments and Gram matrices.

Prior separation checks are check_1229_balanced_202.py --replay and
check_1229_sparse_exponents.py --weight 3. This checker uses their results.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import json
from math import comb

from flint import ctx

from check_1229_balanced_202 import A, cells, coefficients
from check_1229_balanced_203 import known_primes
from check_1229_floor_70 import FLOOR
from check_degree_1229 import N
from check_factor_base import DATA

SCALE = 5000000
ZERO = (0,)*5
FILE = DATA / "degree-1229-balanced-200.json"


def add(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def unit(i):
    return tuple(int(j == i) for j in range(5))


def powers(k):
    for p in combinations_with_replacement(range(5), k):
        yield tuple(p.count(j) for j in range(5))


def harmonic(k):
    return [(k-j, 0, 0, 0, j) for j in range(k+1)]


MON = [p for k in range(5) for p in powers(k)] + harmonic(5) + harmonic(6)
HIGH = [p for p in MON if sum(p) <= 2] + harmonic(3)
LOW = [p for p in MON if sum(p) <= 1] + harmonic(2)


def carry_moments():
    # Count labelled tuples of signed powers by their number of minus signs.
    d = Counter({(i, i, 0, 0): 1 for i in range(-6, 7)})
    for _ in range(N):
        out = Counter()
        for (start, carry, k, b), v in d.items():
            for r in range(carry % 2, 7-k, 2):
                for h in range(r+1):
                    out[start, (carry+r)//2-h, k+r, b+h] += v*comb(k+r,r)*comb(r,h)
        d = out
    ans = {}
    for k in range(1, 7):
        for t, p in enumerate(harmonic(k)):
            if t % 2:
                ans[p] = F(0)
                continue
            val = 0
            for a, b in product(range(k-t+1), range(t+1)):
                count = sum(d[i, i, k, a+b] for i in range(-6, 7))
                count, rem = divmod(count, comb(k, a+b))
                assert rem == 0
                val += (-1)**(t//2+b)*comb(k-t, a)*comb(t, b)*count
            ans[p] = F(val, 50**k)
    return ans


def vector(frequencies=A):
    ctx.prec = 128
    g, h = cells()
    c = coefficients(g, F(4,3), F(401,1000), F(414,1000), frequencies)
    d = coefficients(h, F(127,12), F(14583,1000), F(1518,100), frequencies)
    assert SCALE == 50*100000
    values = {}
    for a in frequencies:
        assert c[a][1] == 0
        for s in (1, -1):
            values[s*a] = [(100000*int(a == 1), 0), (c[a][0]*5, 0),
                           (2*d[a][0], 2*s*d[a][1]), (2*d[a][0], -2*s*d[a][1]),
                           (0, -s*100000*int(a == 1))]
    return values


def joint(v=None, labels=2189221, split=14):
    if v is None:
        v = vector()
    pairs = list(combinations_with_replacement(range(5), 2))
    # A slot holds the coefficients of all 15 quadratic monomials.
    slots = {a: [0]*30 for a in v}
    for i, a, b in product(range(split+1), v, v):
        if i == split:
            key = (a,b)
        else:
            t = a + (b << i)
            key = t//(t & -t) if t else 0
        row = slots.setdefault(key, [0]*30)
        for j, (u,w) in enumerate(pairs):
            for m,l in ([(u,w), (w,u)] if i else [(u,w)]):
                r, s = v[a][m]
                x, y = v[b][l]
                row[2*j] += r*x-s*y
                row[2*j+1] += r*y+s*x
    wide = N//2-split+1
    assert len(slots) + (wide-1)*len(v)**2 == labels
    moments = {ZERO: F(1), **{unit(i): F(0) for i in range(5)}}

    def set_value(indices, x):
        p = tuple(indices.count(j) for j in range(5))
        z = F(x, SCALE**len(indices))
        assert moments.setdefault(p, z) == z

    for j, (u,w) in enumerate(pairs):
        set_value((u,w), N*slots[0][2*j])
        for i in range(5):
            total = sum(row[2*j]*v[a][i][0] + row[2*j+1]*v[a][i][1]
                        for a, row in ((a,slots[a]) for a in v))
            set_value((u,w,i), N*total)
        for k in range(j+1):
            total = 0
            for key, row in slots.items():
                copies = wide if isinstance(key, tuple) else (1 if key else N)
                total += copies*(row[2*j]*row[2*k]+row[2*j+1]*row[2*k+1])
            set_value((u,w)+pairs[k], N*total)
    for p, z in carry_moments().items():
        assert moments.setdefault(p, z) == z
    assert set(moments) == set(MON)
    return moments


def regions():
    # dim, boundary, sign into half-space, quadratic penalty active
    yield 0, F(0), 0, False
    for j, s, t in [(1, 1, F(13,15)), (2, -1, F(5777,1200)),
                    (3, -1, F(5777,1200)), (1, -1, F(76,15))]:
        for z in (-1, 1):
            yield j, t, s*z, z == 1


def definite(a):
    # Integer Bareiss elimination. Pivots are leading principal minors.
    assert all(len(r) == len(a) for r in a)
    assert a == list(map(list,zip(*a)))
    prev = 1
    while a:
        p = a[0][0]
        assert p > 0
        out = []
        for row in a[1:]:
            line = []
            for x,y in zip(row[1:],a[0][1:]):
                z, rem = divmod(x*p-row[0]*y,prev)
                assert rem == 0
                line.append(z)
            out.append(line)
        a, prev = out, p


def expand(matrix, basis):
    assert len(matrix) == len(basis)
    answer = Counter()
    for i,p in enumerate(basis):
        for j,q in enumerate(basis):
            answer[add(p,q)] += matrix[i][j]
    return answer


def target(poly, cost, region, scale, low):
    j, t, s, active = region
    b = unit(j)
    d = Counter({k: -a for k,a in zip(MON,poly,strict=True)})
    if not j:
        d[ZERO] += scale
    else:
        if active:
            c = cost[int(j > 1)]
            d[ZERO] += c*t*t
            d[b] -= 2*c*t
            d[add(b,b)] += c
        for k,v in expand(low, LOW).items():
            d[k] += v*s*t
            d[add(k,b)] -= v*s
    return d


def verify():
    archive = json.loads(FILE.read_text())
    scale, poly, cost, rows = archive
    assert scale > 0 and len(cost) == 2 and min(cost) > 0
    for region, (high, low) in zip(regions(), rows, strict=True):
        definite(high)
        if region[0]:
            definite(low)
        assert expand(high, HIGH) == target(poly, cost, region, scale, low)
    values = joint()
    expectation = sum(x*values[k] for k,x in zip(MON,poly,strict=True))
    lower = (expectation-cost[0]*F(414,100000)-2*cost[1]*F(1518,62500))/scale
    print("Probability lower bound:", float(lower))
    assert lower > F(19713,10**7)
    assert (F(197,100000)*FLOOR-1)/2 > 12*10**17
    assert 12*10**17*(N-3*400) > 283*10**14*N
    known_primes()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    verify()
