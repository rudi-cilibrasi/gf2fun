"""Verify the 199-conjugate criterion and its joint error bound."""
import argparse
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json
from math import gcd

from flint import arb, ctx, fmpz
import check_1229_asymmetric as asym
import check_1229_balanced_200 as base
from check_1229_balanced_202 import A, cells, evaluate
from check_1229_collision_ranks import root_product_polynomial, sqrt_upper
from check_1229_cubic_failure import modular_product
from check_1229_sparse_exponents import representatives
from check_degree_1229 import N, COFACTOR, PRIMES, GROUP
from check_factor_base import DATA

FILE = DATA / "degree-1229-balanced-199.json"
EXTRA = DATA / "degree-1229-extra-frequencies.json"
FREQ = tuple(range(1,68,2))
MATRIX = ((57650,-7449,-7449),(-7449,6713,1160),(-7449,1160,6713))


def regions():
    yield 0, F(0), 0, False
    for j, s, t in [(1, 1, F(16,15)), (2, -1, F(5681,1200)),
                    (3, -1, F(5681,1200)), (1, -1, F(37,6))]:
        for z in (-1, 1):
            yield j, t, s*z, z == 1


def interval(q):
    return arb(q.numerator)/q.denominator


def error(direction, v, frequencies=FREQ, *, n=N, cutoffs=(2**20, 2**34, base.FLOOR), variation_bound=10**7):
    g,h = cells()
    assert h[0] == h[-1]  # Reflection agrees at the only grid point on a cell boundary.
    a,b,c = direction
    row = [F(a*x,480)+F(b*y+c*z,1200) for x,y,z in zip(g,h,h[::-1])]
    assert all(x == -y for x,y in zip(row[:48],row[48:]))
    V = sum(abs(x-row[i-1]) for i,x in enumerate(row))
    residual = interval(sum(x*x for x in row)/96)
    height = max(map(abs,row))
    variation = interval(V)
    for k in frequencies:
        w = 2*k*arb.pi()
        re = im = arb(0)
        for i, x in enumerate(row):
            u, t = w*i/96, w*(i+1)/96
            re += interval(x)*(t.sin()-u.sin())/w
            im += interval(x)*(t.cos()-u.cos())/w
        r,s = [sum(F(q*v[k][j][l],base.SCALE) for j,q in enumerate(direction,1))
               for l in (0,1)]
        height += 2*(abs(r)+abs(s))
        variation += 2*w*interval(abs(r)+abs(s))
        residual += 2*(interval(r*r+s*s)-2*(interval(r)*re+interval(s)*im))
    assert 2*interval(height)*variation < variation_bound
    e = F(int(float(n*residual)*10**9)+1,10**9)
    assert 0 < n*residual < interval(e)
    B,R,J = cutoffs
    assert max(frequencies) < B < R and 2*R*R < J and 8*R < J
    limit = (sqrt_upper(e+F(variation_bound*n,J))
             + V/6*sqrt_upper(F(n,B)+F(4*n*n,B*B))
             + n*V*sqrt_upper(F(1,36*R)+F(3,J)))**2
    print("Energy, variation and bound", float(e), V, float(limit))
    return limit


def penalty(scale, cost):
    for i in range(3):
        m = [[x*scale for x in row] for row in MATRIX]
        m[i][i] -= cost[int(i > 0)]*100000
        base.definite(m)
    u,t,_ = MATRIX[0]
    _,v,w = MATRIX[1]
    b = F(t,u)
    weights = (u, F(v+w,2)-t*b, F(v-w,2))
    assert min(weights) > 0
    directions = [(1,b,b),(0,1,1),(0,1,-1)]
    vec = base.vector(FREQ)
    bounds = [error(d,vec) for d in directions]
    assert all(z < F(k,10**9) for z,k in zip(bounds,(2015512,42592541,33259559)))
    return sum(q*z for q,z in zip(weights,bounds))/100000


def verify():
    scale, poly, cost, rows = json.loads(FILE.read_text())
    assert scale > 0 and len(cost) == 2 and min(cost) > 0
    for reg, (high, low) in zip(regions(), rows, strict=True):
        base.definite(high)
        if reg[0]:
            base.definite(low)
        assert base.expand(high,base.HIGH) == asym.target(poly,cost,reg,scale,low)
    moments = asym.moments(FREQ,2810917,25567)
    expectation = sum(x*moments[k] for k,x in zip(asym.MON,poly,strict=True))/scale
    bound = penalty(scale,cost)
    lower = expectation-bound
    print("Expectation, penalty and lower bound", float(expectation),float(bound),float(lower))
    assert expectation > F(362393,10**8) and bound < F(335211,10**8)
    assert lower > F(2718,10**7)
    assert (F(2718,10**7)*base.FLOOR-1)/2 > 166*10**15
    assert 166*10**15*(N-3*398) > N*47*10**14
    assert 166*10**15*18 > N*24*10**14
    base.known_primes()
    p = PRIMES[1]
    digits = []
    for i in range(N):
        x = 11*pow(2,i,p) % p
        digits.append(int(p < 6*x < 2*p)-int(4*p < 6*x < 5*p))
    assert digits.count(1) == digits.count(-1) == 198
    value = sum(d << ((N-2-i) % N) for i,d in enumerate(digits)) % GROUP
    assert value == 11*(GROUP//p) and value.bit_count() == 609


def points():
    import gmpy2

    def key(x):
        return int(gmpy2.powmod(x, 2*N, COFACTOR))

    def quadratic(freq):
        return {key((a << i)+s*b) for a in freq for b in freq
                for i in range(N//2+1) for s in (-1, 1)}

    d = {key(x) for x in representatives(3)}
    e = quadratic(A)
    f = quadratic(FREQ)
    assert e <= f and len(f) == 1405459 and len(d & f) == 25567
    new, old = sorted(f-(e|d)), sorted(e|d)
    assert len(new) == 308429 and len(old) == 2072290
    return new, old


def check_products(replay):
    internal, cross = json.loads(EXTRA.read_text())
    pairs = list(combinations_with_replacement(range(5),2))
    assert [(i,j) for i,j,_ in internal] == pairs
    assert len(cross) == 36
    assert all(0 < v < COFACTOR and gcd(v, COFACTOR) == 1
               for v in [x for i,j,x in internal]+cross)
    if replay:
        new, old = points()
        for i,j,z in internal:
            assert evaluate((i,j,new[i::5],new[j::5])) == [i,j,z]
        m = fmpz(COFACTOR)
        poly = root_product_polynomial(list(map(fmpz,new)),m)
        for i,z in enumerate(cross):
            values = poly.multipoint_evaluate(list(map(fmpz,old[i::36])))
            assert modular_product(values,m) == z


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    verify()
    check_products(args.replay)
