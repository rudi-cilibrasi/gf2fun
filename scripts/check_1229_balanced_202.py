"""Balanced products at rank 202. Use --replay --workers 12 for the 36 products."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json
from math import comb, gcd

from flint import arb, ctx, fmpz

from check_1229_balanced_203 import D, barrier, certify, known_primes, moments
from check_1229_collision_ranks import (
    check_frequencies, root_product_polynomial, sqrt_upper,
)
from check_1229_cubic_failure import modular_product
from check_1229_floor_70 import FLOOR
from check_degree_1229 import COFACTOR, GROUP, N, PRIMES
from check_factor_base import DATA


A = (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29, 31, 33,
     35, 37, 39, 41, 43, 45, 47, 49, 53, 55, 57, 59, 61, 65, 67)
P = (-709942, 435547, 1742468, 460993, -232759, 16158843)
Q = (9982973, -22944, 38999, 31485, -32062, 2019476)
ARCHIVE = DATA / "degree-1229-balanced-202.json"


def cells():
    digit = [int(16 <= i < 32) - int(64 <= i < 80) for i in range(96)]
    # Quadrupling and multiplying by 16 are constant in digit on each cell.
    r = [int(d == -1 and digit[4*i % 96] == 1) for i, d in enumerate(digit)]
    s = [int(v and digit[16*i % 96] == 1) for i, v in enumerate(r)]
    assert sum(r) == 4 and sum(s) == 1
    raw = ([16-48*abs(d) for d in digit],
           [96*(int(d == 1)-r[i]-s[i])-11 for i, d in enumerate(digit)])
    corrections = ([0]*16 + [-32]*16 + [0]*16,
                   [0]*8 + [-30]*6 + [-54]*2 + [22]*12 + [-38]*3 + [-86] + [0]*16)
    rows = []
    for f, u in zip(raw, corrections):
        row = [v + u[i//2] - u[i % 48] for i, v in enumerate(f)]
        assert row[48:] == [-v for v in row[:48]] and max(map(abs, row)) < 144
        rows.append(row)
    return rows


def exchange(digits, sign):
    n = len(digits)
    pairs = []
    for i in range(n):
        if digits[i] == -sign and digits[(i+2) % n] == sign:
            pairs.append((i, 2 if digits[(i+4) % n] == sign else 1))
    changed = set()
    for i, length in pairs:
        for k in range(2*length+1):
            j = (i+k) % n
            assert j not in changed
            changed.add(j)
            if k == 0:
                digits[j] = 0
            else:
                digits[j] = -sign if k % 2 or k == 2*length else 0
    return sum(length for _, length in pairs)


def pad(word, sign):
    # Digits run from high to low, so the next higher slot is i-1.
    i = next(i for i, a in enumerate(word) if a == -sign and not word[i-1])
    word[i-1], word[i] = -sign, sign


def value(word):
    n = len(word)
    return sum(d << ((n-2-i) % n) for i, d in enumerate(word)) % (2**n-1)


def witnesses():
    # Independently construct disjoint 202-sets for the four known primes.
    for p, expected in zip(PRIMES, (234, 226, 253, 291), strict=True):
        digits = []
        for i in range(N):
            r = 6*pow(2, i, p)
            digits.append(int(p < r < 2*p)-int(4*p < r < 5*p))
        sign = 1 if sum(digits) >= 0 else -1
        for i in range(N):
            if digits.count(sign) <= 202:
                break
            if digits[i] == -sign and digits[(i+2) % N] == sign and not digits[(i+1) % N]:
                digits[i] = 0
                digits[(i+1) % N] = digits[(i+2) % N] = -sign
        for s in (-1, 1):
            while digits.count(s) < 202:
                pad(digits, s)
            assert digits.count(s) == 202
        assert value(digits) == GROUP//p
        support = sum(1 << i for i, d in enumerate(digits) if d)
        shifts = [((support << i) | (support >> (N-i))) & GROUP for i in range(N)]
        # By translation, one forbidden position may be fixed at zero.
        minimum = N-max((support | x | y).bit_count()
                        for i, x in enumerate(shifts) for y in shifts[i+1:])
        assert minimum == expected >= 17
        print(p, "minimum allowed rotations for three deletions", minimum)


def small_cycles():
    for n in range(5, 14):
        m = 2**n-1
        for j in range(1, m):
            if (3*j) % m == 0:
                continue
            indices = [96*(j*2**i % m)//m for i in range(n)]
            word = [int(16 <= i < 32) - int(64 <= i < 80) for i in indices]
            for sign in (-1, 1):
                digits = word.copy()
                count = exchange(digits, sign)
                assert value(digits) == j and digits.count(sign) == word.count(sign)-count
                assert digits.count(0) == word.count(0)
                b = j.bit_count()
                assert min(b, n-b) >= n-word.count(0)
                for side in (sign, -sign):
                    target = b if side == 1 else n-b
                    while digits.count(side) < target:
                        pad(digits, side)
                        assert value(digits) == j
                assert 0 not in digits


def coefficients(row, variation, energy, limit, frequencies=A):
    assert sum(abs(v-row[i-1]) for i, v in enumerate(row)) == 48*variation
    residual = sum(arb(v)**2 for v in row)/(96*48**2)
    terms = {}
    for k in frequencies:
        w = 2*k*arb.pi()
        re = im = arb(0)
        for i, v in enumerate(row):
            a, b = w*i/96, w*(i+1)/96
            re += v*(b.sin()-a.sin())/(48*w)
            im += v*(b.cos()-a.cos())/(48*w)
        u, v = (round(float(x*D)) for x in (re, im))
        assert abs(re*D-u) < arb("0.5") and abs(im*D-v) < arb("0.5")
        assert u*u+v*v < D**2
        terms[k] = u, v
        residual += 2*(arb(u*u+v*v)/D**2-2*(u*re+v*im)/D)
    assert N*residual < arb(energy.numerator)/energy.denominator
    b, r = 2**20, 2**34
    assert 2*r*r < FLOOR and r < FLOOR//8
    err = (sqrt_upper(energy+F(10**7*N, FLOOR))
           + variation/6*sqrt_upper(F(N,b)+F(4*N*N,b*b))
           + N*variation*sqrt_upper(F(1,36*r)+F(3,FLOOR)))
    assert err**2 < limit
    return terms


def probabilities():
    ctx.prec = 128
    g, h = cells()
    keys = set()
    total = -2
    for row, variation, energy, limit, d, t, numbers, mult in (
            (g, F(4,3), F(401,1000), F(414,1000), 10, F(7,15), P, 1),
            (h, F(127,12), F(14583,1000), F(1518,100), -25, F(-5969,1200), Q, 2)):
        terms = coefficients(row, variation, energy, limit)
        values = moments(terms, keys)
        poly, cost = barrier(t, numbers)
        assert cost > 0
        if mult == 1:
            upper = F(64, 15)
            q = [-x for x in poly]
            certify(q, upper, 1)
            q[0] += cost*upper**2
            q[1] -= 2*cost*upper
            q[2] += cost
            certify(q, upper, -1)
        lower = sum(v*c/d**i for i, (v,c) in enumerate(zip(values, poly)))-cost*limit/d**2
        print("Moments and probability bound", [float(v) for v in values], float(lower), flush=True)
        assert lower > (F(24353,10**6) if mult == 1 else F(989458,10**6))
        total += mult*lower
    assert total > F(3269,10**6) and (FLOOR*F(3269,10**6)-1)/2 > 2*10**18
    points = sorted({x*x % COFACTOR for x in keys})
    assert len(points) == 1094611 and points[0] == 0 and len(keys) == 2*len(points)-1
    return points


def evaluate(job):
    i, j, left, right = job
    modulus = fmpz(COFACTOR)
    poly = root_product_polynomial(list(map(fmpz, left)), modulus)
    if i == j:
        poly = poly.derivative()
    return [i, j, modular_product(poly.multipoint_evaluate(list(map(fmpz, right))), modulus)]


def main():
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    args = parser.parse_args()
    assert check_frequencies(False) == 2**20
    known_primes()
    for p in PRIMES:
        b = (GROUP//p).bit_count()
        assert min(b, N-b) >= 368
    witnesses()
    assert 2*10**18*comb(825, 412) > 2**880
    assert 2*10**18*17 > 276*10**14*N
    small_cycles()
    points = probabilities()
    rows = json.loads(ARCHIVE.read_text())
    indices = list(combinations_with_replacement(range(8), 2))
    assert [(i, j) for i, j, _ in rows] == indices
    assert all(0 < v < COFACTOR and gcd(v, COFACTOR) == 1 for _, _, v in rows)
    if args.replay:
        with ProcessPoolExecutor(args.workers) as pool:
            blocks = [points[i::8] for i in range(8)]
            jobs = ((i, j, blocks[i], blocks[j]) for i, j in indices)
            assert list(pool.map(evaluate, jobs)) == rows
    print("Verified more than 2e18 balanced pairs at rank 202.")


if __name__ == "__main__":
    main()
