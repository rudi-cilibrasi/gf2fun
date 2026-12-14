"""Check the two-sided product bound at rank 203.

Use --replay to repeat the new derivative product. The earlier short
frequency check is check_1229_collision_ranks.py --frequencies.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from math import comb, gcd

from flint import arb, ctx, fmpz
from gmpy2 import mpz, powmod

from check_1229_collision_ranks import (
    check_frequencies, check_small_cycles, check_step_function, derivative_product, sqrt_upper,
)
from check_1229_floor_70 import FLOOR
from check_degree_1229 import N, COFACTOR, GROUP, PRIMES

D = 100000
C = mpz(COFACTOR)
H = [powmod(2, i, C) for i in range(N)]
DERIVATIVE = int(
    "408203728482075822939616168969088618408766499593741299251134185088885740"
    "128937762139340987753144025325572028294260120266348692762992210448354380"
    "343105214499751633989706949499490881931456396781116950203518638592546910"
    "44357501084971162741644369119575983453832116617918260974511452177619"
)


def cells():
    mid = [int(8 <= i < 16) for i in range(24)]
    w = [4-8*mid[i]-4*mid[2*i % 24] for i in range(24)]
    h = [1, 1, 7, 7, 9, 9, 9, 21, -1, -1, -1, -1]
    return w, h+[-x for x in h]


def approximate(row, variation, residual):
    if (row[12:] != [-x for x in row[:12]] or max(map(abs, row)) > 21
            or sum(abs(x-row[i-1]) for i,x in enumerate(row)) != 12*variation):
        raise ValueError("wrong step function")
    terms = {}
    energy = sum(arb(x)**2 for x in row)/(24*144)
    for k in range(1, 24, 2):
        w = arb.pi()*2*k
        re = im = arb(0)
        for i, v in enumerate(row):
            a, b = w*i/24, w*(i+1)/24
            re += v*(b.sin()-a.sin())/(12*w)
            im += v*(b.cos()-a.cos())/(12*w)
        u, v = (int(round(float(x*D))) for x in (re, im))
        if not (abs(re*D-u) < arb("0.5") and abs(im*D-v) < arb("0.5")):
            raise ArithmeticError("ambiguous rounding")
        terms[k] = u, v
        energy += 2*(arb(u*u+v*v)/D**2-2*(u*re+v*im)/D)
    if not N*energy < arb(residual.numerator)/residual.denominator:
        raise ArithmeticError("large continuous residual")
    return terms


def moments(terms, keys):
    # Exact Gaussian integer arithmetic. Each entry at a nonzero key
    # is per frequency. At key zero the full coefficient is n times larger.
    coeff = defaultdict(lambda: [0, 0])

    def add(x, re, im):
        v = int(powmod(x, N, C))
        keys.add(v)
        keys.add((-v) % COFACTOR)
        for t, z in ((v, im), ((-v) % COFACTOR, -im)):
            coeff[t][0] += re
            coeff[t][1] += z

    second = third = 0
    for a, (u, v) in terms.items():
        second += 2*N*(u*u+v*v)
        for b, (s, t) in terms.items():
            for x in H:
                add(a+b*x, u*s-v*t, u*t+v*s)
                add(a-b*x, u*s+v*t, v*s-u*t)
    if coeff[0] != [second//N, 0]:
        raise ArithmeticError("constant coefficient mismatch")
    for a, (u, v) in terms.items():
        key = pow(a, N, COFACTOR)
        keys.update((key, (-key) % COFACTOR))
        s, t = coeff[key]
        third += 2*N*(s*u+t*v)
    fourth = second**2+N*sum(x*x+y*y for k,(x,y) in coeff.items() if k)
    return [1, 0, F(second,D**2), F(third,D**3), F(fourth,D**4)]


def error(variation, energy, limit):
    b, r = 2**20, 2**34
    if not (2*r*r < FLOOR and r < FLOOR//8):
        raise ArithmeticError("unsafe cutoff")
    first = sqrt_upper(energy+F(10**6*N, FLOOR))
    middle = variation/6*sqrt_upper(F(N,b)+F(4*N*N,b*b))
    last = N*variation*sqrt_upper(F(1,36*r)+F(3,FLOOR))
    if (first+middle+last)**2 >= limit:
        raise ArithmeticError("inadequate residual bound")


def certify(poly, t, sign):
    # (1-u)^4 f(t +/- u/(1-u)) in the degree-four Bernstein basis.
    values = [sum(poly[i]*comb(i,k)*t**(i-k) for i in range(k,5))
              *sign**k/comb(4,k) for k in range(5)]

    def positive(row, depth):
        if min(row) >= 0:
            return depth
        if depth >= 20 or min(row[0], row[-1]) < 0:
            raise ArithmeticError('negative or inconclusive Bernstein coefficients')
        left, right = [], []
        while row:
            left.append(row[0])
            right.append(row[-1])
            row = [(a+b)/2 for a,b in zip(row,row[1:])]
        return max(positive(left,depth+1), positive(right[::-1],depth+1))
    return positive(values, 0)


def barrier(t, nums):
    *p, cost = [F(x, 10**7) for x in nums]
    f = [-a for a in p]
    g = f.copy()
    g[0] += 1
    h = f.copy()
    h[0] += cost*t*t
    h[1] -= 2*cost*t
    h[2] += cost
    print("Bernstein subdivision depths", [certify(poly, t, s)
                                            for poly, s in [(f, -1), (g, 1), (h, 1)]])
    return p, cost


P1 = (-752587, 1359421, 2671808, 387436, -401119, 13152505)
P2 = (9973208, -53435, 53265, 81714, -61486, 2688476)


def known_primes():
    sizes = [(566, 195, 195), (580, 200, 199), (571, 192, 191), (523, 171, 171)]
    for p, expected in zip(PRIMES, sizes, strict=True):
        value, rem = divmod(GROUP, p)
        if rem or not 0 < value < GROUP:
            raise ArithmeticError("invalid prime divisor")
        orbit = [pow(2, i, p) for i in range(N)]
        digits = [int(p < 6*r < 2*p)-int(4*p < 6*r < 5*p) for r in orbit]
        positions = [(N-2-i) % N for i in range(N)]
        majority = 1 if sum(digits) >= 0 else -1
        starts = [i for i in range(N) if digits[i] == -majority
                  and digits[(i+2) % N] == majority]
        for i in starts[:abs(sum(digits))//2]:
            digits[i] = 0
            digits[(i+1) % N] = digits[(i+2) % N] = -majority
        pos, neg = [sum(1 << k for d, k in zip(digits, positions) if d == sign)
                    for sign in (1, -1)]
        light = min(value.bit_count(), (GROUP-value).bit_count())
        sides = sorted((pos.bit_count(), neg.bit_count()), reverse=True)
        if ((pos-neg) % GROUP != value or pos & neg or (light, *sides) != expected
                or light > 585 or sides[0] > 203):
            raise ArithmeticError("invalid short relation for a known prime")
    print("Both tests verified at j=1 for the four known primes.")


def check(args):
    ctx.prec = 128
    known_primes()
    check_step_function()
    check_small_cycles()
    if check_frequencies(False) != 2**20:
        raise ArithmeticError("incorrect frequency range")
    keys = set()
    for row, variation, energy, limit, scale, threshold, nums, minimum in (
            (cells()[0], F(4,3), F(116,100), F(123,100), 10, F(4,15), P1, F(527,10000)),
            (cells()[1], F(7), F(234,10), F(25), -25, F(-104,25), P2, F(9774,10000))):
        terms = approximate(row, variation, energy)
        error(variation, energy, limit)
        values = moments(terms, keys)
        poly, cost = barrier(threshold, nums)
        lower = sum(F(x)*p/scale**k for k,(x,p) in enumerate(zip(values,poly)))-cost*limit/scale**2
        print([float(x) for x in values], float(lower))
        if cost < 0 or lower <= minimum:
            raise ArithmeticError("minorant insufficient")
    points = {v*v % COFACTOR for v in keys}
    if (len(points) != 175501 or 0 not in points or len(keys) != 2*len(points)-1
            or gcd(DERIVATIVE, COFACTOR) != 1):
        raise ArithmeticError("signed keys are not separated")
    if args.replay and derivative_product(list(map(fmpz, sorted(points))), fmpz(COFACTOR)) != DERIVATIVE:
        raise ArithmeticError("incorrect derivative product")
    if (FLOOR*F(75,10000)-1)/2 <= 45*10**17:
        raise ArithmeticError("too few pairs")
    print("More than 4.5e18 unordered pairs at rank 203.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    check(parser.parse_args())
