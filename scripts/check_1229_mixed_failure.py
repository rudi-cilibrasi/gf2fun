"""Mixed fourth moments for short product-one subsets of conjugates.

Use --replay to recompute the new derivative and cross products and
--workers to split the blocks across processes. Earlier product replays
are in check_1229_cubic_failure.py and check_1229_collision_ranks.py.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import partial
from itertools import combinations_with_replacement, product
import json
from math import gcd, prod

from flint import fmpz
from gmpy2 import mpz, powmod

from check_1229_collision_ranks import check_frequencies, derivative_product, sqrt_upper
from check_1229_cubic_failure import check_archive, cross_product
from check_1229_floor_70 import FLOOR
from check_degree_1229 import COFACTOR, N
from check_factor_base import DATA

ARCHIVE = DATA / "degree-1229-mixed-frequencies.json"
CUTS = {1: 8192, 3: 1536, 5: 256}
C = mpz(COFACTOR)
H = [powmod(2, k, C) for k in range(N)]


def pair(a, b, n=N, modulus=C, orbit=H):
    """Coefficients for -4 P_a P_b in the real orbit sums."""
    d = Counter()
    for x in orbit:
        t = x*b
        d[int(powmod(a+t, 2*n, modulus))] += 1
        d[int(powmod(a-t, 2*n, modulus))] -= 1
    return d


def dot(a, b, n=N):
    """Sixteen times the mixed fourth moment, including the constant orbit."""
    return 2*n*(sum(y*b.get(k, 0) for k, y in a.items())+(2*n-1)*a[0]*b[0])


PAIRS = {ij: pair(*ij) for ij in combinations_with_replacement(CUTS, 2)}
BASE = set().union(*PAIRS.values())


def small():
    for n, p in [(5, 31), (7, 127), (11, 23), (11, 89)]:
        orbit = [pow(2, k, p) for k in range(n)]
        for a, b, c, d in product((1, 3, 5), repeat=4):
            # Constant coefficient of four factors sum_h (X^ah-X^-ah).
            v = [1]+[0]*(p-1)
            for t in (a, b, c, d):
                v = [sum(v[(j-t*h) % p]-v[(j+t*h) % p] for h in orbit)
                     for j in range(p)]
            if dot(pair(a, b, n, p, orbit), pair(c, d, n, p, orbit), n) != v[0]:
                raise ArithmeticError("small convolution mismatch")


def block(row, replay):
    _, a, lo, hi, size, residue = row
    more = set()
    sums = Counter()
    for t in range(lo, hi, 2):
        d = pair(t, a)
        more.update(d)
        for bc, v in PAIRS.items():
            if a <= bc[0]:
                sums[(a, *bc)] += F(dot(d, v), 16*t)
    more.difference_update(BASE)
    if len(more) != size or gcd(residue, COFACTOR) != 1:
        raise ArithmeticError("incorrect harmonic block")
    if replay:
        got = cross_product(list(map(fmpz, sorted(more))), list(map(fmpz, sorted(BASE))), fmpz(COFACTOR))
        if got != residue:
            raise ArithmeticError("different cross product")
    return sums


def mixed(args):
    record = json.loads(ARCHIVE.read_text())
    derivative = record["derivative"]
    if len(BASE) != 11008 or 0 not in BASE or gcd(derivative, COFACTOR) != 1:
        raise ArithmeticError("incorrect base certificate")
    if args.replay and derivative_product(list(map(fmpz, sorted(BASE))), fmpz(COFACTOR)) != derivative:
        raise ArithmeticError("different derivative product")
    expected = [(a, i, i+128) for a, limit in CUTS.items() for i in range(1, limit, 128)]
    blocks = record["blocks"]
    if [row[:4] for row in blocks] != [[i, *x] for i, x in enumerate(expected)]:
        raise ArithmeticError("gaps in frequency ranges")
    sums = Counter()
    with ProcessPoolExecutor(args.workers) as pool:
        for values in pool.map(partial(block, replay=args.replay), blocks):
            sums.update(values)
    return sums


def tail(t, bound):
    r = 2**34
    pi = F(31415, 10000)
    if not (t < bound < r and 2*r*r < FLOOR):
        raise ArithmeticError("unsafe tail split")
    return (F(2*N*t*t, FLOOR**2)
            + 2/pi*sqrt_upper(F(N, t-1)+F(4*N*N, t*bound))
            + N*sqrt_upper(4/(pi*pi*r)+F(1, FLOOR)))


def verify(sums):
    bound = check_frequencies(False)
    last, harmonic, linear, squares = check_archive(False)
    if last != 65535 or linear != -7359 or squares != 90074545:
        raise ArithmeticError("unexpected cubic moments")
    cubic_norm = sqrt_upper(F(N*squares, 32))
    weights = {1: F(1), 3: F(4, 15), 5: F(2, 15)}
    second = F(N, 2)*sum(v*v for v in weights.values())
    fourth = sum(prod(weights[x] for x in q)
                 * F(dot(PAIRS[tuple(sorted(q[:2]))], PAIRS[tuple(sorted(q[2:]))]), 16)
                 for q in product(weights, repeat=4))
    main = error = 0
    for q in product(weights, repeat=3):
        a, b, c = sorted(q)
        w = prod(weights[x] for x in q)
        value = -N*harmonic/8 if c == 1 else sums[a, b, c]
        if value <= 0:
            raise ArithmeticError("unexpected harmonic sign")
        main += 4*w*value/F(31416, 10000)
        error += w*cubic_norm*tail(last if c == 1 else CUTS[a]-1, bound)
    third = sqrt_upper(second*fourth)
    norm = cubic_norm*sum(weights.values())**3
    print("Lower main term, upper error, upper absolute third moment and cubic norm")
    print(*(float(x) for x in (main, error, third, norm)))
    if not (main > 1747900 and error < 32800 and third < 29946 and norm < 161397):
        raise ArithmeticError("moment bounds fail")
    for threshold, minimum in ((57, 114*10**10), (55, 79*10**12), (53, 279*10**12),
                               (51, 599*10**12), (49, 10**15)):
        margin = 1747900-32800-threshold*29946
        if margin <= 0:
            raise ArithmeticError("nonpositive margin")
        count = F(FLOOR, 2)*F(margin, (N-threshold)*161397)**2
        if count <= minimum:
            raise ArithmeticError("light word count too small")
        print((N-threshold-2)//2, "at least", int(count))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("supply at least one worker")
    small()
    verify(mixed(args))
