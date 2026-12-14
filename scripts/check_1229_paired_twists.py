"""Check three pairs of ECM starts per X_1(2,12) specialization.

The default checks the curve and twist arithmetic, the planted point orders
and the archived GMP-ECM 7.0.5 transcripts. Use --ecm PATH for native replay.
"""
import argparse
import gzip
from itertools import islice
from math import gcd, prod
from pathlib import Path

from flint import fmpz
from gmpy2 import jacobi

from check_1229_floor_70 import END, FLOOR
from check_1229_mixed_modular_ecm import (
    COFACTOR, N, PRIMES, PRODUCTION, ROWS, add, audit, check, curve, division,
    mixed_points, modular_points, modular_seed, multiply, prior_suyama_invariants,
    probes, specializations, specialize, torsion_curve, unit,
)
from check_1229_modular_grid import grid

DATA = Path(__file__).resolve().parents[1]/'data'/'degree-1229-paired-twists.log.gz'
SMALL = (30, 20000)
ORDERS = ((9304, 18264, 18608, 18608), (23388, 23316, 11694, 7772))


def parameters(n):
    s = modular_seed(n, pow(2, pow(6, -1, N), n))
    a = division(2, 3, n)
    t = add(next(mixed_points(n)), (s[0], -s[1] % n), a, n)
    for i in range(16, 20):
        left = multiply(i, s, a, n)
        for j in range(1, 16):
            x, y = multiply(j, t, a, n)
            for sign in (1, -1):
                yield add(left, (x, sign*y % n), a, n)


def cubic(A, x, n):
    return unit(x*(x*x+A*x+1), n)


def paired(n, point, *, control=False):
    A, _, j = next(probes(n, point, 1))
    root = pow(2, 615, n)
    check(root*root % n == 2, 'square root of two')
    ratios = (-4, -3) if control else (-4, -3, 2+root)
    for c in ratios:
        u = division(-A, 1+c, n)
        v = c*u % n
        check((cubic(A, v, n)-c*cubic(A, u, n)) % n == 0, 'bad twist ratio')
        for w in (u, v):
            yield A, w, j


def all_rows():
    n = COFACTOR
    prior = list(prior_suyama_invariants())
    prior.extend(curve(row)[-1] for row in ROWS)
    prior.extend(torsion_curve(t, s, n)[2] for t, s in modular_points(n, 20))
    prior.extend(j for a, b, j in specializations(n, 6))
    prior.extend(specialize(n, point)[2] for point in mixed_points(n))
    prior.extend(specialize(n, point)[2] for point in grid(n))
    check(len(prior) == 1909, 'prior count')
    for point in parameters(n):
        rows = list(paired(n, point))
        for i, (_, w, _) in enumerate(rows):
            for _, v, _ in rows[:i]:
                unit(w-v, n)
        j = rows[0][2]
        unit(j*(j-1728), n)
        product = 1
        for old in prior:
            product = product*(j-old) % n
        check(gcd(product, n) == 1, 'repeated invariant at some prime')
        prior.append(j)
        yield from rows


def point_order(p, row, order):
    A, x, _ = row
    d = cubic(A, x, p)
    shift = division(A*d, 3, p)
    short = (d*d-A*d*shift) % p
    pt = ((d*x+shift) % p, d*d % p)
    constant = (2*shift**3-d*d*shift) % p
    check((pt[1]**2-pt[0]**3-short*pt[0]-constant) % p == 0, 'off curve')
    check(multiply(order, pt, short, p) is None, 'order too small')
    factors = {int(q): int(e) for q, e in fmpz(order).factor()}
    check(prod(q**e for q, e in factors.items()) == order and
          all(fmpz(q).is_prime() for q in factors), 'factorization')
    check(all(multiply(order//q, pt, short, p) is not None for q in factors),
          'improper multiple of point order')


def coverage():
    check(COFACTOR % 48 == 31 and N == 1229 and gcd(N, 24) == 1, 'residue mismatch')
    cases = {r: (jacobi(-4, r), jacobi(-3, r), 1 if r % 16 in (1, 15) else -1)
             for r in range(1, 48) if r % 8 in (1, 7) and r % 3}
    check(len(set(cases.values())) == 8 and cases[1] == (1, 1, 1), 'characters')
    lower = 1+2*N*24*(END+1)
    check(END == 499830699913303522 and FLOOR == 1+2*N*END and
          lower == 29486012649285601428817 > 2**74 and
          lower**7*(FLOOR+1)**6 > COFACTOR, 'coverage bound')
    check([t for t in range(1, 62) if 2*N*t % 48 == 0] == [24, 48], 'exceptions')
    for p in PRIMES:
        check(jacobi(2+pow(2, 615, p), p) == cases[p % 48][-1], 'third character')
        rows = paired(p, next(parameters(p)))
        check({jacobi(cubic(a, x, p), p) for a, x, _ in rows} == {-1, 1},
              'first parameter does not cover both twists at a known prime')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ecm', type=Path)
    args = parser.parse_args()
    coverage()
    logs = gzip.decompress(DATA.read_bytes()).decode().split('=== next ===\n')
    check(len(logs) == 729, 'transcript count')
    for i, p in enumerate(PRIMES[:2]):
        n = COFACTOR*p
        for k, row in enumerate(paired(n, next(parameters(n)), control=True)):
            point_order(p, row, ORDERS[i][k])
            audit(logs[4*i+k], n, row, SMALL, p, args.ecm)
    p = PRIMES[2]
    n = COFACTOR*p
    point = next(islice(parameters(n), 112, None))
    row = next(paired(n, point))
    order = 2635794820145270424240
    point_order(p, row, order)
    check(order == 2**4*3**2*5*37*109*941*5749*7193*23327, 'control order')
    audit(logs[8], n, row, (10000, 2000000), p, args.ecm)
    for row, text in zip(all_rows(), logs[9:], strict=True):
        audit(text, COFACTOR, row, PRODUCTION, 0, args.ecm)
    print('Verified 120 new curves, 720 probes and nine stage-two controls.')


if __name__ == '__main__':
    main()
