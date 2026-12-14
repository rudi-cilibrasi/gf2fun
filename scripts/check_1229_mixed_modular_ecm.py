"""Verify independent modular parameters, Montgomery probes and stage-two residues.

Pass --ecm PATH to repeat the control and 60 searches with GMP-ECM 7.0.5.
The default verifies the archive and the arithmetic without rerunning ECM.
"""
import argparse
from fractions import Fraction
import gzip
from math import gcd
import os
from pathlib import Path
import re
import subprocess

from check_1229_sextic_modular_ecm import (
    COFACTOR, CONTROL, N, PRIMES, PRODUCTION, ROWS, add, check, curve, division,
    modular_points, modular_seed, multiply, prior_suyama_invariants,
    specializations, specialize, torsion_curve, twists, unit,
)

DATA = Path(__file__).resolve().parents[1]/'data'/'degree-1229-mixed-modular-ecm.log.gz'
D = 2458
U = 361262460921028252710099836182263805044927535
V = 2610157803718587195192512939572654558087359538
W = 16746101347948038683624893711469683034338557635056090242805359561028153440435762205581625659323
X = Fraction(U**2, V**2)
Y = Fraction(U*W, V**3)


def mixed_points(n):
    check(Y**2 == X**3-D*X**2+D**2*X, 'incorrect rational point')
    x, y = 9*X-3*D, 27*Y
    check(y*y == x**3+54*D**2*x+189*D**3 and x.denominator > 1, 'torsion check')
    tau = sum((1 if pow(i, (N-1)//2, N) == 1 else -1) << i for i in range(1, N)) % n
    w = pow(2, 615, n)*tau % n
    check(w*w % n == D, 'incorrect square root')
    t = ((division(X.numerator, X.denominator*D, n)-division(1, 3, n)) % n,
         division(Y.numerator, Y.denominator*D*w, n))
    s = modular_seed(n, pow(2, pow(6, -1, N), n))
    a = division(2, 3, n)
    for i in range(1, 6):
        for j in range(1, 5):
            point = add(multiply(i, s, a, n), multiply(j, t, a, n), a, n)
            check(point is not None, 'infinite modular parameter')
            yield point


def probes(n, point, k):
    a, b, j = specialize(n, point)
    u, v = (point[0]+division(1, 3, n)) % n, point[1]
    t = division(4*v, u*v*v-u-3*v*v-1, n)
    shift = division(a, 3, n)
    x = (t+1)*(v*t+1) % n
    short = (b-a*shift) % n
    four = multiply(3, ((x+shift) % n, t*x % n), short, n)
    two = add(four, four, short, n)
    e = (two[0]-shift) % n
    lam = unit(four[0]-two[0], n)
    A = division(a+3*e, lam, n)
    check((lam*lam-3*e*e-2*a*e-b) % n == 0, 'bad square root')
    check(division(256*(A*A-3)**3, A*A-4, n) == j, 'bad Montgomery invariant')
    for _, xx, _, d in twists(n, a, b, k):
        x = (division(xx, d, n)-shift) % n
        w = division(x-e, lam, n)
        check((lam**3*(w**3+A*w*w+w)-d) % n == 0, 'wrong twist')
        yield A, w, j


def audit(log, n, row, bounds, factor, executable):
    A, w, _ = row
    b1, b2 = bounds

    def inspect(text):
        check('GMP-ECM 7.0.5 ' in text and f'Input number is {n} ' in text and
              f'Using B1={b1}, B2={b2},' in text and f'\nA={A}\nstarting point: x0={w}\n' in text,
              'incorrect ECM input')
        check(all(re.search(rf'^Step {i} took [0-9]+ms$', text, re.M) for i in (1, 2)),
              'incomplete search')
        hits = re.findall(r'Factor found in step (\d+): (\d+)', text)
        check(hits == ([('2', str(factor))] if factor else []), 'unexpected factor result')
        if not factor:
            value, = re.findall(r'^Product of G\(f_i\) = (\d+)$', text, re.M)
            check(gcd(int(value), n) == 1, 'stage-two product has a factor')
            return value

    value = inspect(log)
    if executable:
        cmd = [str(executable), '-v', '-v', '-A', str(A), '-x0', str(w), str(b1), str(b2)]
        run = subprocess.run(cmd, input=f'{n}\n', text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, env={**os.environ, 'OMP_NUM_THREADS':'1'})
        check((run.returncode == 0) == (factor == 0) and inspect(run.stdout) == value,
              'native replay differs')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ecm', type=Path)
    args = parser.parse_args()
    logs = gzip.decompress(DATA.read_bytes()).decode().split('=== next ===\n')
    check(len(logs) == 61, 'wrong log count')
    p = PRIMES[2]
    n = COFACTOR*p
    s = modular_seed(n, pow(2, pow(6, -1, N), n))
    row = next(probes(n, add(s, s, division(2, 3, n), n), 2))
    audit(logs[0], n, row, CONTROL, p, args.ecm)
    n = COFACTOR
    prior = list(prior_suyama_invariants())
    prior.extend(curve(row)[-1] for row in ROWS)
    prior.extend(torsion_curve(t, s, n)[2] for t, s in modular_points(n, 20))
    prior.extend(j for a, b, j in specializations(n, 6))
    check(len(prior) == 1618, 'prior curve count')
    for k, point in enumerate(mixed_points(n), 1):
        rows = list(probes(n, point, k))
        j = rows[0][2]
        product = 1
        for old in prior:
            product = product*(j-old) % n
        check(gcd(product, n) == 1, 'repeated j at some divisor')
        prior.append(j)
        for i, row in enumerate(rows):
            audit(logs[3*k-2+i], n, row, PRODUCTION, 0, args.ecm)
    check(len(prior) == 1638, 'new curve count')
    print('Verified 20 new modular parameters, one positive control and 60 probes.')


if __name__ == '__main__':
    main()
