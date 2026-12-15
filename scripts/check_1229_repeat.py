"""Verify the degree-1229 simultaneous-return exclusion with one repeated factor.

The full search takes billions of lists. Use --controls for the bounds,
root comparisons and independent enumeration of the smallest class.
"""
import argparse
import random
import subprocess
import tempfile
from math import gcd, prod
from pathlib import Path

from check_1229_bridge import U, V
from check_1229_distinct import (
    C, E, L, P, R, STEP, U as OLD, bounds as distinct_bounds, classes, require, roots,
)

MAX_T = 462510
EXPECTED = '''41 163674 16507 16546 311010 813 0
59 44478654 6613901 6615874 224021095 940206 0
43 60207466 8970099 8969656 314499728 1312099 0
11 51078927 7783626 7786264 271222888 1055177 0
29 253917512 45213608 45216362 1810704003 9082027 0
53 371992994 53523936 53527064 2141804360 7827383 0
23 235604194 33893439 33891928 1350867043 5067861 0
13 6519864596 1325537471 1325531995 68146675078 308998422 0'''
STARTS = (163674, 44478654, 60207466, 51078927, 253917512, 371992994, 235604194, 6519864596)


def options(a, bound):
    return [j for j in range(1, bound+1) if (1+STEP*a*j) % 8 in (1, 7)
            and gcd(1+STEP*a*j, 15) == 1]


def bounds():
    distinct_bounds()
    f = STEP*P*E
    budget = C//(f*(STEP*U)**11)
    mins = {}
    for a in range(60):
        if gcd(a, 60) == 1:
            v = options(a, 200)
            require(len(v) >= 10, 'sufficient multipliers')
            mins[a] = v[0]*prod(v[:9]), v[0]*prod(v[:10])
    require(min(t for _, t in mins.values()) == 87178291200, 'minimum before prefixes')
    require(f*(STEP*V)**11*87178291200 > C, 'prefix coverage')
    ten, eleven = (min(mins[a][i] for a in classes) for i in (0, 1))
    require((ten, eleven) == (15637224960, 609851773440), 'prefix minima')
    require(budget*P < eleven*R[1] and f*(STEP*3*OLD)**11*eleven > C,
            'exceptional factor and q bound')
    require(L//ten == MAX_T and 1+STEP*3*OLD*MAX_T < 2**96, 'largest multiplier')
    require(1+58*59*MAX_T < 2**31 and STEP*MAX_T < 2**31, 'signed products')
    require(3*OLD+60*P < 2**64 and OLD*(L+1) < 2**128, 'CRT arithmetic')


def controls(exe):
    rng = random.Random(1229)
    inputs, answers = [], []
    for j in range(1024):
        t = rng.sample(range(1, MAX_T+1), 10)
        t.append(t[j % 10])
        q = rng.randrange(P)
        target = [0, C % P, prod(1+STEP*q*v for v in t) % P][j % 3]
        inputs.append(' '.join(map(str, [target]+t)))
        answers.append(roots(t, target))
    out = subprocess.check_output([exe, '--roots'], text=True, input='\n'.join(inputs))
    require(len(out.splitlines()) == len(answers), 'test count')
    for line, answer in zip(out.splitlines(), answers):
        k, *xs = map(int, line.split())
        require(k == len(answer) and sorted(xs) == answer, 'FLINT comparison')
    print('1024 lists with a duplicate agree with FLINT')


def smallest():
    # Generate a nondecreasing list in place, allowing one equal step.
    a = 41
    v = options(a, MAX_T)
    def lists(i, remaining, repeat, row):
        if remaining == 0:
            if not repeat:
                yield row
            return
        if repeat and row and row[-1] <= L//prod(row):
            yield from lists(i, remaining-1, False, row+[row[-1]])
        if remaining == repeat:
            return
        while i+remaining-repeat <= len(v):
            if prod(row)*prod(v[i:i+remaining-repeat])*v[i]**repeat > L:
                return
            yield from lists(i+1, remaining-1, repeat, row+[v[i]])
            i += 1

    minimum = {}
    counts = [0]*6
    for t in lists(0, 11, True, []):
        counts[0] += 1
        d = prod(1+STEP*a*j for j in t) % 120
        if d not in minimum:
            minimum[d] = next(i for i in range(1, 121)
                              if any((d*(1+STEP*P*r*i)-C) % 120 == 0
                                     for r in range(60) if gcd(r, 60) == 1))
        low = prod(t)*minimum[d]
        if low > L or all(any(j % 7 == r for j in t) for r in range(1, 7)):
            continue
        counts[1] += 1
        for x in roots(t, C % P):
            counts[2] += 1
            q = OLD+1+(x-OLD-1) % P
            while q % 60 != a:
                q += P
            while q <= 3*OLD and (11*q-10*OLD)*low <= OLD*(L+1):
                counts[3] += 1
                if gcd(q*prod(1+STEP*q*j for j in t), 7*11*13*17*19) == 1:
                    counts[4] += 1
                    counts[5] += C % (1+STEP*q*t[0]) == 0
                q += 60*P
    print('Independent class 41 counts', counts)
    require([a]+counts == list(map(int, EXPECTED.splitlines()[0].split())), 'class 41')


def verify(output):
    rows = iter(output.splitlines())
    for a, size, expected in zip(classes, STARTS, EXPECTED.splitlines(), strict=True):
        totals = [0]*6
        for j in reversed(range(10)):
            r, residue, *part = map(int, next(rows).split())
            require((r, residue) == (j, a) and len(part) == 6 and not part[-1], 'subtotal')
            totals = [x+y for x, y in zip(totals, part)]
        require(totals[0] == size and [a]+totals == list(map(int, expected.split())), 'counts')
        require(next(rows) == 'all '+expected, 'total')
        print(a, *totals)
    require(next(rows, None) is None, 'unexpected output')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--controls', action='store_true')
    args = parser.parse_args()
    bounds()
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder)/'repeat'
        subprocess.run(['g++', '-std=c++17', '-O3', '-fopenmp',
                        Path(__file__).with_suffix('.cpp'), '-o', exe], check=True)
        controls(exe)
        smallest()
        if not args.controls:
            verify(subprocess.check_output([exe], text=True))
