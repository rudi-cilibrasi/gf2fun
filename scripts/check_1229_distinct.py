"""Compile and verify the twelve-distinct-prime exclusion for degree 1229.

The default invocation repeats the full enumeration. --controls checks
the constants, compares generated polynomials with FLINT and independently
runs the smallest residue class.
"""
import argparse
import random
import subprocess
import tempfile
from math import gcd, prod
from pathlib import Path

from flint import nmod_poly

from check_1229_one_prime import C, R, STEP, U, prime, require, residue_bounds
from check_1229_return_overlap import E

P = R[0]
L = 7232383486409925
classes = (41, 59, 43, 11, 29, 53, 23, 13)
expected = '''41 1416 275 252 2940 2 0
59 547922 112102 112301 2638764 3447 0
43 636395 130608 130116 3095982 4048 0
11 912919 190871 190716 4941345 4960 0
29 2575731 545330 544486 15026202 28393 0
53 4786148 1029646 1029275 30198734 22399 0
23 5646385 1229539 1228483 37879834 34263 0
13 128373249 29685454 29688306 1135216679 2132172 0'''


def bounds():
    residue_bounds()
    require(P == 36202654120499 and prime(P) and C % P == 18706451992720, 'modulus')
    require(STEP == 2458 and U == 914514523901146386 and C % 120 == 7, 'constants')
    require(E == 11204252462017780 and C//(STEP*P*E*(STEP*U)**11) == L, 'budget')
    require(L//203283924480 == 35577 and P % 60 == 59, 'multiplier and CRT')
    require(set(classes) == {j for j in range(60) if gcd(j, 60) == 1 and
                             j % 15 in (8, 11, 13, 14)}, 'classes')
    require(1+STEP*2*U*35577 < 2**96 and 121*L < 2**64, 'search width')
    require(32*P < 2**64 and 2*32*P**2 < 2**128, 'modular arithmetic')


def roots(t, target):
    f = nmod_poly([1], P)
    for v in t:
        f *= nmod_poly([1, STEP*v], P)
    return sorted(int(x) for x, _ in (f-target).roots())


def controls(exe):
    rng = random.Random(1229)
    inputs, answers = [], []
    for j in range(1024):
        t = sorted(rng.sample(range(1, 35578), 11)) if j else [1]*11
        q = rng.randrange(P)
        target = [0, C % P, prod(1+STEP*q*v for v in t) % P][j % 3]
        inputs.append(' '.join(map(str, [target]+t)))
        answers.append(roots(t, target))
    output = subprocess.check_output([exe, '--roots'], text=True, input='\n'.join(inputs))
    require(len(output.splitlines()) == len(answers), 'test count')
    for line, answer in zip(output.splitlines(), answers):
        k, *xs = map(int, line.split())
        require(k == len(answer) and sorted(xs) == answer, 'FLINT root comparison')
    print('1024 root sets agree with FLINT')


def smallest():
    # Compute admissible t_* directly, without the C++ lookup table.
    a = 41
    v = [j for j in range(1, 35578) if (1+STEP*a*j) % 8 in (1, 7)
         and gcd(1+STEP*a*j, 15) == 1]
    def lists(i, left, row):
        if not left:
            yield row
            return
        while i+left <= len(v) and prod(row)*prod(v[i:i+left]) <= L:
            yield from lists(i+1, left-1, row+[v[i]])
            i += 1
    counts = [0]*6
    for t in lists(0, 11, []):
        counts[0] += 1
        d = prod(1+STEP*a*j for j in t)
        u = next(i for i in range(1, 121)
                 if any((d*(1+STEP*P*r*i)-C) % 120 == 0
                        for r in range(60) if gcd(r, 60) == 1))
        low = prod(t)*u
        if low > L:
            continue
        counts[1] += 1
        for x in roots(t, C % P):
            counts[2] += 1
            q = U+1+(x-U-1) % P
            while q % 60 != a:
                q += P
            while q < 2*U and (11*q-10*U)*low <= U*(L+1):
                counts[3] += 1
                if gcd(q*prod(1+STEP*q*j for j in t), 7*11*13*17*19) == 1:
                    counts[4] += 1
                    counts[5] += C % (1+STEP*q*t[0]) == 0
                q += 60*P
    require([a]+counts == list(map(int, expected.splitlines()[0].split())), 'class 41')
    print('Independent class 41 counts', counts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--controls', action='store_true')
    args = parser.parse_args()
    bounds()
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder)/'distinct'
        subprocess.run(['g++', '-std=c++17', '-O3', '-fopenmp',
                        Path(__file__).with_suffix('.cpp'), '-o', exe], check=True)
        controls(exe)
        smallest()
        if not args.controls:
            text = subprocess.check_output([exe], text=True)
            require(text.strip() == expected.strip(), 'full table')
            print(text, end='')
