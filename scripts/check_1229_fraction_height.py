"""Check small rational coordinates for the entire sparse census.

By default inspect the recorded short fractions. Supply --backend and
--coordinates to repeat all 392767507 height calculations. Generate the
coordinate file with check_1229_common_roots.py --write-coordinates.
Add --smooth to test each numerator for relative factor degrees at most
three over the constant field of degree 20.
Compile check_1229_fraction_height.cpp with C++17, -O3 -march=native,
-fopenmp, NTL and GMP. Use NumPy and python-flint for this driver.
"""
import argparse
from hashlib import sha256
import json
from math import gcd
from collections import Counter
from multiprocessing import Pool
from pathlib import Path
import subprocess
import tempfile

import numpy as np

from check_1229_projection_classes import support_table
from check_degree_1229 import N
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of

FILE = DATA/'degree-1229-fraction-height.json'
CUT = 605


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def field():
    model = next(x for x in json.loads((DATA/'degree-1229-frobenius-models.json').read_text())
                 if x['q'] == 1024)
    require(model['modulus_hex'] == json.loads(
        (DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'], 'modulus')
    return int(model['modulus_hex'], 16), int(model['period_hex'], 16)


def reconstruct(m, x):
    a, b, s, t = m, x, 0, 1
    while b.bit_length()-1 > N//2:
        while a.bit_length() >= b.bit_length():
            shift = a.bit_length()-b.bit_length()
            a ^= b << shift
            s ^= t << shift
        a, b, s, t = b, a, t, s
    return b, t


def profile(p):
    p = polynomial(p)
    x = polynomial(2)
    degrees = []
    for f, e in p.factor_squarefree()[1]:
        y = x
        k = 1
        while 2*k <= f.degree():
            y = y*y % f
            c = (x+y).gcd(f)
            if c.degree():
                degrees.extend([(k, e)]*(c.degree()//k))
                f //= c
            k += 1
        if f.degree():
            degrees.append((f.degree(), e))
    require(sum(d*e for d, e in degrees) == p.degree(), 'factor degrees')
    return sorted(degrees)


def profiles(row):
    a, b = row[3:]
    return [profile(p) for p in (a, b, a^b)]


def quadratic_norm(bits):
    """Construct P+omega Q over F4 with norm equal to the given polynomial."""
    target = polynomial(bits)
    p, q = polynomial(1), polynomial(0)
    for f, e in target.factor()[1]:
        p, q = p*f**(e//2), q*f**(e//2)
        if e % 2 == 0:
            continue
        h = f.degree()//2
        require(2*h == f.degree(), 'odd degree with odd multiplicity')
        t = polynomial(2)
        for _ in range(f.degree()):
            w = polynomial(0)
            for _ in range(h):
                w = w.pow_mod(4, f)+t
            if (w*w+w) % f == 1:
                break
            t = t*polynomial(2) % f
        else:
            raise ArithmeticError('missing trace-one element')
        r, a, s, b = f, w, polynomial(0), polynomial(1)
        while a.degree() > h:
            c, rem = divmod(r, a)
            r, a, s, b = a, rem, b, s+c*b
        require(a*a+a*b+b*b == f, 'factor norm')
        p, q = p*a+q*b, p*b+q*(a+b)
    require(p*p+p*q+q*q == target and 2*max(p.degree(), q.degree()) == target.degree(),
            'quadratic norm')
    return p, q


def check_profiles(results, taps, jobs):
    norms = []
    scores = []
    with Pool(jobs) as pool:
        for row, abc in zip(results, pool.imap(profiles, results, chunksize=5), strict=True):
            i, j, h = row[:3]
            if h == 600:
                require((i, j, taps[i][:3]) == (176164, 1217, (140, 233, 1014)),
                        'wrong minimum')
                require(abc[:2] == [[(m, 1) for m in ds] for ds in
                        ((2, 10, 29, 271, 288), (5, 53, 88, 114, 340))], 'minimum degrees')
            for k, l in ((0, 1), (0, 2), (1, 2)):
                f = abc[k]+abc[l]
                d = gcd(*(m*e for m, e in f))
                if d > 1:
                    masks = (row[3], row[4], row[3]^row[4])
                    for t in (k, l):
                        quadratic_norm(masks[t])
                    norms.append((i, j, taps[i][:3], k, l, h, d))
                a, b = sorted(sum(m*e for m, e in abc[t] if 20 % m) for t in (k, l))
                scores.append((l, (a, b, max(m for m, e in f),
                                   max(m//gcd(20, m) for m, e in f),
                                   sum(20 % m != 0 for m, e in f)), i, j))
    require(norms == [(14513, 757, (9, 438, 470), 0, 1, 604, 2),
                      (296967, 1113, (357, 444, 794), 1, 2, 602, 2)], 'norms')
    for limit, expected in [(1, (559, 580, 158, 51, 3)), (2, (559, 579, 158, 46, 2))]:
        values = [z for l, z, i, j in scores if l <= limit]
        minima = tuple(map(min, zip(*values, strict=True)))
        require(minima == expected, f'factor profile {minima}')
    require(any(i == 81032 and j == 896 and l == 1 and z[2] == 158 and
                taps[i][:3] == (54, 589, 691) for l, z, i, j in scores), 'smoothest')
    print('Verified the degree profiles and both quadratic norm pairs.')


def verify(short, m, period, taps):
    f = polynomial(m)
    v = polynomial(period)
    basis = []
    for i in range(N):
        basis.append(mask_of(v))
        v = v*v % f
    result = []
    for i, j, h, bits in short:
        require(0 <= i < len(taps) and 0 <= j < N and 0 < h <= CUT, 'bad row')
        bits = int(bits, 16)
        require(0 < bits < 1 << N, 'bad normal coordinates')
        x = 0
        for k in range(N):
            if (bits >> k) & 1:
                x ^= basis[(k+j) % N]
        a, b = reconstruct(m, x)
        require(max(a.bit_length(), b.bit_length()) == h+1, 'wrong height')
        A, B = polynomial(a), polynomial(b)
        r = polynomial(x)
        require(A.gcd(B) == 1 and B*r % f == A, 'invalid fraction')
        z = 1+r.pow_mod(N, f)
        for t in taps[i][:3]:
            z += r.pow_mod(t, f)
        require(z == 0, 'wrong sparse root')
        result.append((i, j, h, a, b))
    return result


def summarize(path, coords, count):
    import hashlib
    with path.open('rb') as stream:
        digest = hashlib.file_digest(stream, 'sha256').hexdigest()
    h = np.memmap(path, mode='r', dtype='<u2').reshape(count, N)
    hist = sum((np.bincount(h[i:i+2048].ravel(), minlength=615)
                for i in range(0, count, 2048)), np.zeros(615, dtype=np.int64)).tolist()
    require(len(hist) == 615 and hist[0] == 0, 'height range')
    short = []
    with coords.open('rb') as data:
        for first in range(0, count, 2048):
            for u, v in zip(*np.nonzero(h[first:first+2048] <= CUT), strict=True):
                i, j = first+int(u), int(v)
                data.seek(i*320)
                bits = int.from_bytes(data.read(160), 'little')
                short.append([i, j, int(h[i, j]), hex(bits)])
    return dict(sha256=digest, histogram={str(i): a for i, a in enumerate(hist) if a},
                short=short)


def test_factors(backend):
    x = polynomial(2)
    examples = [polynomial(1), x**614, (x+1)**614, (x**2+x+1)**307]
    for d in range(2, 66):
        y = next(f for a in range(1, 1<<d, 2) if irreducible(f := polynomial((1<<d)+a)))
        examples.extend([y, y**(614//d), y*(x+1)**(614-d)])
    source = ''.join(f'{mask_of(y)}\n' for y in examples)
    out = subprocess.run([backend, '--test-factors'], input=source, check=True,
                         stdout=subprocess.PIPE, text=True)
    expected = [int(all(p.degree()//gcd(20, p.degree()) <= 3 for p, e in y.factor()[1]))
                for y in examples]
    require(list(map(int, out.stdout.split())) == expected, 'factor predicate')
    print(f'Checked {len(examples)} test polynomials with {sum(expected)} positive cases.')


def scan(backend, coords, count, dest, m, period, smooth):
    command = [backend, coords, str(count), dest]
    if smooth:
        command.append('--smooth')
    run = subprocess.run(command, input=f'{m} {period}\n', text=True, check=True,
                         stdout=subprocess.PIPE)
    return run.stdout.splitlines()


def test_scan(backend, m, period, tmp):
    # The sum of the normal-basis vectors is 1. Every shift must report
    # numerator 1, with reconstructed degree bound zero.
    coords = tmp/'one.bin'
    coords.write_bytes(((1 << N)-1).to_bytes(320, 'little'))
    dest = tmp/'one-heights.bin'
    lines = scan(backend, coords, 1, dest, m, period, True)
    require(lines == [f'0 {j} 0' for j in range(N)] + [f'tested {N}'] and
            dest.read_bytes() == bytes(2*N), 'positive control')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', type=Path)
    parser.add_argument('--coordinates', type=Path)
    parser.add_argument('--smooth', action='store_true')
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    data = json.loads(FILE.read_text())
    taps = support_table()
    m, period = field()
    if args.backend or args.coordinates or args.smooth:
        if not (args.backend and args.coordinates):
            parser.error('specify both --backend and --coordinates')
        old = json.loads((DATA/'degree-1229-common-root-coordinates.json').read_text())
        require(sha256(args.coordinates.read_bytes()).hexdigest() == old['sha256'],
                'wrong coordinate archive')
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp)/'results'
            backend = args.backend.resolve()
            if args.smooth:
                test_factors(backend)
                test_scan(backend, m, period, Path(tmp))
            lines = scan(backend, args.coordinates, len(taps), dest, m, period, args.smooth)
            if args.smooth:
                require(lines == [f'tested {len(taps)*N}'], f'unexpected scan output {lines[:4]}')
            require(summarize(dest, args.coordinates, len(taps)) == data, 'scan mismatch')
    hist = {int(k): v for k, v in data['histogram'].items()}
    require(sum(hist.values()) == N*len(taps) and all(0 < h <= 614 for h in hist),
            'wrong census size')
    require(hist == dict(enumerate((1, 4, 17, 73, 284, 1156, 4524, 17952, 71709,
                                   287959, 1151273, 4601657, 18415755,
                                   73630674, 294584469), 600)), 'histogram')
    keys = [(i, j) for i, j, _, _ in data['short']]
    require(keys == sorted(set(keys)), 'duplicate or unordered rows')
    require(Counter(h for _, _, h, _ in data['short']) ==
            {k: v for k, v in hist.items() if k <= CUT}, 'wrong short list')
    results = verify(data['short'], m, period, taps)
    check_profiles(results, taps, args.jobs)


if __name__ == '__main__':
    main()
