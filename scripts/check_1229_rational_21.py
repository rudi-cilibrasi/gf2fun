"""Verify the rational Frobenius parametrization at height 21.

Pass --census with census_1229_frobenius_curves.cpp compiled with NTL and
OpenMP to check every support, and --jobs to set the thread count.
Requires python-flint and NumPy.
"""
import argparse
from collections import Counter
import csv
import gzip
from io import StringIO
import json
from math import gcd
from pathlib import Path
import subprocess

from check_1229_frobenius_curves import check_kernel, smooth_torus_points
from check_1229_sparse_frobenius import SUPPORTS, support_table
from check_degree_1229 import GROUP, N, check_known_order
from check_factor_base import DATA, irreducible, modulus, polynomial

SIDE = 21
TAPS = (234, 644, 878)


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def parameter(coeffs):
    f = modulus(N, TAPS)
    require(irreducible(f) and gcd(GROUP, 117*644) == 1, 'sparse polynomial')
    check_known_order(f)
    u = polynomial(2)
    p, h = 1+u**2, 1+u**2+u**5
    a, b = p**2, u**11*h**2
    c, d = u**12*p, h
    require(a.gcd(b) == c.gcd(d) == 1 and
            (a.degree(), b.degree(), c.degree(), d.degree()) == (4, 21, 14, 5),
            'rational degrees')
    require(c*c*b == a*d*d*u**35, 'monomial quotient')
    t, z = u**117, u**644

    def at(g):
        return g.compose_mod(t, f)

    require(at(p) == z*at(h) % f and at(a) == u*at(b) % f and
            at(c) == u.pow_mod(2048, f)*at(d) % f, 'parametrization')
    require([sum(map(int, (v**117).coeffs())) for v in (p, h)] == [32, 189],
            'block weights')
    m = p**117+u**644*h**117
    require(m.degree() == N and sum(map(int, m.coeffs())) == 221 and at(m) == 0
            and irreducible(m), 'parameter polynomial')
    require(max(coeffs).bit_length() == 15 and len(coeffs) == 22, 'implicit degrees')
    result = sum(a**i*b**(14-i)*c**j*d**(21-j)
                 for j, mask in enumerate(coeffs) for i in range(15) if mask >> i & 1)
    require(result == 0, 'implicit identity')
    low = [polynomial(i) for i in (0x7, 0x1f3, 0xb09, 0x5025)]
    require(all(irreducible(v) for v in low) and
            [v.degree() for v in low] == [2, 8, 11, 14], 'low places')
    require(low[0]*low[1]*low[2] == a+b and low[3] == c+d, 'two fibres')
    require((u**12*(a+b).pow_mod(2048, m) + p.pow_mod(4095, m)*(c+d)) % m == 0
            and gcd(1404, GROUP) == 1, 'order transfer')
    for k in range(1, 33):
        q = 2**(12*k-1)
        s = (2*q-1)//35
        b0 = (11*s+1)//2
        require(35*s == 2*q-1 and 2*b0-11*s == 1 and b0+12*s == q and
                5*(b0+5*s) == 3*q+1, 'family parameters')
    print('Verified the height-21 parametrization and its 221-term parameter polynomial.')


def verify():
    supports = {tuple(map(int, row)) for row in support_table().T}
    earlier = json.loads((DATA/'degree-1229-frobenius-curves.json').read_text())['curves']
    added = json.loads((DATA/'degree-1229-rational-21.json').read_text())
    require(len(earlier) == 75 and len(added) == 6, 'archive counts')
    keys = []
    for i, row in enumerate(earlier+added):
        q, taps, coeffs = row['q'], tuple(row['taps']), row['coefficients']
        require(taps in supports, 'support')
        keys.append((q, *taps))
        width = check_kernel(q, taps, coeffs, SIDE)
        require((width == SIDE) == (i >= len(earlier)), 'new square')
        if q == 2048 and taps == TAPS:
            parameter(coeffs)
        else:
            m = row['point_degree']
            require(1 <= m <= 13, 'point-count degree')
            count = smooth_torus_points(coeffs, m)
            require(count == row['smooth_points'] and count > 2**m+1, 'genus test')
    require(len(set(keys)) == 81 and (2048, *TAPS) in keys and
            Counter(k[0] for k in keys) == {256: 1, 512: 61, 1024: 16, 2048: 3},
            'curve list')
    print('Verified 81 square kernels and 80 positive-genus certificates.')
    return sorted(keys)


def compare(text, keys):
    rows = csv.reader(StringIO(text))
    require(next(rows) == ['q', 'a', 'b', 'c'] and
            [tuple(map(int, r)) for r in rows] == keys, 'census mismatch')
    print('Verified the complete side-21 scan.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--census', type=Path)
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    keys = verify()
    if args.census:
        require(args.jobs >= 1, 'invalid thread count')
        with gzip.open(SUPPORTS, 'rb') as f:
            run = subprocess.run([args.census.resolve(), str(SIDE), str(args.jobs)],
                                 input=f.read(), stdout=subprocess.PIPE, check=True)
        compare(run.stdout.decode('ascii'), keys)
