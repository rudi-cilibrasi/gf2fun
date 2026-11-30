"""Replay the exact rational S-unit decompositions of every degree-1229 pentanomial.

Build the adjacent C++17 source with -O3 -fopenmp -lntl -lgmp. Pass the executable
as the positional argument. Requires python-flint 0.9.0, NumPy and SymPy.
The default checks both factor bases, two dense controls and their reciprocals.
"""
import argparse
from hashlib import sha256
from itertools import combinations
import json
from math import gcd
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryFile

from check_1229_projection_classes import support_table
from check_degree_1229 import GROUP, check_known_order
from check_factor_base import DATA, modulus
from check_three_point_sparse_pullbacks import X, R, mask_of, mask_polynomial, require

N = 1229
EXTRA = (0x49, 0x61ff, 0x7fc3, 0x40201, 0x108421)
ATLAS_SHA = '3fae8083ff500c4641f5da3c794ee0f346884e37e1c1fbf9eec70c87d6c02d16'


def factor_base(mode):
    limit = 5 if mode == 'branches' else int(mode)
    base = [p for p in range(2, 1 << (limit + 1)) if mask_polynomial(p).is_irreducible()]
    if mode == 'branches':
        base.extend(EXTRA)
        require(all(mask_polynomial(p).is_irreducible() for p in EXTRA), 'added place is reducible')
    return base


def squarefree(mask, base):
    product = R.one()
    for i, p in enumerate(base):
        if mask >> i & 1:
            product *= mask_polynomial(p)
    return product


def inside_support(poly):
    return [i for i in range(1, N) if poly[i]]


def sparse(taps):
    return mask_polynomial(1 | (1 << N) | sum(1 << i for i in taps))


def factor_units(poly, base):
    factors = {mask_of(p): e for p, e in poly.factor()[1]}
    require(all(p in base for p in factors), 'prime outside the selected base')
    return factors


def identity(taps, masks, base):
    f = sparse(taps)
    require(f.is_irreducible(), 'selected input is reducible')
    u, v = [squarefree(m, base) for m in masks]
    # Clear the common derivative denominator in both reconstructed summands.
    left = u * (v*f).derivative()
    right = v * (u*f).derivative()
    require(left+right == f*(u*v).derivative(), 'derivative reconstruction failed')
    common = left.gcd(right)
    left, right = left // common, right // common
    lf, rf = factor_units(left, base), factor_units(right, base)
    cofactor, rem = divmod(left+right, f)
    require(not rem and cofactor != 0, 'input does not divide the sum')
    factor_units(cofactor, base)
    exponents = [lf.get(p, 0)-rf.get(p, 0) for p in base]
    if next(e for e in exponents if e) < 0:
        exponents = [-e for e in exponents]
    return {
        'powers': [[hex(p), e] for p, e in zip(base, exponents) if e],
        'cofactor': hex(mask_of(cofactor)),
        'overlapping_taps': (mask_of(left) & mask_of(right)).bit_count(),
    }


def native(backend, mode, rows, jobs):
    with TemporaryFile('w+') as source:
        for taps in rows:
            print(*taps, file=source)
        source.seek(0)
        result = subprocess.run([backend.resolve(), mode], stdin=source,
                                env={**os.environ, 'OMP_NUM_THREADS': str(jobs)},
                                capture_output=True, text=True, check=True)
    lines = result.stdout.splitlines()
    header = lines[0].split()
    summary = lines[-1].split()
    require(header[0] == 'base' and header[9] == 'powers' and summary[0] == 'candidates',
            'unexpected native report')
    base = factor_base(mode)
    require(int(header[1]) == len(base) and int(header[3]) == sum(p.bit_length()-1 for p in base),
            'incorrect degree of radical')
    thresholds = list(map(int, header[10:]))
    failed_budget = sum((p.bit_length()-1)*max(e-2, 0) for p, e in zip(base, thresholds, strict=True))
    failed_budget += max(thresholds[0]-2, 0)
    require(failed_budget == int(header[6]) < int(header[8]) == N-int(header[3])-1,
            'incomplete local coverage')
    found = []
    for line in lines[1:-1]:
        i, u, v = map(int, line.split())
        require(0 <= i < len(rows) and 0 <= u < v < (1 << len(base)), 'invalid native hit')
        found.append((i, u, v))
    require(found == sorted(set(found)), 'duplicate or unordered hits')
    return found, thresholds


def check_controls(backend, jobs):
    # The first equation has a denominator X+1 in the two summands of f.
    cubic = X**3 + X**2 + 1
    f1, rem = divmod(X**1230 + cubic**43, X+1)
    require(not rem and f1.is_irreducible(), 'invalid rational control')
    # Four coefficients cancel in the second equation.
    f2 = X**304*(X+1)**925 + (X**2+X+1)**609
    require(f2.is_irreducible(), 'invalid cancellation control')
    rows = [inside_support(f) for f in (f1, f2)]
    rows += [[N-i for i in reversed(taps)] for taps in rows]
    base = factor_base('3')
    found, _ = native(backend, '3', rows, jobs)
    # Independently try every squarefree parity subset at this small base.
    squares = [squarefree(u, base) for u in range(1 << len(base))]
    def rough(value):
        for p in base:
            prime = mask_polynomial(p)
            while True:
                quotient, remainder = divmod(value, prime)
                if remainder:
                    break
                value = quotient
        return value
    expected = []
    for i, taps in enumerate(rows):
        f = sparse(taps)
        outside = [rough((u*f).derivative()) for u in squares]
        for u, v in combinations(range(len(squares)), 2):
            if outside[u] == outside[v] == rough((squares[u]*squares[v]).derivative()):
                expected.append((i, u, v))
    require(found == expected and len({i for i, _, _ in found}) == 4, 'parity control mismatch')
    values = [identity(rows[i], (u, v), base) for i, u, v in found]
    require(any(row['cofactor'] == '0x3' for row in values) and
            any(row['overlapping_taps'] == 4 for row in values), 'missing planted identities')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    check_controls(args.backend, args.jobs)
    require(sha256((DATA/'degree-1229-irreducible-supports.csv.gz').read_bytes()).hexdigest()
            == ATLAS_SHA, 'incorrect sparse support archive')
    rows = [tuple(row[:3]) for row in support_table()]
    curve_input = sparse((80, 96, 1227))
    sextic = X**6 + X**5 + 1
    numerator = X**409 * (X+1)
    denominator = sextic**5
    require(denominator.gcd(curve_input) == 1 and
            (numerator**3 - (X+1)*sextic*denominator**3) % curve_input == 0,
            'second genus-six point')
    checked_orders = set()
    receipt = json.loads((DATA/'degree-1229-smooth-unit-equations.json').read_text())
    for mode, published in receipt.items():
        base = factor_base(mode)
        found, thresholds = native(args.backend, mode, rows, args.jobs)
        values = []
        for i, u, v in found:
            proof = identity(rows[i], (u, v), base)
            require(proof['powers'][0][0] == '0x2' and gcd(proof['powers'][0][1], GROUP) == 1,
                    'the root exponent does not preserve its order')
            if rows[i] not in checked_orders:
                check_known_order(modulus(N, rows[i]))
                checked_orders.add(rows[i])
            values.append(dict(taps=list(rows[i]), **proof))
        require(published == {'thresholds': thresholds, 'identities': values}, 'census mismatch')
        print(f'{mode}: {len(values)} identities in {len(rows)} reciprocal pairs, all field identities verified.')


if __name__ == '__main__':
    main()
