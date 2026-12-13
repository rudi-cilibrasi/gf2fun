"""Rebuild the two-cycle cubic systems using python-flint, NumPy and SymPy.

Optional --fifteen takes the --export-terms output of
check_1229_seroussi_fifteen_fibre_transfers.py. Optional --eleven takes the
--export-terms output of check_1229_seroussi_eleven_trace_lines.py.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

import numpy as np

from check_1229_height_two_translated_circles import scalar_table
from check_1229_seroussi_large_places import Q, packed, read_model


def targets(path, eleven):
    blocks = [[] for _ in range(Q+1)]
    if not path:
        return blocks
    rows = np.loadtxt(path, dtype='<i8')
    if eleven:
        assert sha256(rows).hexdigest() == 'f343952b8e930bd2e33da3411cdf0c48ce8519a8c45d097c7f9a240d61488b13'
    else:
        assert sha256(path.read_bytes()).hexdigest() == '42be64cbd642acb0ddf22b0193713253fce0321b31ef3d9dbbc0d787ab7b3f6a'
    assert np.all(rows[1:, 0] > rows[:-1, 0])
    masks = rows[rows[:, 0] >> 30 == 1, 0]
    _, mul, _, inv, _ = scalar_table()
    v = 713 ^ 879
    a = ((masks >> 20) % Q) ^ v
    b = ((masks >> 10) % Q) ^ 246 ^ mul[a, v]
    c = (masks % Q) ^ mul[a, 246]
    t = np.where(b == 0, Q, mul[c, inv[b]])
    b = np.where(b == 0, c, b)
    assert np.all(b != 0) and not np.any(np.isin(t, [0, 713, 879]))
    order = np.argsort(t)
    starts = np.searchsorted(t[order], np.arange(Q+2))
    points = a[order]*Q+b[order]
    return [points[i:j] for i, j in zip(starts, starts[1:])]


def generate(blocks):
    _, field, sc, _, _ = read_model()
    ring = field.context()
    x = ring.gen()
    u, v = sc[6], sc[246]
    h = x*x+x+v
    U = (x+sc[713])*(x+sc[879])
    D = (x*h+u)*U
    V = (u+h*sc[713])*(u+h*sc[879])
    for t in range(1, Q+1):
        if t in (713, 879):
            continue
        L = x+sc[t] if t<Q else ring.one()
        pulled = u+h*sc[t] if t<Q else h
        f = [U, U*x, L]
        pull = [V*h, u*V, pulled*h*h]
        basis = []
        for i, j in [(1, 2), (2, 0), (0, 1)]:
            p, rem = divmod(f[i]*pull[j]+f[j]*pull[i], D)
            assert rem.is_zero() and p.degree() <= 4
            basis.append(p)
        # Check a complete line in the original degree-1229 model.
        if t in (1, 7, 300, Q):
            m, n = sc[37], sc[812]
            first, second = U+m*L, U*x+n*L
            product = first
            for k in sc:
                product = product*(second+k*first) % field
            compact = D*(m*basis[0]+n*basis[1]+basis[2])
            assert (compact.pow_mod(Q, field)-h.pow_mod(3*Q, field)*product) % field == 0
        values = [t]
        for p in basis:
            mask = packed(p)
            values.extend((mask >> (10*i)) % Q for i in range(5))
        points = blocks[t]
        yield ' '.join(map(str, values+[len(points)]))+'\n'
        if len(points):
            yield ''.join(f'{k//Q} {k%Q}\n' for k in points.tolist())


def ranks(n, total, squares):
    if not n:
        return 0, 0
    trace = 2*total-n
    norm = 4*squares-4*total+n*n
    r = (trace*trace+norm-1)//norm-1
    return r, r-(9*r)//136


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fifteen', type=Path)
    parser.add_argument('--eleven', type=Path)
    args = parser.parse_args()
    assert not (args.fifteen and args.eleven)
    blocks = targets(args.fifteen or args.eleven, bool(args.eleven))
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/'planes'
        run(['g++', '-std=c++17', '-O3', '-march=native', '-fopenmp',
             Path(__file__).with_suffix('.cpp'), '-o', exe], check=True)
        raw = check_output([exe], input=''.join(generate(blocks)).encode())
    rows = [list(map(int, line.split())) for line in raw.splitlines()]
    assert len(rows) == 1022
    assert sum(row[2] for row in rows)+349867 == (Q**3-Q)//3
    expected = '0f141c0f1e131b1deed560c354969c2386fb0d74abf9a42a2302081d99334030'
    if args.fifteen:
        expected = '2e83543eaff9bbc36cbfd6686a8c3524a3fdf7d7aa3b478bd848e8eb48c9e004'
    if args.eleven:
        expected = '4e786ebb0055c7d3f82378469017fe937ed535641e282792902ec13350d70ec9'
    assert sha256(raw).hexdigest() == expected
    assert all(343 <= row[3] <= row[4] <= 487 for row in rows)
    print('digest', expected)
    for name, col in zip(('plane', 'lines', 'cubics', 'minimum', 'maximum', 'weight',
                          'squares', 'targets', 'target weight', 'target squares',
                          'private lines', 'minimum private'), zip(*rows)):
        print(name, min(col), max(col), sum(col))
    for cols in [(2, 5, 6), (7, 8, 9)]:
        bounds = [ranks(*(row[i] for i in cols)) for row in rows]
        print('rank bounds', [sum(c) for c in zip(*bounds)])


if __name__ == '__main__':
    main()
