"""Combine split quintic fibres with septic equations for the Product cubic."""
import argparse
from collections import Counter
import json

import numpy as np

import check_1229_septic_circles as base
from check_1229_septic_circles import DATA, SIZE, Q, field, check_roots

N = 32768


def fibres(constants):
    powers, log, rep, bar = constants

    def mul(a, b):
        return np.where((a != 0) & (b != 0), powers[(log[a]+log[b]) % (SIZE-1)], 0)

    x = np.flatnonzero(np.arange(SIZE) == rep)
    x = x[x > 1]
    square = mul(x, x)
    cube = mul(square, x)
    h0, h1 = mul(square, cube)^square^1, cube^x
    if not h0.all() or not h1.all():
        raise ArithmeticError('pole or zero')
    par = rep[powers[(log[h0]-log[h1]) % (SIZE-1)]]
    degree = np.where(bar[x] == x, 11, np.where(square == (x^1), 2, 22))
    count = np.bincount(par, weights=degree, minlength=SIZE)
    parents = x[count[x] == 5*degree]
    children = {int(t):[] for t in parents}
    for a, b in zip(x, par):
        if b in children:
            children[b].append(int(a))
    if Counter(zip(degree, count[x].astype(int))) != {
            (2, 2):1, (11, 0):72, (11, 55):114,
            (22, 0):76224, (22, 22):95325, (22, 110):19008}:
        raise ArithmeticError('fibre population')
    if Counter(map(len, children.values())) != {3:96, 5:19026}:
        raise ArithmeticError('child counts')
    wide = {t for t in children if bar[t] != t}
    above = {v:t for t in wide for v in children[t]}
    if len(above) != 5*len(wide) or any(bar[v] == v for v in above):
        raise ArithmeticError('non-disjoint degree-22 children')
    depths = Counter()
    for t in wide:
        depth = 0
        while t in above:
            depth += 1
            if depth > 13:
                raise ArithmeticError('long chain or cycle')
            t = above[t]
        depths[depth] += 1
    if [depths[i] for i in range(14)] != [
            9524,4720,2396,1205,586,295,139,73,38,15,7,5,3,2]:
        raise ArithmeticError('parent depths')
    indices = np.zeros(SIZE, dtype=bool)
    indices[parents] = True
    indices[x[indices[par]]] = True
    available = x[~indices[x] & (degree == 22)]
    small = x[(degree == 11) & ~np.isin(x, parents)]
    print('Parents', len(parents), 'outside', len(available), 'small', len(small))
    return children, small, available


def minor(rows, constants, n=N):
    bar = constants[-1]
    children, small, available = fibres(constants)
    parents = sorted(b for b in children if b == bar[b])
    columns = np.r_[small, available[:n-len(small)-len(parents)], parents]
    ptr, chunks = base.circle_block(rows, constants, columns, n-len(parents))
    ix = {int(a):i for i,a in enumerate(columns)}
    # The 22-degree children of the 11-degree parents were excluded.
    for b in parents:
        terms = [(1 << 16) | int(ix[b])]
        for a in children[b]:
            if a in ix:
                if bar[a] != a:
                    raise ArithmeticError("degree-22 child in selected columns")
                terms.append(((-1024 & 65535) << 16) | int(ix[a]))
        chunks.append(np.array(terms,dtype=np.uint32))
        ptr.append(ptr[-1]+len(terms))
    return np.array(ptr, dtype=np.uint32), np.concatenate(chunks)


def trace_lines(constants):
    powers, log, rep, bar = constants

    def mul(a, b):
        return np.where((a != 0) & (b != 0), powers[(log[a]+log[b]) % (SIZE-1)], 0)

    def key(c, d):
        if not (mul(c, bar[c]) == 1).all() or not (mul(c, bar[d]) == d).all():
            raise ArithmeticError('invalid trace line')
        return c.astype(np.int64)*SIZE+d

    x = np.arange(2, SIZE, dtype=np.int32)
    square = mul(x, x)
    cube = mul(square, x)
    h0, h1 = mul(square, cube)^square^1, cube^x
    if not h0.all() or not h1.all():
        raise ArithmeticError('pole or zero')
    y = powers[(log[h0]-log[h1]) % (SIZE-1)]
    z = square^bar[y]
    c = powers[(log[z]-log[bar[z]]) % (SIZE-1)]
    d = square^mul(c, y)
    labels = key(c[z != 0], d[z != 0])
    units = powers[(Q-1)*np.arange(Q+1)]
    for i in np.flatnonzero(z == 0):
        labels = np.r_[labels, key(units, square[i]^mul(units, y[i]))]
    lines, counts = np.unique(labels, return_counts=True)
    sizes = np.where(lines//SIZE != 1, 5, np.where(lines%SIZE == 1, 2, 3))
    full = lines[counts == sizes]
    c, d = full//SIZE, full%SIZE
    first = full.copy()
    for i in range(1, 22):
        c, d = mul(c, c), mul(d, d)
        first = np.minimum(first, key(c, d))
    if Counter(Counter(first).values()) != {1:1, 11:124, 22:1544}:
        raise ArithmeticError('trace orbits')
    print('Trace lines', len(full), 'orbits', len(np.unique(first)))


def geometry():
    from check_factor_base import polynomial
    x, h0, h1 = map(polynomial, (2, 37, 10))
    if (h0+h1)*(x*x+1)+h1 != (x+1)**5*(x*x+x+1):
        raise ArithmeticError('triple of distinct roots')
    if any(len(f.factor()[1]) != 1 for f in (h0, h0+h1)):
        raise ArithmeticError('binary quintics')
    exceptions = []
    for a in range(1, 23):
        for b in range(1, 23):
            s = 1
            while a % s == 0:
                if b*(Q-2*a)//s <= a*a+b*b:
                    exceptions.append((a,b,s))
                s *= 2
        if a > 1 and Q*a-2*a*a <= Q+1+91*(a-1)**2+2*a*a:
            raise ArithmeticError('point bound')
    if exceptions != [(16,1,8), (16,1,16), (16,2,16)]:
        raise ArithmeticError('asymmetric exceptions')
    if not (all(pow(2,1229,i) != 1 for i in range(2,155))
            and 90**2 < 4*Q < 91**2 and 190743-19122-94478-1669 == 75474
            and 190743-N-19008 == 138967):
        raise ArithmeticError('dimensions')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rank', action='store_true', help='generate moments on the GPU')
    parser.add_argument('--cpu', action='store_true', help='use Python integer arithmetic (slow)')
    parser.add_argument('--inputs', type=argparse.FileType('w'), help='export the required orbit labels')
    args = parser.parse_args()
    geometry()
    constants = field()
    trace_lines(constants)
    children, small, available = fibres(constants)
    powers, log, rep, bar = constants
    if len(small) != 72 or len(available) != 85824:
        raise ArithmeticError('column selection')
    omit = set(children) | set(small) | set(available[:N-186])
    reps = np.flatnonzero(rep == np.arange(SIZE))
    square = powers[2*log[reps] % (SIZE-1)]
    labels = [int(t) for t in reps[(reps > 1) & (square != (reps^1))] if t not in omit]
    if len(labels) != 138967 or any(t == bar[t] for t in labels):
        raise ArithmeticError('degree-22 inputs')
    if args.inputs:
        for t in labels:
            print(t, file=args.inputs)
    if args.rank or args.cpu:
        rows = np.loadtxt(DATA/'degree-1229-septic-circles.csv.gz', skiprows=1, delimiter=',', dtype=np.int32)
        check_roots(rows, constants)
        result = base.rank(rows, constants, N, args.cpu, matrix=minor)
        if result != json.loads((DATA/'degree-1229-joint-septics.json').read_text()):
            raise ArithmeticError('minor receipt')
        print('Verified joint minor of size', N+19008)
