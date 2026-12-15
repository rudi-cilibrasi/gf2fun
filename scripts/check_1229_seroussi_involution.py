"""Verify a degree-60 Seroussi norm and its reduction to 515 signed factors.

--backend uses degree_1229_dyadic.cpp for the 513 halving certificates.
--expand multiplies out every halving and checks the final support.
--log takes a proposed logarithm of the combined factor modulo C.
"""
import argparse
import json
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from math import gcd
from pathlib import Path

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_cubic_constant_descent import field_context
from check_1229_cubic_projectivities import multiply, projective_order
from check_1229_degree57 import require
from check_1229_dyadic import native_rows
from check_1229_norm_height import sparse_root
from check_degree_1229 import COFACTOR as C, GROUP as G, KNOWN, PRIMES
from check_factor_base import DATA, irreducible, polynomial as poly
from period_coordinate import mask_of

CERT = DATA/'degree-1229-seroussi-involution.json'
Q = 1024


def involution(mask):
    field, ring = field_context(1200, mask)
    y = field.gen()
    h = (y**5+y**2+1)/(y**3+y)

    def triple(t):
        b, c = t.frobenius(400), t.frobenius(800)
        require(t != b, 'relative cubic')
        return c+t, (c+t)*b, c+b, (c+b)*t

    a, b, c, d = triple(h)
    raw = multiply((d, b, c, a), triple(y))
    matrix = tuple(x/raw[0] for x in raw)
    a, b, c, d = matrix
    require(c and a*d != b*c and a*y+b == h*(c*y+d)
            and all(x.frobenius(400) == x for x in matrix), 'projectivity')
    identity = field.one(), field.zero(), field.zero(), field.one()
    n = identity
    for _ in range(40):
        n = multiply(matrix, tuple(v.frobenius(10) for v in n))
    require(projective_order(n, identity) == 2, 'involution')
    t = ring.gen()
    target = (t+y)*(t+y.frobenius(400))*(t+y.frobenius(800))
    compact = (c*t+d)*(t**5+t**2+1)+(a*t+b)*(t**3+t)
    residual, rem = divmod(compact, target)
    require(not rem and residual.degree() == 3 and residual.gcd(residual.derivative()).is_one()
            and (t.pow_mod(1 << 400, residual)+t).gcd(residual).degree() == 1,
            'linear and quadratic residuals')


def verify(row, field):
    g, u, v = map(poly, [2, 10, 0x1b3f19cc4e3])
    r = sparse_root('seroussi', field).pow_mod(1 << 1178, field)
    parent = poly(int(row['parent'], 16))
    require(parent.degree() == 1200 and irreducible(parent)
            and r*g.pow_mod(2831, field)*v % field == parent, 'parent')
    involution(mask_of(parent))
    logs = full_logarithms()
    b = sum(logs[mask_of(f)]*k for f, k in v.factor()[1]) % G
    h = (1+2*logs[3]) % G
    require(g.pow_mod(b, field) == v and g.pow_mod(h, field) == u, 'known powers')
    masks = [int(row[key], 16) for key in
             ('linear_source', 'linear_residual', 'quadratic_residual')]
    masks.extend(int(x, 16) for x in row['quadratic_sources'])
    require(len(masks) == len(set(masks)) == 515, 'distinct factors')
    for i, mask in enumerate(masks):
        require(mask.bit_length() == (401 if i < 2 else 801)
                and irreducible(poly(mask)), 'factor')
    a, l, j, *others = map(poly, masks)
    source = a
    for t in others:
        source = source*t % field
    denominator = l*j % field
    require(source*u.pow_mod(400*Q, field) % field ==
            (parent*denominator % field).pow_mod(Q, field), 'involution identity')
    offsets = [0, (-2831-b) % G, (400*h-2831-b) % G, (200*h-2831-b) % G]
    for i, e in enumerate(offsets):
        require(all(gcd(e-z, G) == 1 for z in offsets[:i]), 'offset differences')
        y = r*g.pow_mod(-e % G, field) % field
        require(all(y.pow_mod(G//p, field) != 1 for p in PRIMES), 'known tests')
        if i == 2:
            require(y.pow_mod(Q, field)*denominator.pow_mod(Q, field) % field == source,
                    'combined factor')
    print('Verified parent, 515 factors, four offsets and 16 prime tests')
    return masks, source, denominator, offsets[2], r


def recover(field, source, denominator, offset, r, value):
    g = poly(2)
    require(g.pow_mod(KNOWN*(Q*value % C), field)*denominator.pow_mod(KNOWN*Q, field)
            % field == source.pow_mod(KNOWN, field), 'projected combined logarithm')
    index = gcd(C, offset+value)
    require(r.pow_mod(G//index, field) == 1, 'order')
    print('Exact order', G//index, 'primitive', index == 1)


def halve(args, row, modulus, masks):
    pairs = list(zip(masks[2:], row['pencils'], strict=True))
    require(native_rows(args.backend, 'replay-lines', modulus, pairs)
            == [(m, 1029, 20) for m, _ in pairs], 'pencils')
    print('Verified 513 pencils')
    if not args.expand:
        return

    def expand(pair):
        edges = native_rows(args.backend, 'expand-lines', modulus, [pair])
        require(len(edges) == 1029 and all(p == pair[0] and x.bit_length() == 401
                                          for p, x, a, b in edges), 'children')
        return [(x, a-Q*b) for _, x, a, b in edges]

    sums = Counter({masks[0]: Q, masks[1]: -Q**2})
    with ThreadPoolExecutor(args.jobs) as pool:
        for i, edges in enumerate(pool.map(expand, pairs)):
            for x, weight in edges:
                sums[x] += (-Q if i == 0 else 1)*weight
    require(Counter(sums.values()) == {1: 524800, Q: 1, -Q: 3073, Q**2: 4, -Q**2: 1},
            'signed factor counts')
    print('Verified 527879 distinct factors of binary degree 400')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', type=Path)
    parser.add_argument('--expand', action='store_true')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--log', type=lambda x: int(x, 0))
    args = parser.parse_args()
    if args.expand and not args.backend:
        parser.error('--expand requires --backend')
    row = json.loads(CERT.read_text())
    modulus = int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())[
        'modulus_hex'], 16)
    field = poly(modulus)
    require(field.degree() == 1229 and irreducible(field), 'model')
    masks, *params = verify(row, field)
    if args.log is not None:
        recover(field, *params, args.log)
    if args.backend:
        halve(args, row, modulus, masks)
