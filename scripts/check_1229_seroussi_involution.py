"""Verify a degree-60 sparse-root norm and its reduction to 515 signed factors.

--both compares the Product and Seroussi equations.
--norms uses degree_1229_involution_norms.cpp to rebuild all 515 binary factors.
--backend uses degree_1229_dyadic.cpp for the 513 halving certificates.
--expand multiplies out every halving and checks the final support.
--log takes a proposed logarithm of the combined factor modulo C.
"""
import argparse
import json
import subprocess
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

Q = 1024


def involution(mask, backend=None):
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
    if backend:
        return regenerate(mask, matrix, n, residual, t, backend)

def regenerate(mask, matrix, n, residual, t, backend):
    """Recover 512 pairs of source roots by solving a binary trace equation."""
    a, b, c, d = matrix
    w = (n[1]/n[2]).sqrt()
    shift = n[2]/(n[0]+w*n[2])
    require(a*w**Q+b == w*(c*w**Q+d) and
            (c*w**Q+d)*shift**Q == (a+c*w)*shift, 'affine coordinate')
    beta = c/((a+c*w)*shift)

    def bits(v):
        return sum(int(x) << i for i, x in enumerate(v.to_list()))

    def trace(v):
        z = v
        for _ in range(9):
            z = z*z+v
        return z

    basis, kernel = {}, []

    def reduce_column(u, v):
        while u:
            i = u.bit_length()-1
            if i not in basis:
                basis[i] = u, v
                return None
            k, z = basis[i]
            u ^= k
            v += z
        return v

    power = w**0
    for _ in range(400):
        v = reduce_column(bits(trace(power)), power)
        if v is not None:
            kernel.append(v)
        power *= w
    sol = reduce_column(bits(beta), w+w)
    require(len(kernel) == 9 and sol is not None and trace(sol) == beta,
            'trace equation')
    values = [sol]
    for v in kernel:
        values += [z+v for z in values]
    require(len(set(map(bits, values))) == 512, 'quadratic count')
    l = (t.pow_mod(1 << 400, residual)+t).gcd(residual).monic()
    j = residual.monic()//l
    raw = [mask, bits(w), bits(l[0]), bits(j[1]), bits(j[0])]
    for v in values:
        require(trace(v) == beta, 'quadratic parameter')
        z = 1/(v*shift)
        raw.extend([bits(z), bits(w*w+z*(w+1/shift))])
    result = subprocess.run([backend.resolve()], input=' '.join(map(hex, raw))+'\n',
                            text=True, stdout=subprocess.PIPE, check=True)
    return [int(x, 16) for x in result.stdout.split()]



def verify(row, field, norms=None, name="seroussi"):
    if name == 'seroussi':
        j0, shift, vmask = 1178, 2831, 0x1b3f19cc4e3
    else:
        require(name == 'product', 'root')
        index = row['index']
        j0, shift, vmask = index % 1229, 149*(index//1229), int(row['denominator'], 16)
    g, u, v = map(poly, [2, 10, vmask])
    r = sparse_root(name, field).pow_mod(1 << j0, field)
    parent = poly(int(row['parent'], 16))
    require(parent.degree() == 1200 and irreducible(parent)
            and r*g.pow_mod(shift, field)*v % field == parent, 'parent')
    recovered = involution(mask_of(parent), norms)
    logs = full_logarithms()
    b = sum(logs[mask_of(f)]*k for f, k in v.factor()[1]) % G
    h = (1+2*logs[3]) % G
    require(g.pow_mod(b, field) == v and g.pow_mod(h, field) == u, 'known powers')
    masks = [int(row[key], 16) for key in
             ('linear_source', 'linear_residual', 'quadratic_residual')]
    masks.extend(int(x, 16) for x in row['quadratic_sources'])
    require(len(masks) == len(set(masks)) == 515, 'distinct factors')
    if recovered is not None:
        require(recovered[:3] == masks[:3] and sorted(recovered[3:]) == sorted(masks[3:]),
                'binary norm list')
        print('Reconstructed all 515 norms')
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
    offsets = [0, (-shift-b) % G, (400*h-shift-b) % G, (200*h-shift-b) % G]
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
    return sums.keys()


def joint(field, left, right):
    masks, source, denominator, e, r = left
    other, num, den, f, s = right
    require(set(masks).isdisjoint(other), 'common factor in short equations')
    require(gcd(e-f, G) == 1, 'relative shift')
    # Product over Seroussi. Each short equation supplies Y^Q.
    ratio = s*r.pow_mod(G-1, field) % field
    shifted = ratio*poly(2).pow_mod((e-f) % G, field) % field
    require(shifted.pow_mod(Q, field)*source*den.pow_mod(Q, field) % field ==
            num*denominator.pow_mod(Q, field) % field, 'ratio identity')
    require(all(x.pow_mod(G//p, field) != 1 for x in (ratio, shifted) for p in PRIMES),
            'ratio prime tests')
    print('Verified disjoint short lists and coprime indices of the two quotients')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--product', action='store_true')
    mode.add_argument('--both', action='store_true')
    parser.add_argument('--norms', type=Path)
    parser.add_argument('--backend', type=Path)
    parser.add_argument('--expand', action='store_true')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--log', type=lambda x: int(x, 0))
    args = parser.parse_args()
    if args.expand and not args.backend:
        parser.error('--expand requires --backend')
    if args.both and args.log is not None:
        parser.error('--log takes a single target')
    names = ('seroussi', 'product') if args.both else ('product' if args.product else 'seroussi',)
    modulus = int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())[
        'modulus_hex'], 16)
    field = poly(modulus)
    require(field.degree() == 1229 and irreducible(field), 'model')
    results, expanded = [], []
    for name in names:
        row = json.loads((DATA/f'degree-1229-{name}-involution.json').read_text())
        result = verify(row, field, args.norms, name)
        results.append(result)
        if args.log is not None:
            recover(field, *result[1:], args.log)
        if args.backend:
            expanded.append(halve(args, row, modulus, result[0]))
    if args.both:
        joint(field, *results)
        if args.expand:
            require(expanded[0].isdisjoint(expanded[1]), 'common binary degree-400 factor')
            print('Verified disjoint expanded lists')
