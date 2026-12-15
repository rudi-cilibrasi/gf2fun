"""Check the degree-1229 logarithm relations with constants of degree 22."""
import argparse
from hashlib import sha256
import json
from math import gcd
from pathlib import Path

import numpy as np

from check_1229_quintic_subline_rank import moments, residue_hash
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA
from phase2_minpoly import half_gcd_minpoly

Q = 2048
SIZE = Q*Q
N = 16384
CSV = 'center,norm_radius,root0,root1,root2,root3,root4,root5,root6'


def field():
    x = 1
    powers = np.empty(SIZE-1, dtype=np.int32)
    for i in range(SIZE-1):
        powers[i] = x
        x <<= 1
        if x >= SIZE:
            x ^= SIZE+3
    if x != 1 or np.unique(powers).size != SIZE-1:
        raise ArithmeticError('constant field')
    log = np.zeros(SIZE, dtype=np.int32)
    log[powers] = np.arange(SIZE-1)
    elems = np.arange(SIZE, dtype=np.int32)
    square = np.r_[np.int32(0), powers[2*log[1:] % (SIZE-1)]]
    rep = elems.copy()
    conj = elems
    for _ in range(21):
        conj = square[conj]
        rep = np.minimum(rep, conj)
    bar = np.r_[np.int32(0), powers[Q*log[1:].astype(np.int64) % (SIZE-1)]]
    return powers, log, rep, bar


def minor(rows, constants, n=N):
    powers, log, rep, bar = constants
    reps = np.flatnonzero(rep == np.arange(SIZE))
    deg11 = reps[(bar[reps] == reps) & (reps > 1)]
    deg22 = reps[(bar[reps] != reps) & (bar[reps] != (reps ^ 1))]
    if len(reps) != 190746 or len(deg11) != 186:
        raise ArithmeticError('orbit counts')
    columns = np.r_[deg11, deg22[:n-186]]
    ptr, chunks = circle_block(rows, constants, columns, n)
    return np.array(ptr, dtype=np.uint32), np.concatenate(chunks)


def circle_block(rows, constants, columns, n):
    """Pack n circle equations on the given ordered orbit labels."""
    powers, log, rep, bar = constants
    if len(columns) > 65536 or len(np.unique(columns)) != len(columns):
        raise ArithmeticError('invalid columns')
    ix = np.full(SIZE, -1, dtype=np.int32)
    ix[columns] = np.arange(len(columns))
    ix = ix[rep]
    selected = rows[bar[rows[:, 0]] != rows[:, 0]]
    idx = (np.arange(n)*65537) % len(selected)
    if len(np.unique(idx)) != n:
        raise ArithmeticError('row permutation')
    offsets = (Q-1)*np.arange(Q+1)
    ptr, chunks = [0], []
    for b, rho, *roots in selected[idx]:
        shift = (int(log[rho])*(Q//2)) % (SIZE-1)
        points = b ^ powers[(shift+offsets) % (SIZE-1)]
        hits = ix[points]
        rhs = ix[roots]
        left = hits[hits >= 0]
        right = rhs[rhs >= 0]
        # Keep repeated contributions. The H1 factors have degree one.
        parts = np.r_[(1 << 16) | left, ((-1024 & 65535) << 16) | right.astype(np.int64)]
        chunks.append(parts.astype(np.uint32))
        ptr.append(ptr[-1]+len(parts))
    return ptr, chunks


def rank(rows, constants, n=N, cpu=False, matrix=minor):
    ptr, terms = matrix(rows, constants, n)
    print('Minor', n, 'entries', len(terms), 'min', min(np.diff(ptr)), flush=True)
    seq, scaling = moments(ptr, terms, 2048, cpu)
    result = dict(n=n, entries=len(terms), moments=residue_hash(seq, GROUP), polys=[])
    print('Sequence', result['moments'], flush=True)
    constant = 0
    for m in (*PRIMES, COFACTOR):
        coeffs = half_gcd_minpoly([x % m for x in seq], m, certify_rank=True)
        if len(coeffs) != n+1 or gcd(coeffs[0], m) != 1:
            raise ArithmeticError('defective recurrence')
        result['polys'].append(residue_hash(coeffs, m))
        z = GROUP//m
        constant += coeffs[0]*z*pow(z, -1, m)
    result['det'] = (-1)**n*constant*pow(scaling, -1, GROUP) % GROUP
    if gcd(result['det'], GROUP) != 1:
        raise ArithmeticError('nonunit minor')
    return result


def compression():
    """Check the 104-factor identity and disjoint changes of formal logarithms."""
    from check_1229_complete_factor_base_logs import full_logarithms
    from check_1229_isogeny_logs import pullback
    from check_factor_base import polynomial
    from period_coordinate import mask_of
    from collections import Counter

    x = polynomial(2)
    f = polynomial(int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'], 16))
    masks = {mask_of(p) for p, e in (x**Q+x).factor()[1] if p.degree() == 11}
    if len(masks) != 186:
        raise ArithmeticError('degree eleven')
    split = {}
    shapes = Counter()
    for m in masks:
        terms = [mask_of(p) for p, e in polynomial(pullback(m)).factor()[1] for _ in range(e)]
        shapes[tuple(sorted(t.bit_length()-1 for t in terms))] += 1
        if set(terms) <= masks:
            split[m] = set(terms)
    if shapes != {(11,)*5:18, (11,22,22):96, (55,):72}:
        raise ArithmeticError('pullback shapes')
    children = set().union(*split.values())
    parents = set(split)
    if len(children) != 90 or len(children & parents) != 8:
        raise ArithmeticError('incidence counts')
    q = 1024
    weights = Counter({p:q for p in masks-children})
    weights.update(parents)
    if Counter(weights.values()) != {1:8, q:86, q+1:10}:
        raise ArithmeticError('compression')
    log = full_logarithms()[3]
    e = (q*(q+198)*(1+2*log)+q*(1+log)) % GROUP
    rhs = x.pow_mod(e, f)
    for p, w in weights.items():
        rhs = rhs*polynomial(p).pow_mod(w, f) % f
    if gcd(e, GROUP) != 1 or polynomial(13).pow_mod(q*q, f) != rhs:
        raise ArithmeticError('cubic identity')

    # Give each parent one leaf for its own change and one per nested parent.
    leaves = {p:sorted(row-parents) for p, row in split.items()}
    used = set()
    for p in sorted(weights):
        delta = Counter({p:q})
        if p in parents:
            delta[leaves[p].pop()] = 1
            for a, row in split.items():
                if p in row:
                    delta[leaves[a].pop()] = -q
        if used.intersection(delta) or gcd(GROUP, sum(delta.values())) != 1:
            raise ArithmeticError('disjointness or target')
        used.update(delta)
        if any(delta[a] != q*sum(delta[b] for b in row) for a, row in split.items()):
            raise ArithmeticError('homogeneous law')
    print('104-term cubic identity and 104 disjoint variations verified')
    return dict(offset=hex(e), factors={hex(p):weights[p] for p in sorted(weights)})


def check_roots(rows, constants):
    powers, log, rep, bar = constants

    def mul(a, b):
        return np.where((a != 0) & (b != 0), powers[(log[a]+log[b]) % (SIZE-1)], 0)

    b, r = rows[:, :1], rows[:, 1:2]
    x = rows[:, 2:]
    if (rows.shape != (94427, 9) or (r == 0).any() or (r != bar[r]).any()
            or (np.diff(x, axis=1) <= 0).any() or (rep[b] != b).any()
            or len(np.unique(b.astype(np.int64)*SIZE+r)) != len(rows)):
        raise ArithmeticError('circle list')
    square = mul(x, x)
    cube = mul(x, square)
    h0, h1 = mul(square, cube)^square^1, cube^x
    if (mul(h0^mul(b, h1), square^bar[b]) != mul(r, h1)).any():
        raise ArithmeticError('septic roots')
    print('94427 septics with seven distinct roots verified')


if __name__ == '__main__':
    import gzip
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rank', action='store_true', help='replay the GPU computation')
    parser.add_argument('--cpu', action='store_true', help='replay with Python integers (slow)')
    parser.add_argument("--secants", type=Path, help="export directory of check_1229_complete_real_secants.py")
    parser.add_argument('--csv', type=Path, help='compare regenerated census')
    args = parser.parse_args()
    if args.secants:
        from check_1229_product_endpoint_equations import calibrated
        known, _ = calibrated(args.secants)
        degrees = {m.bit_length()-1 for m in known if (m.bit_length()-1) % 11 == 0}
        if degrees != {638, 748, 1276, 1496}:
            raise ArithmeticError("fixed degrees divisible by eleven")
    receipt = json.loads((DATA/'degree-1229-septic-circles.json').read_text())
    if compression() != receipt['compression']:
        raise ArithmeticError('cubic receipt')
    path = DATA/'degree-1229-septic-circles.csv.gz'
    raw = gzip.decompress(path.read_bytes())
    if (sha256(raw).hexdigest() != receipt['sha256'] or raw.splitlines()[0].decode() != CSV or
            args.csv and args.csv.read_bytes() != raw):
        raise ArithmeticError('census digest')
    rows = np.loadtxt(path, skiprows=1, delimiter=',', dtype=np.int32)
    constants = field()
    check_roots(rows, constants)
    if args.rank or args.cpu:
        if rank(rows, constants, cpu=args.cpu) != receipt['rank']:
            raise ArithmeticError('rank receipt')
        print('Unit minor of size', N)
