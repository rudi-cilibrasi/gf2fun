"""Check sibling multiplicative identities and additive separation of sparse-root orbits.

Requires python-flint. The default checks the full support census, a literal
sibling identity, and four-sum recovery of the Seroussi and Product roots.
For the full additive comparison build the NTL backend:

    c++ -std=c++17 -O3 -march=native -fopenmp scripts/check_1229_sparse_additive_orbits.cpp -lntl -lgmp -o /tmp/additive-orbits
    python scripts/check_1229_sparse_siblings.py --coordinates all.bin --backend /tmp/additive-orbits --threads 2

This also unfolds both sibling products using all conjugates in the common
field. To generate all.bin, build scripts/check_1229_common_roots.cpp with the
same flags and libraries, then run scripts/check_1229_common_roots.py with its
backend path and --write-coordinates all.bin. The additive pass uses 6 GiB.
"""
import argparse
import csv
import gzip
import hashlib
import io
import json
import subprocess
from collections import defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path

from flint import fmpz
from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def catalogue():
    data = gzip.decompress(SUPPORTS.read_bytes())
    require(hashlib.sha256(data).hexdigest() == SUPPORT_DIGEST, 'incorrect sparse support catalogue')
    supports, failures = [], []
    for row in csv.DictReader(io.StringIO(data.decode())):
        taps = tuple(int(row[key]) for key in 'abc')
        supports.extend((taps, tuple(N-i for i in reversed(taps))))
        failures.extend([int(row['missing_mask'])]*2)
    require(len(supports) == len(set(supports)) == 639166, 'incorrect oriented support count')
    return supports, failures


def sibling_census(supports, failures):
    # All pentanomials sharing a pair of taps; every distinct one-tap
    # replacement of a given source occurs exactly once through this index.
    shared = defaultdict(list)
    for a,b,c in supports:
        shared[a,b].append(c)
        shared[a,c].append(b)
        shared[b,c].append(a)
    covered = set()
    literal = symmetric = 0
    for index,(a,b,c) in enumerate(supports):
        by_odd_part = defaultdict(list)
        for i,j,t in ((a,b,c), (a,c,b), (b,c,a)):
            for v in shared[i,j]:
                d = abs(t-v)
                if d:
                    power = d & -d
                    by_odd_part[d//power].append((power,min(t,v),t,v))

        unit = exact = midpoint = False
        for group in by_odd_part.values():
            for (b1,h1,t1,v1),(b2,h2,t2,v2) in combinations(group,2):
                exponent = (b2*h1-b1*h2)//min(b1,b2)
                if gcd(exponent,GROUP) == 1:
                    unit = True
                    exact |= abs(exponent) == 1
                    midpoint |= t1 == t2 and v1+v2 == 2*t1
        if unit:
            require(not failures[index], 'covered source fails a known prime test')
            covered.add(index)
        literal += exact
        symmetric += midpoint

    pairs = len({index//2 for index in covered})
    require((len(covered),pairs,literal,symmetric) == (111089,55560,116,3864), 'incorrect sibling census')
    print(f'Two sibling evaluations recover roots from {len(covered):,} oriented supports '
          f'in {pairs:,} reciprocal classes. {literal} have a literal exponent ±1, '
          f'and {symmetric:,} have a symmetric-tap witness.')


def value(taps, x, field):
    return 1 + x.pow_mod(N,field) + sum((x.pow_mod(i,field) for i in taps),polynomial(0))


def fingerprint(elements):
    data = b''.join(mask_of(w).to_bytes((N+7)//8,'little') for w in elements)
    return hashlib.sha256(data).hexdigest()


F, G, H = (1,3,740), (3,196,740), (3,391,740)


def sibling_example(field, r):
    g, h = value(G,r,field), value(H,r,field)
    require(value(F,r,field) == 0 and g*g % field == r*h % field and h != 0,
            'incorrect literal sibling identity')
    require(all(z.pow_mod(GROUP//p,field) != 1 for z in (r,g,h) for p in PRIMES),
            'known order component missing')
    return g, h


def four_sum_example(model, field):
    r,s = [polynomial(int(model['sparse_root_hex'][k],16)) for k in ('seroussi','product')]
    require(value((2,6,15),r,field) == value((27,50,77),s,field) == 0, 'incorrect sparse roots')

    def inverse(v):
        return v.xgcd(field)[1] % field

    ir,i_s = inverse(r),inverse(s)
    terms = [r+s,ir+i_s,r*r % field+s,ir*ir % field+i_s]
    a,b = (terms[i]*inverse(terms[i+1]) % field for i in (0,2))
    require(a == r*s % field and b == r*r*s % field and
            b*inverse(a) % field == r and a*a*inverse(b) % field == s,
            'four mixed sums do not recover the two roots')
    require(all(z.pow_mod(GROUP//p,field) != 1 for z in terms for p in PRIMES),
            'mixed sum missing a known prime')
    require(fingerprint(terms+[r,s]) == 'ae607b28a3e69f47d066a52ccc37f7df1d6b796775d95fca2a643d6ee867f65f',
            'wrong common-field orientation')


def unfold_siblings(coordinates, supports, model, field):
    ref = json.loads((DATA/'degree-1229-common-root-coordinates.json').read_text())
    with coordinates.open('rb') as fp:
        require(hashlib.file_digest(fp,'sha256').hexdigest() == ref['sha256'],
                'incorrect normal-coordinate catalogue')
        period = polynomial(int(model['period_hex'],16))
        basis = []
        for _ in range(N):
            basis.append(mask_of(period))
            period = period*period % field
        roots = []
        for taps in (F,G,H):
            fp.seek(160*supports.index(taps))
            normal = int.from_bytes(fp.read(160),'little')
            bits = 0
            for i,term in enumerate(basis):
                if (normal>>i) & 1:
                    bits ^= term
            root = polynomial(bits)
            require(value(taps,root,field) == 0, 'root fails its pentanomial')
            roots.append(root)

    r,a,b = roots
    g,h = sibling_example(field,r)
    for root,want in zip((a,b),(g,h)):
        conjugate = root
        product = polynomial(1)
        for _ in range(N):
            product = product*(r+conjugate) % field
            conjugate = conjugate*conjugate % field
        require(conjugate == root and product == want, 'incorrect product over conjugates')
    require(fingerprint(roots+[g,h]) == '805e682259e346c896cfd1a390407c7c04b3801c86d040cc031c5f8e9ef5aef1',
            'incorrect unfolded sibling coordinates')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--coordinates',type=Path)
    ap.add_argument('--backend',type=Path)
    ap.add_argument('--threads',type=int,default=2)
    args = ap.parse_args()
    if args.threads < 1 or bool(args.coordinates) != bool(args.backend):
        ap.error('use positive --threads and supply --coordinates and --backend together')
    require(fmpz(N).is_prime() and fmpz(307).is_prime() and N-1 == 4*307 and
            all(pow(2,(N-1)//p,N) != 1 for p in (2,307)), 'Phi_1229 is not irreducible')
    supports, failures = catalogue()
    sibling_census(supports,failures)
    for taps in (F,G,H):
        require(taps in supports, 'example missing from the sparse catalogue')
    sibling_example(polynomial((1<<N)+1+sum(1<<i for i in F)),polynomial(2))
    model, = [m for m in json.loads((DATA/'degree-1229-frobenius-models.json').read_text())
              if m['q'] == 1024]
    field = polynomial(int(model['modulus_hex'],16))
    four_sum_example(model,field)
    print('The literal sibling and four-sum identities pass in the original fields.',flush=True)
    if args.backend:
        unfold_siblings(args.coordinates,supports,model,field)
        subprocess.run([args.backend.resolve(),args.coordinates,str(args.threads)],check=True)


if __name__ == '__main__':
    main()
