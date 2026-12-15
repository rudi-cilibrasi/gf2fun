"""Census binary Frobenius graphs and test rational powers against sparse roots.

Compile census_1229_binary_models.cpp and check_1229_binary_model_powers.cpp
with C++17, NTL and OpenMP. --projected uses the sparse.poly of
check_1229_norm_power_transfers.py. Optional cached signatures are the
blocks of check_1229_sparse_power_self.py.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import gcd
import os
from pathlib import Path
import subprocess
import sys

from check_1229_complete_factor_base_logs import full_logarithms
from check_degree_1229 import GROUP, KNOWN, N
from check_factor_base import DATA, polynomial
from check_three_point_sparse_pullbacks import require

RECORD = DATA/'degree-1229-binary-models.json'
SPARSE = 319583


def coprime(a, b):
    while b:
        if a.bit_length() < b.bit_length():
            a, b = b, a
        else:
            a ^= b << (a.bit_length()-b.bit_length())
    return a == 1


@lru_cache(None)
def shift(a):
    b = 0
    for i in range(a.bit_length()-1, -1, -1):
        b ^= (b << 1) ^ ((a >> i) & 1)
    return b


def orbit(a, b, d):
    def inv(x):
        return int(f'{x:0{d+1}b}'[::-1], 2)
    seen = set()
    stack = [(a, b)]
    while stack:
        u, v = stack.pop()
        if (u, v) in seen:
            continue
        seen.add((u, v))
        stack.extend([(inv(v), inv(u)), (shift(u^v), shift(v))])
    return sorted(seen)


def models():
    for d in range(2, 9):
        rows = []
        seen = set()
        for a in range(1, 2**(d+1)):
            for b in range(1 if a >= 2**d else 2**d, 2**(d+1)):
                if (a, b) in seen or not coprime(a, b):
                    continue
                group = orbit(a, b, d)
                require(group[0] == (a, b) and len(group) in (1, 2, 3, 6), 'orbit')
                seen.update(group)
                rows.append((a, b))
        require(len(seen) == 3*2**(2*d-1), 'binary map count')
        for q in (2048, 4096, -256, -512, -1024, -2048, -4096):
            if q < 0 and -q*d+1 < N:
                continue
            for a, b in rows:
                yield q, a, b


def anchor_check(anchor):
    table = full_logarithms()
    f, x = polynomial(anchor), polynomial(2)
    u = (x+1).xgcd(f)[1] % f
    require(polynomial(12)(u.pow_mod(1024, f)) % f ==
            (u*polynomial(55)(u.pow_mod(1024, f))) % f, 'height five')
    for j in (2, 3, 7):
        require(x.pow_mod(table[j], f) == polynomial(j), 'factor logarithm')
    exceptions = []
    total = strict = reps = 0
    for i, j, k in product(range(-16, 17), range(-16, 17), range(-8, 9)):
        pos = max(i, 0)+max(j, 0)+2*max(k, 0)
        height = max(pos, pos-i-j-2*k)
        if not 0 < height <= 16:
            continue
        total += 1
        strict += height < 16
        if (i, j, k) > (0, 0, 0) and (i%2 or j%2 or k%2):
            reps += 1
        index = gcd(GROUP, i+j*table[3]+k*table[7])
        if index > 1:
            exceptions.append((i, j, k, index))
    require((total, strict, reps) == (7576, 6166, 3262), 'unit counts')
    require(exceptions == [(-5, -3, -4, 46703), (5, 3, 4, 46703)], 'first exceptions')
    print('Anchor unit counts', total, strict, reps, exceptions)


def graph_check(args, rows):
    inputs = list(models())
    valid = set(inputs)
    require(len(valid) == len(inputs) == 153817, 'graph count')
    require(rows == sorted(rows) and len(set(map(tuple, rows))) == len(rows), 'rows')
    x = polynomial(2)
    counts = Counter()
    for q, a, b, m in rows:
        require((q, a, b) in valid, 'graph')
        d = max(a, b).bit_length()-1
        counts[q, d] += 1
        if d <= 5:
            require((q, a, b) == (-1024, 12, 55), 'minimal graph')
        f = polynomial(m)
        require(f.degree() == N and x.pow_mod(2**N, f) == x and
                f.gcd(x*x+x).degree() == 0, 'model factor')
        y = x.pow_mod(abs(q), f)
        v, w = (x, y) if q > 0 else (y, x)
        require((polynomial(a).compose_mod(v, f)+w*polynomial(b).compose_mod(v, f)) % f == 0,
                'Frobenius equation')
    require(counts[-1024, 5] == 1, 'minimum')
    for q in sorted(set(t[0] for t in inputs)):
        print(q, sum(r[0] == q for r in inputs), [counts[q, d] for d in range(5, 9)])
    if args.census:
        data = ''.join(f'{q} {a} {b}\n' for q, a, b in inputs)
        out = subprocess.check_output([args.census.resolve()], input=data, text=True)
        require(sorted([*map(int, s.split())] for s in out.splitlines()) == rows, 'census replay')


def scan(args, anchor, masks):
    receipt = json.loads((DATA/'degree-1229-sparse-power-self.json').read_text())
    require(sha256(args.projected.read_bytes()).hexdigest() == receipt['input_sha256'],
            'projected sparse rows')
    cmd = [args.scan.resolve(), args.projected.resolve()]
    if args.signatures:
        require(sys.byteorder == 'little', 'cached signatures require little endian')
        digest = sha256()
        for first in range(0, SPARSE, 2048):
            block = (args.signatures/f'2047-{first}.sig').read_bytes()
            require(len(block) == 8*1024*min(2048, SPARSE-first), 'signature block')
            digest.update(block)
        require(digest.hexdigest() == receipt['signatures_le64_sha256'], 'signature cache')
        cmd.append(args.signatures.resolve())
    inputs = f'{KNOWN} {anchor}\n'+''.join(f'{m}\n' for m in masks)
    out = subprocess.check_output(cmd, input=inputs, text=True)
    print(out, end='')
    require(out.splitlines() == [f'models {len(masks)} maps 60',
            f'factors {60*len(masks)+3262} sparse {SPARSE} reduced candidates 1 control 1 matches 0'],
            'comparison')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ('census', 'scan', 'projected', 'signatures'):
        parser.add_argument('--'+flag, type=Path)
    parser.add_argument('--jobs', type=int, default=10)
    args = parser.parse_args()
    if bool(args.projected) != bool(args.scan) or args.jobs < 1:
        parser.error('supply --scan and --projected together and use positive jobs')
    os.environ['OMP_NUM_THREADS'] = str(args.jobs)
    anchor = int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'], 16)
    anchor_check(anchor)
    rows = json.loads(RECORD.read_text())
    graph_check(args, rows)
    masks = sorted(set(row[3] for row in rows))
    require(len(rows) == len(masks) == 125, "distinct model masks")
    powers = range(1, 36871, 2)
    require(all(gcd(GROUP, a) == 1 for a in powers), 'power range')
    ratios = sum(gcd(a, b) == 1 for a in powers for b in range(1, 2048, 2))
    require(ratios == 15302895 and ratios*SPARSE*(60*len(masks)+3262) == 52632046288552170,
            "reduced ratio count")
    print('Distinct model masks', len(masks), 'ratios', ratios)
    if args.scan:
        scan(args, anchor, masks)
