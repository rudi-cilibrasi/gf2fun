"""Replay the complete relative degree-two frontier of the Seroussi quintic."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
import hashlib
import json
from math import gcd
from pathlib import Path

from check_1229_factor_base_orders import read_table
from check_1229_hermitian_descent import Q, bits, relation, relative_factor
from check_1229_seroussi_quartic_halves import signed_identity, verify as quartic_frontier
from check_1229_seroussi_quintic_pencil import ARCHIVE, reconstruct, require
from check_degree_1229 import COFACTOR
from check_factor_base import DATA, polynomial


PENCILS = DATA / 'degree-1229-quintic-quadratic-frontier.json.gz'
DIRECT = DATA / 'degree-1229-quintic-direct-quadratic-frontier.json.gz'
SHORTEST = DATA / 'degree-1229-quintic-short-source-frontier.json.gz'


def cubic_row(job):
    mask, entries, modulus = job
    require(len(entries) == 6, 'expected six Hermitian matrix entries')
    t = relative_factor(mask)
    row = {'hermitian': entries, 'relative_factor': [bits(c) for c in t.coeffs()]}
    coefficients = relation(mask, row)
    # The degree-three target occurs once, and cannot recur in a quadratic.
    signed = {p: (Q*e + COFACTOR//2) % COFACTOR - COFACTOR//2 for p, e in coefficients.items()}
    # Source degree at most 2(q+1), compact degree at most 12; take 20 conjugates.
    # Clearing h1^2 adds at most 80q to the exponents of the linear factors.
    require(all(-20*12*Q <= e <= 20*2*(Q+1)+80*Q and 40 % (p.bit_length()-1) == 0
                for p, e in signed.items()), f'unexpected cubic exponent or factor degree at {mask:#x}')
    signed_identity(mask, signed, polynomial(modulus), power=Q)
    return mask, signed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    select = parser.add_mutually_exclusive_group()
    select.add_argument('--direct', action='store_true', help='use the alternate cubic-source quintic pencil')
    select.add_argument('--short-source', action='store_true',
                        help='use the direct quintic equation and minimize the quadratic source counts')
    select.add_argument('--minimum-support', action='store_true',
                        help='minimize the number of distinct unknowns over all direct cubic choices')
    parser.add_argument('--backend', type=Path, help='compiled scripts/degree_1229_dyadic.cpp for the quartic-source pencil')
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--export', type=Path, help='write decimal binary masks and signed integer exponents')
    args = parser.parse_args()
    require(args.jobs > 0, 'positive worker count required')
    if args.direct or args.short_source or args.minimum_support:
        quintic = json.loads(ARCHIVE.read_text())
        source, receipt = reconstruct(quintic, cubic_sources=True)
        require(json.loads(json.dumps(receipt)) == quintic['cubic_source_receipt'],
                'incorrect cubic-source identity')
        terms = {mask: Q*e for mask, e in source.items()}
        pencil_file = SHORTEST if args.short_source else DIRECT
        if args.minimum_support:
            pencil_file = DATA / 'degree-1229-quintic-support-minimum.json.gz'
        count = 343
    else:
        if args.backend is None:
            parser.error('the quartic-source pencil requires --backend')
        terms = quartic_frontier(args.backend, args.jobs, None)
        pencil_file, count = PENCILS, 344
    cubics = sorted(p for p in terms if (p.bit_length()-1)//gcd(p.bit_length()-1, 20) == 3)
    with gzip.open(pencil_file, 'rt') as stream:
        archive = json.load(stream)
    matrices = archive['hermitian']
    require(len(cubics) == len(matrices) == count and all(p.bit_length() == 61 for p in cubics),
            'wrong incoming cubic frontier')
    model, logs = read_table()
    final = Counter(terms)
    jobs = ((p, h, model) for p, h in zip(cubics, matrices, strict=True))
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for p, row in pool.map(cubic_row, jobs):
            e = final.pop(p)
            weight, rem = divmod(e, Q)
            require(not rem, 'cubic coefficient is not divisible by q')
            for child, multiplicity in row.items():
                final[child] += weight*multiplicity
    final = {p: e for p, e in final.items() if e}
    target = int(json.loads(ARCHIVE.read_text())['binary_target'], 16)
    signed_identity(target, final, polynomial(model))
    unknown = Counter(p.bit_length()-1 for p in final if p not in logs)
    require(all(d//gcd(d,20) == 2 for d in unknown), 'a higher relative degree survives')
    lines = ''.join(f'{p} {e}\n' for p, e in sorted(final.items()))
    digest = hashlib.sha256(lines.encode()).hexdigest()
    require(digest == archive['signed_sha256'], 'combined signed frontier differs from archive')
    print(f'Replayed all {len(cubics)} cubic pencils. The signed q²-power identity has {len(final)} factors.')
    print('Known factor-base masks:', sum(p in logs for p in final))
    print('Remaining masks by binary degree:', dict(sorted(unknown.items())))
    print('Signed expansion SHA256:', digest)
    if args.export:
        args.export.write_text(lines)


if __name__ == '__main__':
    main()
