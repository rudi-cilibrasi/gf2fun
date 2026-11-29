"""Check the real Hermitian descents of 1,112 degree-50 children in the q=1024 coordinate.

The --frontier input is the sorted <Qi mask/exponent file from
check_1229_real_quintic_frontier.py. Use --examples for the two minimum-support
children. With --census-backend, also rebuild every real symmetric kernel from
all 5,288,031 binary quintics using the compiled real_quintic_children.cpp.
"""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import cache
import gc
import gzip
import hashlib
import json
from math import gcd
from pathlib import Path
from struct import Struct
import subprocess

from check_1229_cubic_constant_descent import field_context
from check_1229_factor_base_orders import read_logs, read_table
from check_1229_octic_norms import fixed_masks
from check_1229_power_images import split_log_table
from check_1229_seroussi_quartic_halves import signed_identity
from check_1229_seroussi_quintic_pencil import factor_norm, require
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial


ARCHIVE = DATA/'degree-1229-real-quintic-children.json.gz'
RECORD = Struct('<Qi')
Q = 1024


@cache
def field_and_catalogue():
    model, _ = read_table()
    return polynomial(model), fixed_masks()


def serialize(terms):
    return ''.join(f'{p} {e}\n' for p,e in sorted(terms.items()) if e).encode()


def verify_known_order(terms, known, field):
    _, logs = split_log_table()
    logs.update(read_logs(DATA/'degree-1229-linearized-logs.csv.gz'))
    masks = terms.keys() & known
    require(masks <= logs.keys(), 'missing projected logarithm for the minimum example')
    offset = sum(terms[p]*logs[p] for p in masks) % COFACTOR
    groups = defaultdict(lambda: polynomial(1))
    for p in masks:
        e = terms[p]
        groups[e] = groups[e]*polynomial(p) % field
    value = polynomial(1)
    for e, factors in groups.items():
        value = value*factors.pow_mod(e % GROUP, field) % field
    require(value.pow_mod(KNOWN, field) == polynomial(2).pow_mod(KNOWN*offset, field)
            and gcd(offset, COFACTOR) == 1 and all(value.pow_mod(GROUP//p, field) != 1 for p in PRIMES),
            'known part does not have full order')


def all_multiplier_orders(backend, jobs, additional, field):
    from check_1229_seroussi_prescribed_poles import check_orders

    model, logs = split_log_table()
    logs.update(read_logs(DATA/'degree-1229-linearized-logs.csv.gz'))
    extra = {int(k,16):v for k,v in additional.items()}
    needed = {m for factors in jobs for m,_ in factors} - logs.keys()
    require(needed == extra.keys() and len(extra) == 12, 'new numerical catalogue differs')
    generator = polynomial(2).pow_mod(KNOWN, field)
    for mask, e in extra.items():
        require(0 <= e < COFACTOR and polynomial(mask).pow_mod(KNOWN,field) == generator.pow_mod(e,field),
                'extra terminal logarithm fails')
    logs.update(extra)
    require(sum(map(len,jobs)) == 572330 and check_orders(backend.resolve(), model, logs, jobs) == [1]*1112,
            'a signed known multiplier is not primitive')
    exponents = [sum(logs[p]*e for p,e in factors) % COFACTOR for factors in jobs]
    differences = 1
    for i, e in enumerate(exponents):
        for prior in exponents[:i]:
            differences = differences*(e-prior) % COFACTOR
    require(gcd(differences, COFACTOR) == 1, 'two projected logarithms agree at a cofactor prime')
    print('All 1,112 known multipliers have order 2^1229-1 and distinct logarithms modulo every prime of C.')


def choices(frontier, archive, dyadic, poles):
    from check_1229_dyadic import native_rows
    from check_1229_real_quintic_frontier import metadata, ordinary_batch
    from check_1229_seroussi_prescribed_poles import check_pencils

    model, _ = read_table()
    rows = [tuple(int(v,16) for v in r) for r in metadata('seroussi-prescribed-poles')['rows']]
    cubic = metadata('seroussi-cubic-pencil')
    constants = int(cubic['field_modulus'],16)
    root = metadata('sieved-quotients')['roots']['seroussi']
    head = [int(root[side]['mask_hex'],16) for side in ('numerator','denominator')]
    incoming = native_rows(dyadic, 'expand-lines', model, zip(head, root['halving_steps'], strict=True))
    ancestor = int(cubic['child'],16)
    require(int(cubic['parent'],16) == head[0]
            and [(p,s,c) for p,h,s,c in incoming if h == ancestor] == [(head[0],1,0)],
            'degree-300 ancestor does not have coefficient +1 in the whole-root equation')
    edges = check_pencils(poles.resolve(), model, constants, rows)
    selected = {}
    for (parent, _, _, _), row in zip(rows, edges, strict=True):
        selected.setdefault(parent, row)
    require(len(selected) == 210, 'incomplete prescribed lines')
    incidence = Counter(p for row in selected.values() for p in row)
    require(Counter(incidence.values()) == {1:216088, 2:1}, 'unexpected prescribed-line intersection')
    require(Counter(sum(incidence[p] == 1 for p in row) for row in selected.values()) ==
            {1029:208, 1028:2}, 'insufficient private markers')
    children = {int(r[1],16) for r in archive['records']}
    with frontier.open('rb') as source:
        # Every ordinary mask is absent from every prescribed line.
        for block in iter(lambda: source.read(RECORD.size*65536), b''):
            require(not any(p in incidence for p,_ in RECORD.iter_unpack(block)), 'nonprivate prescribed mask')
    pairs = list(zip(sorted(selected), archive['ordinary_switch_indices'], strict=True))
    histogram = Counter()
    ordinary = {}
    for i in range(0,len(pairs),12):
        batch = ordinary_batch(pairs[i:i+12], dyadic, model)
        for parent, line in batch.items():
            require(ordinary.keys().isdisjoint(line), 'shared ordinary marker')
            ordinary.update({p:(parent,e) for p,e in line.items()})
            histogram[len(children & line.keys())] += 1
    weights = {}
    present = set()
    with frontier.open('rb') as source:
        for block in iter(lambda: source.read(RECORD.size*65536), b''):
            for p,e in RECORD.iter_unpack(block):
                if p in ordinary:
                    parent, coefficient = ordinary[p]
                    w, rem = divmod(e, coefficient)
                    require(not rem and w and weights.setdefault(parent,w) == w, 'incorrect ordinary-line weight')
                    present.add(p)
    require(present == ordinary.keys() and histogram == {0:169,1:36,2:5}
            and len(children-ordinary.keys()) == 1066, 'incorrect stable-child population')
    require(all(gcd(w,COFACTOR) == 1 for w in weights.values())
            and all(gcd(r[2],COFACTOR) == 1 for r in archive['records']), 'a marker weight is not a unit')
    print('1,066 children lie on fixed lines. The switchable lines carry 0, 1 or 2 children in 169, 36 or 5 cases.')
    print('The choices yield 2^1235 * 3^36 * 5^5 distinct signed whole-root frontiers.')


def check_row(work):
    from check_1229_hermitian_descent import (
        K, T, binary_factors, coefficient_norm, element, matrix, numerator, pencil, product,
    )

    record, directory = work
    index, mask, weight, coordinates, coeffs, count, digest = record
    mask = int(mask, 16)
    h = matrix(list(map(element, coordinates)))
    require(all(v.frobenius(10) == v for row in h for v in row), 'matrix is outside the real field')
    a,b,c,u,v,w = map(element, coordinates)
    require((a*b*c+a*w*w+b*v*v+c*u*u).is_zero() and (a*b != u*u or a*c != v*v or b*c != w*w),
            'incorrect symmetric matrix rank')
    target = K(list(map(element, coeffs)))
    require(target.degree() == 5 and target.is_irreducible() and target.leading_coefficient().is_one()
            and coefficient_norm(target, 10) == polynomial(mask), 'invalid real quintic factor')
    rest, rem = divmod(numerator(h), target)
    require(rem.is_zero() and not rest.is_zero() and all(f.degree() <= 2 for f,_ in rest.factor()[1]),
            'compact residual contains a place above degree two')
    source = sum((v*T**(i+Q*j) for i,row in enumerate(h) for j,v in enumerate(row)), K.zero())
    members = pencil(h)
    require(len(members) == Q+1 and product(members.copy()).monic() == source.monic(),
            'source pencil does not factor the Hermitian form')
    double_norm = Counter()
    for f in members:
        double_norm.update(factor_norm(f))
    require(all(e % 2 == 0 for e in double_norm.values()), 'source coefficient norm is not a square')
    terms = Counter({p:e//2 for p,e in double_norm.items()})
    terms.update({2:20*Q, 3:40*Q})
    terms.subtract({p:Q*e for p,e in binary_factors(coefficient_norm(rest, 10)).items()})
    terms = {p:e for p,e in terms.items() if e}
    field, known = field_and_catalogue()
    signed_identity(mask, terms, field, power=Q)
    unknown = {p:e for p,e in terms.items() if p not in known}
    require(len(unknown) == count and all(p.bit_length() == 41 for p in unknown)
            and hashlib.sha256(serialize(unknown)).hexdigest() == digest, 'signed unknowns differ')
    if directory:
        (directory/f'{mask:x}.txt').write_bytes(serialize(terms))
    return mask, weight, terms, count


def decode_census(row):
    from check_1229_hermitian_descent import F, K, bits, coefficient_norm, matrix, numerator

    index, mask, weight, generator, *entries = row
    field, ring = field_context(50, mask)
    u = field([(generator >> j) & 1 for j in range(50)])
    minimal = ring.one()
    for i in range(10):
        minimal *= ring.gen()+u.frobenius(i)
    require(all(v.is_zero() or v.is_one() for v in minimal.coeffs()), 'nonbinary subfield polynomial')
    binary = K([int(v.is_one()) for v in minimal.coeffs()])
    root = min((s for s,_ in binary.roots()), key=bits)
    images = {0: F.zero()}
    for i in range(10):
        value, image = bits(u**i), root**i
        images.update({source ^ value: dest+image for source,dest in images.items()})
    require(len(images) == 1024 and len(entries) == 6, 'invalid subfield embedding')
    coords = [images[n] for n in entries]
    require(any(not v.is_zero() for v in coords[:3]), 'unexpected alternating kernel')
    form = numerator(matrix(coords))
    absolute = K([(mask >> j) & 1 for j in range(51)])
    target = form.gcd(absolute).monic()
    require(target.degree() == 5 and coefficient_norm(target, 10) == polynomial(mask),
            'incorrect target in normalized real kernel')
    rest = form//target
    if any(p.degree() > 2 for p,_ in rest.factor()[1]):
        return None
    return index, mask, weight, list(map(bits, coords)), list(map(bits, target.coeffs()))


def verify_census(frontier, backend, records, jobs):
    proc = subprocess.run([str(backend.resolve()), str(frontier.resolve())], text=True, capture_output=True, check=True)
    lines = proc.stdout.splitlines()
    require(lines[-1] == 'TOTAL 5288031 5139 0', 'incorrect total, rank-two count, or kernel defect count')
    raw = [tuple(map(int,line.split())) for line in lines[:-1]]
    require(len(raw) == len({r[0] for r in raw}) == 5139, 'repeated or missing rank-two kernel')
    found = {}
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for result in pool.map(decode_census, raw, chunksize=8):
            if result:
                index, mask, weight, h, target = result
                found[index] = [hex(mask), weight, h, target]
    require(found == {r[0]:r[1:5] for r in records}, 'smooth real pencils differ from archive')
    print('All 5,288,031 real kernels have dimension one. Of 5,139 rank-two forms, 1,112 are smooth.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--frontier', type=Path, default=Path('signed.bin'))
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--examples', action='store_true', help='verify just the two 241-label equations')
    parser.add_argument('--export', type=Path, help='directory for the full decimal signed equations')
    parser.add_argument('--census-backend', type=Path, help='compiled scripts/real_quintic_children.cpp')
    parser.add_argument('--orders-backend', type=Path,
                        help='verify all known products using check_1229_seroussi_prescribed_poles.cpp')
    parser.add_argument('--choice-backends', type=Path, nargs=2, metavar=('DYADIC','POLES'),
                        help='verify independent changes using degree_1229_dyadic.cpp and the prescribed-pole backend')
    args = parser.parse_args()
    require(args.jobs >= 1, 'worker count must be positive')
    if args.orders_backend and args.examples:
        parser.error('--orders-backend requires all 1,112 equations')
    with gzip.open(ARCHIVE, 'rt') as stream:
        archive = json.load(stream)
    with args.frontier.open('rb') as source:
        require(hashlib.file_digest(source, 'sha256').hexdigest() == archive['frontier_sha256']
                and args.frontier.stat().st_size == RECORD.size*(archive['count']+2), 'incorrect input frontier')
        records = archive['records']
        require(len(records) == len({r[1] for r in records}) == 1112, 'incorrect child count')
        for index,mask,weight,*_ in records:
            source.seek(index*RECORD.size)
            require(RECORD.unpack(source.read(RECORD.size)) == (int(mask,16),weight), 'missing incoming coefficient')
    if args.census_backend:
        verify_census(args.frontier, args.census_backend, records, args.jobs)
    if args.choice_backends:
        choices(args.frontier, archive, *args.choice_backends)
    if args.examples:
        records = [r for r in records if r[5] == 241]
        require({int(r[1],16) for r in records} == {0x5BE675F6B3037,0x767830E064415}, 'incorrect minimum examples')
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    field, known = field_and_catalogue()
    profile = Counter()
    labels = set()
    combined = Counter()
    order_jobs = []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for mask, weight, terms, count in pool.map(check_row, ((r,args.export) for r in records), chunksize=2):
            profile[count] += 1
            labels.update(p for p in terms if p not in known)
            combined.update({p:e*weight for p,e in terms.items()})
            if args.orders_backend:
                order_jobs.append([(p,e) for p,e in terms.items() if p in known])
            if count == 241:
                verify_known_order(terms, known, field)
                print(f'{mask:#x}: {len(terms)} signed factors, {count} unresolved degree-40 labels, '
                      'and a primitive known product.', flush=True)
    require(min(profile) == 241 and profile[241] == 2, 'minimum support differs')
    if not args.examples:
        require(max(profile) == 273 and sum(n*k for n,k in profile.items()) == 286221 and len(labels) == 286219,
                'combined unknown support differs')
        require({p for p in labels if not combined[p]} == {0x1D70005F6DB}
                and combined[0x118DB64143B] == -2, 'incorrect repeated quadratic coefficients')
        for _,mask,weight,*_ in records:
            m = int(mask,16)
            combined[m] -= weight*Q
        signed_identity(2, combined, field, power=0)
        print('All 1,112 signed identities and their weighted product hold in the original field.')
        print('The 286,221 unresolved occurrences have 286,219 distinct masks and 286,218 remain after weighting.')
        if args.orders_backend:
            all_multiplier_orders(args.orders_backend, order_jobs, archive['additional_logarithms'], field)


if __name__ == '__main__':
    main()
    # Release FLINT-backed cached objects while their Python contexts are alive.
    field_and_catalogue.cache_clear()
    gc.collect()
