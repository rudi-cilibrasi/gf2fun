"""Enumerate all nonsingular real Seroussi circles and certify their norm logarithms.

Use --work-dir DIR to export singles.npy, pairs.npy and target.logs for the signed
frontier. --norm-backend verifies every original field coordinate and order using
check_1229_seroussi_quartic_orders.cpp. Set OMP_NUM_THREADS for the native phase.
The reference environment uses CPython 3.11, NumPy, python-flint 0.9.0 and SymPy.
Allow 1 GiB of temporary disk for the full verification and optional sparse search.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import file_digest, sha256
import json
from math import gcd, prod
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, scalar
from check_1229_height_two_norm_pairs import labels, load_json, model_parameters, require
from check_1229_height_two_place_halves import unpack
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import F, K, bits, element
from check_1229_norm_power_transfers import check_field_samples
from check_1229_seroussi_cubic_fibre_system import read_record
from check_1229_seroussi_degree_ten import BASE_LOGS
from check_1229_seroussi_eleven_compact_pencils import native
from check_1229_seroussi_fifteen_compact_pencils import slope_factors
from check_1229_seroussi_large_places import Q, packed
from check_1229_seroussi_quartic_compacts import circle_basis
from check_1229_seroussi_real_blocks import base_tables
from check_1229_seroussi_sextic_quartics import Constants, circle, scalar_indices
from check_degree_1229 import COFACTOR, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from recover_1229_seroussi_quartic_logs import decode_archive

RECEIPT = DATA/'degree-1229-seroussi-real-compact-catalogue.json'
WIDTH = (COFACTOR.bit_length()+7)//8


def digest(path):
    with path.open('rb') as f:
        return file_digest(f, 'sha256').hexdigest()


def base_field():
    field = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var='z')
    return fq_default_poly_ctx(field), [scalar(i, field) for i in range(Q)]


def init_factor_worker():
    global normal, vertical, offsets, singular
    ring, sc = base_field()
    _, _, a, h, _, v = circle_basis(ring, sc)
    normal = [a+b*h for b in sc]
    vertical = h
    offsets = [c*v for c in sc]
    singular = [bits(b*b) for b in sc]


def factor_line(b):
    rows = np.zeros((Q, 6), dtype='<u8')
    base = normal[b] if b<Q else vertical
    for c in range(Q):
        if b<Q and c==singular[b]:
            continue
        factors = (base+offsets[c]).factor()[1]
        masks = sorted(packed(f) for f, e in factors for _ in range(e))
        rows[c, :len(masks)] = masks
    return rows


def incidence(work, jobs, receipt):
    with ProcessPoolExecutor(jobs, initializer=init_factor_worker) as pool:
        factors = np.vstack(list(pool.map(factor_line, range(Q+1))))
    require(sha256(factors.tobytes()).hexdigest()==receipt['factor_sha256'], 'factor census')
    size = np.count_nonzero(factors, axis=1)
    high = np.count_nonzero(factors >= Q**3, axis=1)
    require(np.count_nonzero(size)==Q**2 and high.max()==2, 'circle or high-degree count')
    single_rows = np.flatnonzero(high==1)
    pair_rows = np.flatnonzero(high==2)
    masks = factors[single_rows, size[single_rows]-1]
    singles = np.column_stack((masks, single_rows.astype('<u8')))
    pairs = np.column_stack((factors[pair_rows, size[pair_rows]-2],
                             factors[pair_rows, size[pair_rows]-1], pair_rows.astype('<u8')))
    places = np.r_[masks, pairs[:, :2].ravel()]
    require(len(np.unique(places))==len(places) and (pairs[:, :2]>>30==1).all(),
            'repeated high-degree place or noncubic pair')
    require([np.count_nonzero(masks>>(10*d)==1) for d in range(3,7)]==receipt['singles']
            and len(pairs)==receipt['pairs'], 'compact factor types')
    np.save(work/'singles.npy', singles)
    np.save(work/'pairs.npy', pairs)
    return factors, size, high, singles, pairs


def hadamard(values):
    """Unnormalized Walsh transform of every row in a contiguous array."""
    width = values.shape[-1]
    step = 1
    while step<width:
        view = values.reshape(-1, width//(2*step), 2, step)
        lo, hi = view[:, :, 0], view[:, :, 1]
        total = lo+hi
        hi[:] = lo-hi
        lo[:] = total
        step *= 2
    return values


def pencil_values(scalars):
    raw = gzip.decompress((DATA/'degree-1229-seroussi-all-quartic-masks.bin.gz').read_bytes())
    require(sha256(raw).hexdigest()==read_record(True)['square_sha256']['masks'], 'pencil masks')
    quartics = np.asarray(decode_archive(DATA/'degree-1229-seroussi-all-quartic-cofactor-logs.bin.gz',
                                         b'SCFA', 1<<18), dtype=object)
    theta = element(5941)
    emb = [sum((theta**i for i in range(10) if j>>i&1), F.zero()) for j in range(Q)]
    real = np.array([bits(z) for z in emb], dtype=np.int32)
    restrict = np.full(Q**2, -1, dtype=np.int32)
    restrict[real] = np.arange(Q)
    const = Constants()
    ids = scalar_indices(const, restrict)
    first, second, columns = slope_factors(const, real, restrict, ids, np.frombuffer(raw, '<u8'))
    values = np.zeros(Q*Q, dtype=object)
    for ix in (first, second):
        values[ix>=0] += scalars[ix[ix>=0]]
    values[columns>=0] += quartics[columns[columns>=0]]
    _, g, *_ = circle_basis(K, emb)
    roots = g.roots()
    require(sum(e for _, e in roots)==g.degree(), 'infinity splitting')
    infinity = sum(e*scalars[ids[bits(z)]] for z, e in roots)

    return const, real, restrict, values, infinity


def circle_logs(table, trace, scalars):
    const, real, restrict, values, infinity = pencil_values(scalars)
    # Group all affine pencil members by trace and norm to F_q.
    z, bar = const.elements, const.bar
    plane = np.zeros((Q,Q), dtype=object)
    np.add.at(plane, (restrict[z^bar], restrict[const.multiply(z,bar)]), values)
    scale = pow(2*Q, -1, COFACTOR)
    extra = (plane.sum(axis=1)+infinity-2)*scale % COFACTOR
    dual = sum(trace[table[:, 1<<i]].astype(np.uint16)<<i for i in range(10))
    require(len(np.unique(dual))==Q, 'degenerate absolute trace pairing')
    transform = hadamard(hadamard(plane).T.copy()).T
    slices = np.empty((Q,Q), dtype=object)
    slices[:, dual] = transform[dual[table], dual]
    sums = hadamard(slices)
    for b, c in [(0,1), (1,34), (248,579), (847,968)]:
        pts = circle(const, real, 1, real[b], real[c])
        require(sums[b,c]==Q*sum(values[pts]), 'direct finite circle sum')
    for c in (1,537):
        pts = circle(const, real, 0, 1, real[c])
        require(extra[c]==(sum(values[pts])+infinity-2)*scale % COFACTOR, 'direct trace fibre')
    logs = np.empty((Q+1,Q), dtype=object)
    for b, row in enumerate(sums):
        require(np.all(row % Q==0), 'nonintegral inverse transform')
        logs[b] = (row//Q-2)*scale % COFACTOR
        logs[b,table[b,b]] = 0
    logs[Q] = extra
    return logs.ravel()


def write_logs(path, values):
    with path.open('wb') as f:
        for start in range(0, len(values), 4096):
            f.write(b''.join(int(v).to_bytes(WIDTH, 'little') for v in values[start:start+4096]))


def low_lookup(table, scalars):
    ids = np.frombuffer(labels(), dtype='<u4')
    indices = np.full(Q**2, -1, dtype=np.int32)
    indices[ids] = np.arange(len(ids))
    # Scalar indices contain all irreducible quadratics and the doubled linear places.
    require(np.all(indices[table.diagonal()]>=0), 'missing scalar')
    lookup = np.empty(2*Q**2, dtype=object)
    lookup[Q**2+ids] = scalars
    lookup[Q:2*Q] = scalars[indices[table.diagonal()]]*pow(2,-1,COFACTOR) % COFACTOR
    return lookup


def remove_low_factors(factors, size, high, logs, table, scalars, receipt):
    lookup = low_lookup(table, scalars)
    for masks in factors.T:
        use = (masks>0)&(masks<Q**3)
        logs[use] -= lookup[masks[use]]
    logs %= COFACTOR
    require(np.all(logs[high==0]==0) and np.count_nonzero((size>0)&(high==0))==receipt['smooth'],
            'independent smooth logarithms')
    targets = logs[high>0]
    require(len(set(targets))==len(targets) and all(gcd(e,COFACTOR)==1 for e in targets),
            'repeated or nonunit target logarithm')


def cubic_products(pairs, table):
    left, right = pairs[:,0], pairs[:,1]
    masks = np.zeros(len(left), dtype='<u8')
    for j in range(7):
        coefficient = np.zeros(len(left), dtype=np.uint16)
        for i in range(max(0,j-3), min(3,j)+1):
            coefficient ^= table[(left>>(10*i))%Q, (right>>(10*(j-i)))%Q]
        masks |= coefficient.astype('<u8')<<(10*j)
    return masks


def norm_parameters():
    common, = [r for r in load_json('degree-1229-frobenius-models.json') if r['q']==Q]
    anchor, = [r for r in load_json('degree-1229-height-two-gauss-bridge.json')['elements'] if r['name']=='W0']
    return [*model_parameters(common,(6,246)), int(anchor['power_basis_hex'],16), *PRIMES]


def orders(work, backend, singles, pairs, table, receipt):
    header = norm_parameters()
    src = np.memmap(work/'target.logs', dtype='u1', mode='r').reshape(-1, WIDTH)
    exceptions = {}
    for degree in range(3,7):
        masks, rows = singles[singles[:,0]>>(10*degree)==1].T
        if degree==6:
            masks = np.r_[masks, cubic_products(pairs,table)]
            rows = np.r_[rows, pairs[:,2]]
        paths = [work/f'{degree}.{suffix}' for suffix in ('masks','coords','flags','logs')]
        masks.tofile(paths[0])
        with paths[3].open('wb') as f:
            f.write((1).to_bytes(WIDTH,'little'))
            src[rows].tofile(f)
        native(backend, ['--degree', str(degree), *paths], header)
        flags = paths[2].read_bytes()
        require(len(flags)==len(rows)+1 and flags[0]==0, 'primary flags')
        record = receipt['orders'][str(degree)]
        require(digest(paths[1])==record['coordinates_sha256'] and
                digest(paths[2])==record['flags_sha256'], 'original-field coordinates or orders')
        indices = [prod(p for i,p in enumerate(PRIMES) if flag>>i&1) for flag in flags[1:]]
        exceptions.update({str(row):index for row,index in zip(rows,indices,strict=True) if index!=1})
        cut = receipt['singles'][degree-3]
        groups = [indices[:cut]]+([indices[cut:]] if degree==6 else [])
        for group, expected in zip(groups, record['index_counts'], strict=True):
            counts = Counter(group)
            require(dict(counts)=={int(i):n for i,n in expected.items() if n}, 'index counts')
            print('Degree', degree, 'group indices', dict(sorted(counts.items())), flush=True)
    require(exceptions==receipt['exceptional_row_indices'], 'exceptional indexed rows')


def lookup_result(mask, receipt, backend=None, *, field=None):
    """Return the compact product record containing this irreducible, or None."""
    ring, sc = base_field() if field is None else field
    require(mask>0 and mask.bit_length() in (31,41,51,61), 'expected a packed monic degree 3 to 6')
    p = unpack(mask, ring, sc)
    require(p.is_irreducible(), 'the requested mask must be irreducible')
    _, _, a, h, _, v = circle_basis(ring, sc)
    ra,rh,rv = a%p,h%p,v%p
    pivot = next((i for i in range(p.degree()) if rv[i]!=0), None)
    locations = []
    for b in range(Q+1):
        rem = ra+sc[b]*rh if b<Q else rh
        if pivot is None:
            require(not rem.is_zero(), 'multiple incident circles contradict the verified factor census')
            continue
        c = rem[pivot]/rv[pivot]
        if (b==Q or c!=sc[b]**2) and rem==c*rv:
            locations.append((b,bits(c)))
    if not locations:
        return None
    (b,c), = locations
    j = (a+sc[b]*h if b<Q else h)+sc[c]*v
    factors = [packed(f) for f,e in j.factor()[1] for _ in range(e)]
    high = sorted(m for m in factors if m>=Q**3)
    table,_,_ = base_tables(sc)
    scalars = np.asarray(cofactor_exponents(BASE_LOGS), dtype=object)
    const, real, _, values, infinity = pencil_values(scalars)
    pts = circle(const, real, int(b<Q), real[b] if b<Q else 1, real[c])
    log = (sum(values[pts])+(infinity if b==Q else 0)-2)*pow(2*Q,-1,COFACTOR)
    low = low_lookup(table, scalars)
    log = (log-sum(low[m] for m in factors if m<Q**3)) % COFACTOR
    row = b*Q+c
    require(gcd(log,COFACTOR)==1, 'nonunit target log')
    index = receipt['exceptional_row_indices'].get(str(row),1)
    if backend:
        target = ring.one()
        for m in high:
            target *= unpack(m,ring,sc)
        with TemporaryDirectory() as temporary:
            paths = [Path(temporary)/name for name in ('masks','coords','flags','logs')]
            paths[0].write_bytes(packed(target).to_bytes(8,'little'))
            write_logs(paths[3], [1,log])
            native(backend, ['--degree', str(target.degree()), *paths], norm_parameters())
            anchor_flag, flag = paths[2].read_bytes()
            require(anchor_flag==0 and index==prod(p for i,p in enumerate(PRIMES) if flag>>i&1),
                    'original-field order differs from the catalogue')
    return {'circle':[int(b<Q), b if b<Q else 1, c], 'row':row,
            'target_factors':[hex(m) for m in high], 'cofactor_log':str(log),
            'group_index':index}


def lookup(mask, receipt, backend):
    record = lookup_result(mask, receipt, backend)
    if record is None:
        print(f'{mask:#x} occurs in no nonsingular real circle of this pencil.')
    else:
        print(json.dumps(record, indent=2))


def sparse_search(work, projector, scanner, sparse, receipt):
    reference = load_json('degree-1229-norm-power-transfers.json')
    require(digest(sparse)==reference['projected_polynomial_sha256']['sparse'],
            'incorrect sparse-root projection bank')
    common, = [r for r in load_json('degree-1229-frobenius-models.json') if r['q']==Q]
    field = int(common['modulus_hex'],16)
    combined = work/'all.poly'
    with combined.open('wb') as target:
        for d in range(3,7):
            coords, projected = work/f'{d}.coords', work/f'{d}.poly'
            require(digest(coords)==receipt['orders'][str(d)]['coordinates_sha256'],
                    'incorrect catalogue coordinates')
            rows = receipt['singles'][d-3]+(receipt['pairs'] if d==6 else 0)
            expected = receipt['sparse_search']['projected_sha256'][str(d)]
            if not projected.exists() or digest(projected)!=expected:
                native(projector, ['--projected-polynomials', coords, str(rows), projected], [field, KNOWN])
                require(digest(projected)==expected, 'projection bank')
            check_field_samples(coords, projected, rows, polynomial(field))
            with projected.open('rb') as source:
                shutil.copyfileobj(source, target)
    a,b = reference['maximum_odd_powers']
    require(all(gcd(i,COFACTOR)==1 for i in range(1,a+1,2)), 'nonunit power')
    report = subprocess.run([scanner.resolve(), '--real-compacts', sparse, combined, str(a), str(b)],
                            check=True, capture_output=True, text=True)
    require(report.stdout.splitlines()==receipt['sparse_search']['scan_lines'], 'sparse power comparisons')
    print(report.stdout, end='')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work-dir', type=Path)
    parser.add_argument('--lookup', type=lambda x:int(x,0), help='look up an irreducible mask without building the catalogue')
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--norm-backend', type=Path)
    parser.add_argument('--sparse-search', nargs=3, type=Path, metavar=('PROJECTOR','SCANNER','SPARSE_POLY'),
                        help='use the exported .coords banks to replay the signed sparse-root power search')
    args = parser.parse_args()
    receipt = json.loads(RECEIPT.read_text())
    if args.lookup is not None:
        lookup(args.lookup, receipt, args.norm_backend)
        return
    if not args.work_dir:
        parser.error('--work-dir is required for a full replay')
    work = args.work_dir
    work.mkdir(parents=True, exist_ok=True)
    if args.sparse_search:
        sparse_search(work, *args.sparse_search, receipt)
        return
    factors, size, high, singles, pairs = incidence(work, args.jobs, receipt)
    print('Factored all', Q**2, 'nonsingular real circles', flush=True)
    _, sc = base_field()
    table, _, trace = base_tables(sc)
    scalars = np.array(cofactor_exponents(BASE_LOGS), dtype=object)
    logs = circle_logs(table, trace, scalars)
    write_logs(work/'real.logs', logs)
    remove_low_factors(factors, size, high, logs, table, scalars, receipt)
    write_logs(work/'target.logs', logs)
    for name, expected in receipt['exports_sha256'].items():
        require(digest(work/name)==expected, 'incorrect export '+name)
    print(len(singles), 'individual norms and', len(pairs), 'paired norms have distinct unit logarithms', flush=True)
    if args.norm_backend:
        orders(work, args.norm_backend, singles, pairs, table, receipt)


if __name__=='__main__':
    main()
