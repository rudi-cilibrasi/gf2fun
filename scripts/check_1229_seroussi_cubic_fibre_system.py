"""Rebuild the quartic fibre equations for the literal Seroussi cubic.

Verified with CPython 3.11, NumPy and python-flint 0.9.0. From the repository root, build the exhaustive
incidence checker with C++17, NTL and OpenMP, then allow 0.5 GiB of scratch:

    g++ -O3 -std=c++17 -fopenmp scripts/check_1229_seroussi_cubic_fibre_system.cpp -lntl -o /tmp/cubic-fibres
    python3.11 scripts/check_1229_seroussi_cubic_fibre_system.py --backend /tmp/cubic-fibres --work-dir /tmp/cubic-fibres-data

--cofactor accepts checked scalar logarithms in .npz or .h2log format and also
writes the full cofactor right-hand side (120 bytes per row, little endian).
--wide-control instead runs the same wide arithmetic on the known prime.
--repaired substitutes the 229 archived nonreal circles for the original
229 zero rows. Use distinct work directories for the two systems.
"""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

import numpy as np

from check_1229_height_two import CERTIFICATE, binary_polynomial
from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import K, Q, T, bits, element, matrix, pencil
from check_1229_seroussi_sextic_descent import RECEIPT, conjugate
from check_degree_1229 import COFACTOR, GROUP
from check_factor_base import DATA, polynomial

RECORD = DATA / 'degree-1229-seroussi-cubic-fibre-system.json'
PRIME = 36871


def read_record(repaired=False):
    record = json.loads(RECORD.read_text())
    if repaired:
        record.update(record['repaired'])
    return record


def decode_rows(record):
    data = gzip.decompress((DATA / record['rows_file']).read_bytes())
    magic, n = struct.unpack_from('<4sI', data)
    require(magic == b'CFX1' and n == record['unknown'], 'wrong row archive header')
    values = []
    start = 8
    value = 0
    while len(values) < n:
        delta, shift = 0, 0
        while True:
            require(start < len(data) and shift < 32, 'invalid row difference')
            byte = data[start]
            start += 1
            delta |= (byte & 127) << shift
            if byte < 128:
                break
            shift += 7
        require(delta or not values, 'duplicate row')
        value += delta
        values.append(value)
    require(start == len(data) and values[-1] < 1 << 30, 'invalid circles in archive')
    tags = np.array(values, dtype='<u4')
    if 'replacement_file' in record:
        raw = gzip.decompress((DATA/record['replacement_file']).read_bytes())
        require(raw[:8]==struct.pack('<4sI',b'CFR1',229) and len(raw)==8+8*229,
                'incorrect circle replacement receipt')
        pairs = np.frombuffer(raw,dtype='<u4',offset=8).reshape(-1,2)
        old,new = pairs.T
        require(len(set(map(int,old)))==len(set(map(int,new)))==229
                and np.all(old<1<<20) and np.all(new>=1<<20)
                and np.isin(old,tags).all() and not np.isin(new,tags).any(),
                'incorrect real to nonreal circle replacements')
        tags = np.sort(np.concatenate((tags[~np.isin(tags,old)],new)))
    require(int(np.count_nonzero(tags<1<<20))==record['selected_real'],'wrong real circle count')
    return tags


def check_equations(work, record, small, wide, modulus):
    model_data = json.loads(gzip.decompress(CERTIFICATE.read_bytes()))
    theta = element(model_data['constant_generator_in_quadratic_extension'])
    base = [binary_polynomial(i, K)(theta) for i in range(Q)]
    restrict = {bits(z): i for i, z in enumerate(base)}
    h = T*T + T + base[246]
    u = base[6]
    omega = min((z for z, _ in h.roots()), key=bits)
    bank_index = {m: i for i, (m,) in enumerate(struct.iter_unpack('<I', labels()))}

    def relative(packed):
        return base[packed % Q] + omega*base[packed // Q]

    def scalar(z):
        return bank_index[Q*restrict[bits(z+z**Q)] + restrict[bits(z**(Q+1))]]

    masks = np.fromfile(work/'sq.masks','<u8')
    index = {int(mask): i for i, mask in enumerate(masks)}
    require(len(index) == record['unknown'], 'two distinct fibres gave the same quartic')

    def column(irreducible):
        p = irreducible*conjugate(irreducible)
        return index[sum(restrict[bits(c)] << (10*i) for i,c in enumerate(p))]

    row = json.loads(RECEIPT.read_text())['cubic']
    mat = matrix([element(v) for v in row['hermitian']])
    f,g = (K([r[i] for r in mat]) for i in [0,1])
    require([[restrict[bits(c)] for c in p] for p in (f,g)] == [record['f'],record['g']]
            and f.gcd(g).is_one() and mat[0][0]*mat[1][1] != mat[0][1]*mat[1][0],
            'prescribed real columns do not give the primary pencil')
    nonlinear = Counter()
    known = Counter({0:-2})
    for member in pencil(mat):
        for factor,e in member.factor()[1]:
            if factor.degree() == 1:
                known[scalar(factor[0])] += e
            else:
                require(factor.degree() == 2, 'unexpected source degree')
                nonlinear[column(factor)] += e
    parent = K([element(c) for c in row['relative_factor']])
    J = sum((v*u**i*h**(2-i)*T**j for i,r in enumerate(mat) for j,v in enumerate(r)), K.zero())
    remaining,rem = divmod(J,parent)
    require(rem.is_zero() and parent.is_irreducible() and conjugate(parent)==parent
            and remaining.degree()==3 and sum(m for _,m in remaining.roots())==3,
            'incorrect primary cubic or compact cofactor')
    for z,m in remaining.roots():
        known[scalar(z)] -= Q*m
    targets = np.array(sorted(nonlinear),'<u4')
    require(len(targets)==241 and set(nonlinear.values())=={2}
            and hashlib.sha256(targets.tobytes()).hexdigest()==record['target_columns_sha256'],
            'wrong prescribed cubic functional')
    targets.tofile(work/'target.cols')

    common = polynomial(int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'],16))
    w0, = [r for r in json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())['elements']
           if r['name']=='W0']
    anchor = polynomial(int(w0['power_basis_hex'],16)).pow_mod(GROUP//PRIME,common)
    actual = polynomial(int(row['target_coordinate'],16)).pow_mod(GROUP//PRIME,common)
    cubic_log = record['log_36871']
    require(anchor != 1 and anchor.pow_mod(cubic_log,common)==actual, 'original-field cubic power mismatch')
    offset = sum(c*int(small[j]) for j,c in known.items()) % PRIME
    value = (2*Q*cubic_log-offset)*pow(2,-1,PRIME)%PRIME
    require(offset == 34506 and value == record['sum_36871'], 'wrong cubic projection')
    target_info = {'prime':PRIME, 'offset':offset, 'sum':value, 'cubic_log':cubic_log}
    if wide is not None:
        target_info['wide_offset'] = str(sum(c*int(wide[j]) for j,c in known.items())%modulus)
        target_info['wide_modulus'] = str(modulus)
    (work/'target.json').write_text(json.dumps(target_info)+'\n')

    def pull(p):
        return sum((v*u**i*h**(2-i) for i,v in enumerate(p)), K.zero())

    roots = np.memmap(work/'sq.roots',dtype='<u4',mode='r').reshape(-1,6)
    tags = np.fromfile(work/'sq.rows','<u4')
    ptr = np.fromfile(work/'sq.ptr','<u4')
    entries = np.memmap(work/'sq.col',dtype='<u4',mode='r')
    rhs = np.fromfile(work/'sq.rhs','<u4')
    degrees = np.bincount(entries, minlength=len(masks))
    require([int(degrees.min()),int(degrees.max())]==record['column_range']
            and len(entries)==record['entries'], 'wrong column incidence range or entry count')
    empty = tags[np.diff(ptr)==0]
    require(len(empty)==record['zero_rows'], 'wrong number of zero rows')
    if len(empty):
        raw = gzip.decompress((DATA/record['repaired']['replacement_file']).read_bytes())
        old = np.frombuffer(raw,dtype='<u4',offset=8).reshape(-1,2)[:,0]
        require(np.array_equal(empty,old) and np.all(rhs[np.diff(ptr)==0]==0),
                'the removed circles are not precisely the tautological prime equations')
    if 'replacement_file' in record:
        raw = gzip.decompress((DATA/record['replacement_file']).read_bytes())
        new = np.frombuffer(raw,dtype='<u4',offset=8).reshape(-1,2)[:,1]
        at = np.searchsorted(tags,new)
        require(np.all(np.diff(ptr)[at]>=481),'new row has insufficient nonzero support')
    ff,gg = pull(f),pull(g)
    selected = list(np.random.default_rng(2017).choice(len(tags),15,replace=False)) + [0,len(tags)-1]
    hit = int(np.flatnonzero(np.isin(entries[:300000],targets))[0])
    selected.append(int(np.searchsorted(ptr,hit,side='right')-1))
    require(len(set(selected))==18, 'repeated FLINT control')
    if 'replacement_file' in record:
        selected.extend(int(i) for i in at[:3] if int(i) not in selected)
    for j in selected:
        tag = int(tags[j])
        b,c = relative(tag >> 10),base[tag % Q]
        compact = ff*f + b*ff*g + b**Q*gg*f + c*gg*g
        zs = [relative(int(z)) for z in roots[j]]
        require(compact.degree()==6 and len(set(map(bits,zs)))==6 and all(compact(z)==0 for z in zs),
                'regular compact roots failed independent substitution')
        source = T**(Q+1) + b*T + b**Q*T**Q + c
        points = source.roots()
        require(len(points)==Q+1,'source circle is not split')
        coefficients, linear = Counter(),Counter()
        for t,m in points:
            require(m==1, 'singular circle')
            for factor,e in (f+t*g).factor()[1]:
                if factor.degree()==1:
                    linear[scalar(factor[0])] += e
                else:
                    coefficients[column(factor)] += e
        divider = 1 if b!=b**Q else 2
        require(all(c%divider==0 for c in coefficients.values()),'nonintegral real coefficients')
        expected = {i:c//divider for i,c in coefficients.items()}
        require(Counter(entries[ptr[j]:ptr[j+1]])==expected,'incorrect independently factored row')
        def right(values,order):
            return ((Q*sum(int(values[scalar(z)]) for z in zs)+2-sum(e*int(values[i]) for i,e in linear.items()))
                    *pow(divider,-1,order))%order
        require(right(small,PRIME)==rhs[j], 'incorrect prime RHS')
        if wide is not None:
            with (work/'sq.rhs-C').open('rb') as stream:
                stream.seek(120*j)
                require(right(wide,modulus)==int.from_bytes(stream.read(120),'little'), 'incorrect wide RHS')
    print(f'{len(selected)} independently factored full circles; cubic log {cubic_log}, offset {offset}, target sum {value} modulo {PRIME}.')


def compare_original(work, original, record):
    """Compare every retained equation in the two sorted CSR systems."""
    old,new = [np.fromfile(d/'sq.rows','<u4') for d in (original,work)]
    ptr,other = [np.fromfile(d/'sq.ptr','<u4') for d in (original,work)]
    keep = np.flatnonzero(np.diff(ptr))
    at = np.searchsorted(new,old[keep])
    require(len(keep)==record['unknown']-229 and np.array_equal(old[keep],new[at])
            and np.array_equal(np.diff(ptr)[keep],np.diff(other)[at]),
            'a nonzero original row is missing or changed size')
    columns,columns2 = [np.memmap(d/'sq.col',mode='r',dtype='<u4') for d in (original,work)]
    # Contiguous runs have identical row offsets up to a constant.
    boundaries = np.r_[0,np.flatnonzero((np.diff(keep)!=1)|(np.diff(at)!=1))+1,len(keep)]
    for first,end in zip(boundaries[:-1],boundaries[1:]):
        a,b = keep[first],keep[end-1]+1
        c,e = at[first],at[end-1]+1
        require(np.array_equal(columns[ptr[a]:ptr[b]],columns2[other[c]:other[e]]),'retained source changed')
    for suffix,width in [('sq.rhs',1),('sq.rhs-C',30)]:
        if not all((d/suffix).is_file() for d in (original,work)):
            continue
        one,two = [np.memmap(d/suffix,mode='r',dtype='<u4').reshape(-1,width) for d in (original,work)]
        require(not one[np.diff(ptr)==0].any() and np.array_equal(one[keep],two[at]),'retained RHS changed')
    print(f'All {len(keep)} original nonzero rows and their available right-hand sides agree.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend',type=Path,required=True)
    parser.add_argument('--work-dir',type=Path,required=True)
    parser.add_argument('--threads',type=int,default=4)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--cofactor',type=Path)
    group.add_argument('--wide-control',action='store_true')
    parser.add_argument('--repaired',action='store_true')
    parser.add_argument('--compare-original',type=Path,help='also verify every retained row against this original work directory')
    args = parser.parse_args()
    require(args.threads>0 and sys.byteorder=='little','positive CPU count and little-endian native replay required')
    require(args.repaired or not args.compare_original,'a row comparison needs --repaired')
    work = args.work_dir
    work.mkdir(parents=True,exist_ok=True)
    record = read_record(args.repaired)
    decode_rows(record).tofile(work/'sq.rows')
    small_bytes = gzip.decompress((DATA/'degree-1229-height-two-radon-36871.bin.gz').read_bytes())
    small = np.frombuffer(small_bytes,'<u2')
    (work/'scalar-p.bin').write_bytes(small_bytes)
    command = [args.backend.resolve(), work/'sq.rows', work/'scalar-p.bin', work]
    wide,modulus = None,None
    if args.cofactor or args.wide_control:
        wide,modulus = (cofactor_exponents(args.cofactor),COFACTOR) if args.cofactor else (small,PRIME)
        path = work/'scalar-wide.bin'
        with path.open('wb') as out:
            out.write(modulus.to_bytes(120,'little'))
            for x in wide:
                out.write(int(x).to_bytes(120,'little'))
        command.append(path)
    subprocess.run(command,env={**os.environ,'OMP_NUM_THREADS':str(args.threads)},check=True)
    for suffix,digest in record['square_sha256'].items():
        with (work/f'sq.{suffix}').open('rb') as stream:
            actual = hashlib.file_digest(stream,'sha256').hexdigest()
        require(actual==digest, f'wrong {suffix} receipt')
    if args.wide_control:
        rows = np.memmap(work/'sq.rhs-C',dtype='<u4',mode='r').reshape(-1,30)
        require(not rows[:,1:].any() and np.array_equal(rows[:,0],np.fromfile(work/'sq.rhs','<u4')),
                'wide arithmetic failed calibration')
    check_equations(work,record,small,wide,modulus)
    if args.compare_original:
        compare_original(work,args.compare_original,record)
    if args.cofactor:
        with (work/'sq.rhs-C').open('rb') as stream:
            require(hashlib.file_digest(stream,'sha256').hexdigest()==record['cofactor_rhs_sha256'],
                    'incorrect cofactor right-hand side')
        require(json.loads((work/'target.json').read_text())['wide_offset']==record['cofactor_offset'],
                'incorrect original cubic cofactor offset')


if __name__ == '__main__':
    main()
