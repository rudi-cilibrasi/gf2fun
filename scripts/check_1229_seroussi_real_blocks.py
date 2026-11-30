"""Verify the 512 disjoint real-circle blocks for the Seroussi cubic.

Run with NumPy and python-flint. Compile check_1229_height_two_norm_bank.cpp
with C++17, -O3 -march=native, NTL and GMP, and pass it as --norm-backend.
The default rebuilds all 262144 quartics and checks the 80 primitive products and the 250 remaining distinct multipliers.
--csr DIR also compares against the repaired full cofactor system.
"""
import argparse
from collections import Counter
import gzip
import json
from hashlib import sha256
from math import gcd
from pathlib import Path
import struct
import subprocess

import numpy as np

from check_1229_height_two import bits
from check_1229_height_two_norm_pairs import labels, load_json, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_cubic_fibre_system import read_record
from check_1229_seroussi_cubic_fibre_values import PRIMARY
from check_1229_seroussi_large_places import Q, packed, read_model
from check_1229_seroussi_sextic_quartics import BANK
from check_degree_1229 import COFACTOR, PRIMES
from check_factor_base import DATA


RECEIPT = DATA / 'degree-1229-seroussi-real-blocks.bin.gz'


def product_tree(polynomials):
    while len(polynomials) > 1:
        pairs = [polynomials[i] * polynomials[i+1] for i in range(0, len(polynomials)-1, 2)]
        polynomials = pairs + (polynomials[-1:] if len(polynomials) % 2 else [])
    return polynomials[0]


def base_tables(scalars):
    table = np.zeros((Q,Q), dtype=np.uint16)
    for i in range(10):
        bit = 1 << i
        row = np.array([bits(scalars[bit]*v) for v in scalars], dtype=np.uint16)
        table[bit:2*bit] = table[:bit] ^ row
    inv = np.array([0] + [bits(scalars[1]/v) for v in scalars[1:]], dtype=np.uint16)
    trace = np.array([int(v.trace()) for v in scalars], dtype=np.uint8)
    return table, inv, trace


def check_csr(path, calibrated, assignment, masks):
    system = read_record(True)
    source = (path/'sq.masks').read_bytes()
    require(sha256(source).hexdigest()==system['square_sha256']['masks'],
            'incorrect CSR quartic ordering')
    source = np.frombuffer(source, dtype='<u8')
    at = np.searchsorted(masks, source)
    require(np.array_equal(masks[at],source), 'different quartic sets')
    tags = np.fromfile(path/'sq.rows', dtype='<u4')
    ptr = np.fromfile(path/'sq.ptr', dtype='<u4')
    col = np.memmap(path/'sq.col', mode='r', dtype='<u4')
    selected = np.flatnonzero((tags < Q*Q) & (np.diff(ptr)==512))
    require(len(selected)==len(calibrated), 'incorrect number of CSR blocks')
    with (path/'sq.rhs-C').open('rb') as stream:
        for i in selected:
            b, c = divmod(int(tags[i]),Q)
            subset = at[col[ptr[i]:ptr[i+1]]]
            require(c==753 and np.unique(subset).size==512 and np.all(assignment[subset]==b),
                    'incorrect CSR block incidence')
            stream.seek(120*int(i))
            require(int.from_bytes(stream.read(120),'little')==calibrated[b], 'incorrect CSR exponent')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--norm-backend', required=True, type=Path)
    parser.add_argument('--csr', type=Path)
    args = parser.parse_args()
    model, field, sc, _, _ = read_model()
    ring = field.context()
    x = ring.gen()
    table, inv, trace = base_tables(sc)
    f = ring([sc[i] for i in (932,1,689)])
    g = ring([sc[i] for i in (1,609,205)])
    t0 = f[1]/g[1]
    a0, a2 = f[0]+t0*g[0], f[2]+t0*g[2]
    s0 = (a0/a2)**(Q//2)
    c = t0*t0
    delta = ((a0*g[2]+a2*g[0]) / g[1]**2
             + (a0*a2 / g[1]**2)**(Q//2))
    require([bits(t0),bits(c),bits(s0),bits(delta)]==[451,753,284,409]
            and f+t0*g==a2*(x+s0)**2 and f.gcd(g).is_one()
            and bits(sc[6]/(s0*s0+s0+sc[246]))==443, 'incorrect branch')
    h = x*x + x + sc[246]
    def pull(p):
        return sum((p[i]*sc[6]**i*h**(2-i) for i in range(3)),ring.zero())
    F, G = pull(f), pull(g)
    j0, j1 = F*f+c*G*g, F*g+G*f
    f0, f1 = f**(Q+1)+c*g**(Q+1), f**Q*g+f*g**Q
    # In E, P_b(x)=J_b(x)^q h(x)^(-2q); verify both B-linear components.
    for lhs,rhs in ((f0,j0),(f1,j1)):
        require(lhs*h.pow_mod(2*Q,field)%field == rhs.pow_mod(Q,field), 'original-field circle identity failed')
    u, v, w = f*f+c*g*g, f*g, g*g
    scalar_index = {m:i for i,(m,) in enumerate(struct.iter_unpack('<I',labels()))}
    logs = cofactor_exponents(DATA/'degree-1229-height-two-cofactor.h2log')
    norms = gzip.decompress(RECEIPT.read_bytes())
    require(norms[:8]==struct.pack('<4sI',b'SRB2',330) and len(norms)==8+156*330, 'incorrect norm bank')
    coordinates = {int.from_bytes(norms[j:j+2],'little'):int.from_bytes(norms[j+2:j+156],'little')
                   for j in range(8,len(norms),156)}
    primary = gzip.decompress(PRIMARY.read_bytes())
    require(primary[:8]==struct.pack('<4sI',b'SCF1',241) and len(primary)==8+164*241,'wrong primary bank')
    targets = {int.from_bytes(primary[j:j+6],'little') for j in range(8,len(primary),164)}
    quartics = set()
    profiles, target_profiles = Counter(), Counter()
    blocks, block_indices, calibrated, norm_rows = [], [], {}, []
    target_blocks, used_coordinates = set(), {Q}
    bidx = np.arange(Q, dtype=np.uint16)
    centers = bidx[trace[table[bits(delta),inv[bidx^bits(t0)]]]==1]
    require(len(centers)==512 and bits(t0) not in centers, 'wrong active centers')
    brace = (x*(x+s0).inverse_mod(field)%field)**2 % field
    common_log = (1-logs[bits(s0*s0)]) % COFACTOR
    require(gcd(common_log,COFACTOR)==1, 'nonunit common multiplier')
    norm_rows.append((packed(brace), coordinates[Q], common_log))
    J0, J1 = j0.pow_mod(Q,field)*brace%field, j1.pow_mod(Q,field)*brace%field
    for tag in centers:
        b = sc[int(tag)]
        z = bidx[trace[table[int(tag)^bits(t0),inv]]==1]
        require(len(z)==512 and not np.any(z==0), 'incorrect conjugate pair count')
        linear = v+b*w
        coeffs = np.array([bits(u[i]) ^ table[z,bits(linear[i])] for i in range(5)])
        require(np.all(coeffs[-1]), 'nonreal fibre lost its leading term')
        coeffs = table[coeffs,inv[coeffs[-1]]]
        masks = sum(coeffs[i].astype('<u8') << (10*i) for i in range(5))
        source = product_tree([ring([sc[t] for t in coef]) for coef in coeffs.T])
        require(source*(x+s0)**2==(f0+b*f1).monic(), 'full quartic product failed in B[T]')
        blocks.append(masks)
        block_indices.append(np.full(512,tag,'<u2'))
        J = j0+b*j1
        factors = J.factor()[1]
        profile = tuple(sorted(p.degree() for p,e in factors for _ in range(e)))
        require(all(e==1 for p,e in factors) and J.degree()==6, 'repeated or infinite compact factor')
        profiles[profile] += 1
        target_count = sum(int(m) in targets for m in masks)
        require(target_count<=1, 'two prescribed quartics in a block')
        if target_count:
            target_profiles[profile] += 1
            target_blocks.add(int(tag))
        for p,e in factors:
            if p.degree()==4:
                quartics.add(packed(p))
        if profile==(2,2,2):
            log_j = sum(logs[scalar_index[Q*bits(p[1])+bits(p[0])]] for p,e in factors)
            exponent = (common_log + Q*log_j) % COFACTOR
            require(gcd(exponent,COFACTOR)==1, 'nonunit block exponent')
            calibrated[int(tag)] = exponent
            norm_rows.append((packed(J0+b*J1),coordinates[int(tag)],exponent))
            used_coordinates.add(int(tag))
        elif profile==(2,4):
            quadratic, = [p for p,e in factors if p.degree()==2]
            i = scalar_index[Q*bits(quadratic[1])+bits(quadratic[0])]
            exponent = (common_log + Q*logs[i]) % COFACTOR
            require(gcd(exponent,COFACTOR)==1,'nonunit quadratic multiplier')
            representative = brace*quadratic.pow_mod(Q,field)%field
            norm_rows.append((packed(representative),coordinates[int(tag)],exponent))
            used_coordinates.add(int(tag))
    masks, assignment = np.concatenate(blocks), np.concatenate(block_indices)
    order = np.argsort(masks)
    masks, assignment = masks[order], assignment[order]
    require(np.unique(masks).size==Q*Q//4 and len(target_blocks)==len(targets)==241, 'incomplete partition')
    require(profiles=={(2,2,2):80,(2,4):249,(6,):183}
            and target_profiles=={(2,2,2):42,(2,4):109,(6,):90}
            and set(coordinates)==used_coordinates and len(set(coordinates.values()))==330,
            'wrong compact or target profiles or repeated multiplier')
    prior = gzip.decompress(BANK.read_bytes())
    prior = {int(r[1],16) for blocks in json.loads(prior).values() for _,records in blocks for r in records}
    mask_set = set(map(int,masks))
    require(len(quartics)==249 and not quartics & mask_set and not quartics & prior,
            'a compact quartic recurs in the primary or earlier catalogue')
    require(sha256(masks.tobytes()).hexdigest()=='7e24621169475f8c1312bb721e909d368dcef8af4a3c433d7648c0282d727169'
            and sha256(assignment.tobytes()).hexdigest()=='11c3edbf45a7912dacca4ed778a23bf629ebfe679ec5bcbe2965917f992480d8',
            'incorrect quartic partition receipt')
    print(f"trace numerator {bits(delta)}, profiles {sorted(profiles.items())}, target profiles {sorted(target_profiles.items())}")
    print(f"extra quartics: {len(quartics)} distinct, {len(quartics & mask_set)} inside these blocks, {len(quartics & prior)} among prior 564")
    print("sorted mask digest",sha256(masks.tobytes()).hexdigest())
    print("corresponding centre digest",sha256(assignment.tobytes()).hexdigest(),flush=True)
    if args.csr:
        check_csr(args.csr,calibrated,assignment,masks)
    common, = [r for r in load_json('degree-1229-frobenius-models.json') if r['q']==Q]
    w0, = [r for r in load_json('degree-1229-height-two-gauss-bridge.json')['elements'] if r['name']=='W0']
    header = [int(model['binary_modulus_hex'],16),int(common['modulus_hex'],16),
              int(model['constant_generator_hex'],16),int(model['certified_generator_hex'],16),
              int(w0['power_basis_hex'],16),COFACTOR,*PRIMES,len(norm_rows)]
    source = '\n'.join(' '.join(map(str,row)) for row in [header,*norm_rows])+'\n'
    subprocess.run([args.norm_backend.resolve()],input=source,text=True,check=True)
    print('All 80 block products and all 250 other distinct multipliers are primitive in the original binary field.')


if __name__=='__main__':
    main()
