"""Fold equal-weight translation pairs in the signed degree-eleven Seroussi reduction.

Supply the --export-terms file of check_1229_seroussi_eleven_quartics.py.
Requires NumPy, SymPy and python-flint 0.9.0. The norm backend is built from
check_1229_height_two_norm_bank.cpp. Use --export-terms for the folded residual
and --check-products for the aggregate pullback identities in the original field.
"""
import argparse
from hashlib import file_digest, sha256
from math import gcd, prod
from pathlib import Path
import struct

import numpy as np

from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_fifteen_quartics import calibrated_terms
from check_1229_seroussi_degree_ten import BASE_LOGS, native_checks, signed_product
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import Q, bits, packed, read_model
from check_1229_seroussi_real_blocks import base_tables
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import polynomial


def translate(masks, degree):
    """Translate every monic P(X) by X -> X+1 in the packed polynomial basis."""
    shifted = masks.copy()
    for i in range(1, degree+1):
        coefficient = (masks >> (10*i)) % Q
        for j in range(i):
            if (i & j) == j:
                shifted ^= coefficient << (10*j)
    return shifted


def image(masks, partners, d, table, inverse, sc):
    """Factor the entire product as F(h), then return monic X^d F(6/X)/F(0)."""
    pairs = [[((z >> (10*i)) % Q).astype(np.uint16) for i in range(d+1)]
             for z in (masks, partners)]
    product = np.zeros((2*d+1, len(masks)), dtype=np.uint16)
    for i, a in enumerate(pairs[0]):
        for j, b in enumerate(pairs[1]):
            product[i+j] ^= table[a,b]
    # Eliminate the leading even powers using h^j. Every odd remainder must vanish.
    h = [246,1,1]
    powers = [[1]]
    for j in range(d):
        p = [0]*(2*j+3)
        for k, a in enumerate(powers[-1]):
            for i, b in enumerate(h):
                p[k+i] ^= int(table[a,b])
        powers.append(p)
    coefficients = []
    for j in reversed(range(d+1)):
        lead = product[2*j].copy()
        coefficients.append(lead)
        for i, a in enumerate(powers[j]):
            product[i] ^= table[a,lead]
    require(not np.any(product) and np.all(coefficients[0]==1) and np.all(coefficients[-1]),
            'product is not monic F(h) with F(0) nonzero')
    scale = inverse[coefficients[-1]]
    target = np.zeros(len(masks), dtype=np.int64)
    u = sc[6]
    for j, a in enumerate(coefficients):
        coefficient = table[scale,table[a,bits(u**(d-j))]]
        target |= coefficient.astype(np.int64) << (10*j)
    require(np.all(target >> (10*d)==1) and len(np.unique(target))==len(target),
            'distinct sibling pairs must give distinct monic images')
    return target


def real_cubic(masks, table):
    return masks % Q == (table[(masks >> 20) % Q ^ 1,246] ^ 6)


def fold(masks, weights, degree, sc, table, inverse, quartics, check_field):
    selected = (masks >> (degree*10)) == 1
    ms, ws = masks[selected], weights[selected]
    prior = real_cubic(ms,table) if degree==3 else np.isin(ms,quartics)
    ms, ws = ms[~prior], ws[~prior]
    shifted = translate(ms,degree)
    pos = np.minimum(np.searchsorted(ms,shifted),len(ms)-1)
    left = np.flatnonzero((shifted>ms) & (ms[pos]==shifted) & (ws[pos]==ws))
    right = pos[left]
    parents = image(ms[left],ms[right],degree,table,inverse,sc)
    if check_field is not None:
        x = check_field.context().gen()
        sources = {int(ms[i]):int(ws[i]) for indices in (left,right) for i in indices}
        images = {int(m):int(e) for m,e in zip(parents,ws[left])}
        actual = signed_product(sources,check_field,sc).pow_mod(Q,check_field)
        factor = x.pow_mod((degree*int(ws[left].sum()))%(Q**1229-1),check_field)
        expected = signed_product(images,check_field,sc)
        ratio = actual*factor % check_field * expected.inverse_mod(check_field) % check_field
        require(ratio.degree()==0, 'aggregate original-field fold identity failed')
        print('Verified both signed products in the original field for degree',degree,flush=True)
    values, counts = np.unique(ws[left],return_counts=True)
    profile = {int(v):int(c) for v,c in zip(values,counts)}
    print('Degree',degree,'sibling pair counts by signed multiplicity',profile,flush=True)
    known = real_cubic(parents,table) if degree==3 else np.isin(parents,quartics)
    traced = {int(m):int(e) for m,e in zip(parents[known],ws[left][known])}
    print('Previously calibrated parent family',len(traced),flush=True)
    parents, parent_weights = parents[~known], ws[left][~known]
    scaled = ws*Q
    scaled[left] = scaled[right] = 0
    pos = np.minimum(np.searchsorted(ms,parents),len(ms)-1)
    hit = ms[pos]==parents
    scaled[pos[hit]] += parent_weights[hit]
    keep = scaled!=0
    result = np.column_stack((np.concatenate((ms[keep],parents[~hit])),
                              np.concatenate((scaled[keep],parent_weights[~hit]))))
    result = result[np.argsort(result[:,0])]
    require(np.all(result[1:,0]>result[:-1,0]),'duplicate folded support')
    print('Residual places',len(result),'parent masks already present',int(hit.sum()),flush=True)
    return result, traced, int(ws[left].sum()), profile


def run(args):
    previous = read_data('seroussi-eleven-quartics.json.gz')['frontier']
    circles = read_data('seroussi-eleven-circle-logs.json.gz')
    with args.terms.open('rb') as stream:
        require(file_digest(stream,'sha256').hexdigest()==previous['sha256'],'wrong signed input')
    rows = np.loadtxt(args.terms,dtype=np.int64)
    model, field, sc, _, _ = read_model()
    table, inverse, _ = base_tables(sc)
    quartics = np.array([row[0] for row in circles['rows']],dtype=np.int64)
    receipt = read_data('seroussi-eleven-siblings.json')
    symbolic = 0
    numerical = {}
    check = sha256()
    profiles = {}
    for d in (3,4):
        folded, hits, weight, profile = fold(rows[:,0],rows[:,1],d,sc,table,inverse,quartics,
                                                  field if args.check_products else None)
        check.update(folded.astype('<i8',copy=False).tobytes())
        if args.export_terms:
            with args.export_terms.open('wb' if d==3 else 'ab') as stream:
                np.savetxt(stream,folded,fmt='%d')
        profiles[d] = [len(folded),profile]
        symbolic -= weight*d
        numerical.update(hits)
    print('Folded binary mask/weight digest',check.hexdigest(),flush=True)
    index = {m:i for i,(m,) in enumerate(struct.iter_unpack('<I',labels()))}
    known, rest, exponent = calibrated_terms(numerical,sc,cofactor_exponents(BASE_LOGS),index)
    require(not rest, 'unhandled parent logarithm')
    selected = signed_product(known,field,sc)
    common, anchor = binary_field()
    require(check.hexdigest()==receipt['folded_sha256'] and symbolic==receipt['symbolic'] and
            len(known)==receipt['parents'], 'incorrect final support or calibration')
    for d,(size,counts) in profiles.items():
        expected_size, expected_counts = receipt['counts'][str(d)]
        require(size==expected_size and counts=={int(k):v for k,v in expected_counts.items()},
                'incorrect signed pair distribution')
    native_checks(args.norm_backend,model,{packed(selected):(int(receipt['parent_coordinate'],16),exponent)})
    require(str(exponent)==receipt['parent_log'],'incorrect parent cofactor logarithm')
    delta = polynomial(int(receipt['parent_coordinate'],16))
    k = symbolic*pow(2,-1,GROUP)%GROUP
    correction = delta*anchor.pow_mod(k,common)%common
    print('Symbolic correction numerator and absorbed parent count',symbolic,len(known),flush=True)
    for name,sign in [('degree11',1),('degree44',-1),('whole',-1)]:
        old = circles['multipliers'][name]
        z = polynomial(int(old['coordinate'],16)).pow_mod(Q,common)
        z = z*(correction if sign==1 else correction.xgcd(common)[1])%common
        e = (Q*int(old['log'])+sign*(k+exponent))%COFACTOR
        require(z.pow_mod(KNOWN,common)==anchor.pow_mod(KNOWN*e,common),'incorrect folded power')
        order_index = gcd(e,COFACTOR)*prod(p for p in PRIMES if z.pow_mod(GROUP//p,common)==1)
        require(order_index==1 and str(e)==receipt['multipliers'][name]['log'] and
                z==polynomial(int(receipt['multipliers'][name]['coordinate'],16)),
                'incorrect primitive folded multiplier')
        print(name,'exact index',order_index,flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--terms',type=Path,required=True)
    parser.add_argument('--norm-backend',type=Path,required=True)
    parser.add_argument('--export-terms',type=Path)
    parser.add_argument('--check-products',action='store_true')
    run(parser.parse_args())
