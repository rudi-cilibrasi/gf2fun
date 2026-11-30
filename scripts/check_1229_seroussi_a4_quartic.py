"""Verify an A4 pencil through an actual unresolved quartic with no cubic pencil.

--terms is the signed export of check_1229_seroussi_eleven_trace_lines.py.
--norm-backend is compiled from check_1229_height_two_norm_bank.cpp.
Dependencies are python-flint 0.9.0, NumPy and SymPy.
"""
import argparse
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
import struct

import numpy as np
from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_fifteen_quartics import calibrated_terms
from check_1229_seroussi_degree_ten import BASE_LOGS, native_checks, signed_product
from check_1229_seroussi_fifteen_fibre_transfers import binary_field, verify_value
from check_1229_seroussi_large_places import Q, packed, read_model, unpack
from check_degree_1229 import COFACTOR
from check_factor_base import polynomial

PLACE = 0x1dbaebb2480


def cubic_pencils(p, h, u):
    """Intersect the projective kernel of the six divided differences with Gr(2,4)."""
    ring = p.context()
    x = ring.gen()
    y = h.inverse_mod(p)*u%p
    s, t = x+y, x*y%p
    columns = [ring.one(),s,s*s%p+t,t,s*t%p,t*t%p]
    matrix = [[v[i] for v in columns] for i in range(4)]
    pivots = []
    for j in range(6):
        row = len(pivots)
        other = next((i for i in range(row,4) if not matrix[i][j].is_zero()),None)
        if other is None:
            continue
        matrix[other],matrix[row] = matrix[row],matrix[other]
        scale = matrix[row][j].inverse()
        matrix[row] = [c*scale for c in matrix[row]]
        for i in range(4):
            if i!=row:
                scale = matrix[i][j]
                matrix[i] = [a+scale*b for a,b in zip(matrix[i],matrix[row])]
        pivots.append(j)
    require(len(pivots)==4,'unexpected dimension of the cubic-pencil kernel')
    basis = []
    for free in sorted(set(range(6))-set(pivots)):
        v = [p[0]*0]*6
        v[free] = v[free]+1
        for i,j in enumerate(pivots):
            v[j] = matrix[i][free]
        basis.append(v)
    z = [ring([a,b]) for a,b in zip(*basis)]
    pfaffian = z[0]*z[5]+z[1]*z[4]+z[2]*z[3]
    require(pfaffian.degree()==2 and pfaffian.is_irreducible(),'real pencil of degree at most three exists')


def terms(field, sc):
    ring = field.context()
    x, u = ring.gen(), sc[6]
    h = x*x+x+sc[246]
    p = unpack(PLACE,ring,sc)
    require(p.is_irreducible(),'incorrect quartic')
    cubic_pencils(p,h,u)
    a,b,d = (sc[v] for v in (515,757,442))
    n,den = a*x+b,x+d
    nr,dr = a*u+b*h,u+d*h
    A,D = n*(n+den)**3,den**4
    compact = nr*(nr+dr)**3*D+dr**4*A
    v = den*dr
    fixed = x*h+u
    phi = n*nr*v**2+((a*d+b)*fixed+v)**3
    require(sorted((packed(f),m) for f,m in phi.factor()[1])==[(0x123fee,1),(0x5f2e794d,1),(PLACE,1)],
            'incorrect three off-diagonal factors')
    require(compact==(a*d+b)*fixed*phi and
            sorted((f.degree(),e) for f,e in phi.factor()[1])==[(2,1),(3,1),(4,1)] and
            (phi%p).is_zero(),'incorrect off-diagonal compact')
    counts, signed = Counter(),Counter()
    for member in [D,*(A+c*D for c in sc)]:
        factors = member.factor()[1]
        # Use homogeneous fibres so the point at infinity also contributes to the profile.
        profile = sorted([1]*(4-member.degree())+[f.degree() for f,m in factors for _ in range(m)])
        counts[tuple(profile)] += 1
        for f,m in factors:
            signed[packed(f)] += m
    require(counts=={(1,1,1,1):87,(2,2):256,(1,3):682},'incorrect source fibre types')
    for f,m in compact.factor()[1]:
        signed[packed(f)] -= Q*m
    require(signed.pop(PLACE)==-Q,'incorrect prescribed quartic multiplicity')
    index = {m:i for i,(m,) in enumerate(struct.iter_unpack('<I',labels()))}
    known,rest,e = calibrated_terms({m:w for m,w in signed.items() if w},sc,cofactor_exponents(BASE_LOGS),index)
    require(all(m.bit_length()==31 for m in rest) and Counter(rest.values())=={1:681,-Q:1},
            'incorrect signed cubic support')
    value = signed_product(known,field,sc)*h.pow_mod(4*Q,field)%field
    remaining = signed_product(rest,field,sc)
    proportional = value*remaining*p.pow_mod(Q,field).inverse_mod(field)%field
    require(proportional.degree()==0,'incorrect original-field signed equation')
    return rest,value,(e-2)%COFACTOR


def incidence(path, rest):
    rows = np.loadtxt(path,dtype='<i8')
    require(len(rows)==12575525+9707916 and np.all(rows[1:,0]>rows[:-1,0]),'incorrect preceding support')
    digest = sha256(rows.tobytes()).hexdigest()
    pos = np.searchsorted(rows[:,0],PLACE)
    require(tuple(rows[pos])==(PLACE,Q),'A4 target missing from degree-eleven equation')
    common = cancel = 0
    for m,e in rest.items():
        j = np.searchsorted(rows[:,0],m)
        if rows[j,0]==m:
            common+=1
            cancel+=int(rows[j,1]==-e)
    return digest,common,cancel


def check(args):
    receipt = read_data('seroussi-a4-quartic.json')
    md,field,sc,_,_ = read_model()
    rest, representative, e = terms(field,sc)
    digest,common,cancel = incidence(args.terms,rest)
    require([digest,len(rest),common,cancel]==receipt['incidence'] and
            e==int(receipt['increment']['log']) and gcd(e,COFACTOR)==1,'incorrect signed support or numerical multiplier')
    updated = 12575525+len(rest)-common-cancel
    native_checks(args.norm_backend,md,{packed(representative):(int(receipt['increment']['coordinate'],16),e)})
    binary,anchor = binary_field()
    z = polynomial(int(receipt['increment']['coordinate'],16))
    previous = read_data('seroussi-eleven-trace-lines.json.gz')['multipliers']
    for name, sign in [('degree11',1),('degree44',-1),('whole',-1)]:
        pre = previous[name]
        image = polynomial(int(pre['coordinate'],16))*(z if sign==1 else z.xgcd(binary)[1])%binary
        verify_value(image,int(pre['log'])+sign*e,receipt['multipliers'][name],binary,anchor)
    print(f'Quartic 0x{PLACE:x}, weight 1024, has no real cubic pencil. The A4 equation has {len(rest)} unresolved cubics.')
    print(f'{common} already occur and {cancel} cancel. The new support has {updated:,} cubics and 9,707,915 quartics.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--terms',type=Path,required=True)
    parser.add_argument('--norm-backend',type=Path,required=True)
    check(parser.parse_args())
