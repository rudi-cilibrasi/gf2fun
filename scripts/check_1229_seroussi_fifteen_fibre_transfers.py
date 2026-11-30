"""Check numerical and pullback substitutions in the signed degree-15 branch.

Use the --export-terms output of check_1229_seroussi_degree_fifteen_quartics.py.
The --norm-backend is check_1229_height_two_norm_bank.cpp built with NTL/GMP.
CPython 3.11, python-flint 0.9.0, NumPy and SymPy are sufficient.
"""
import argparse
from collections import Counter
from hashlib import sha256
import gzip
from contextlib import nullcontext
import json
from itertools import product
from math import gcd
from pathlib import Path
import struct

import numpy as np
from flint import fmpz_mod_poly_ctx
from period_coordinate import mask_of
from check_1229_hermitian_descent import product as balanced_product

from check_1229_height_two_norm_pairs import labels,require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_height_two_trace_line_descent import CubicConstants, R, numerical, model as geometry
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import BASE_LOGS, native_checks, signed_product
from check_1229_seroussi_large_places import Q, bits, packed, read_model, unpack
from check_1229_seroussi_real_blocks import base_tables
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial

RECEIPT = DATA/'degree-1229-seroussi-fifteen-fibre-transfers.json.gz'
MONIC = 1 << 30
ORIGINAL_SHA = '17aea6d2b122facdaf1a43efdf34a4768dcb675388ff6be592b4d6db55f92555'


def remaining(path, scalars):
    raw = path.read_bytes()
    require(sha256(raw).hexdigest()==ORIGINAL_SHA,'incorrect degree-fifteen signed terms')
    known = {int(r[1],16) for r in read_data('seroussi-degree-fifteen-circle-logs.json.gz')['rows']}
    sc = [bits(t*scalars[246])^6 for t in scalars]
    support = {}
    for line in raw.splitlines():
        m,e = map(int,line.split())
        if m.bit_length()==31 and m%Q!=sc[((m>>20)%Q)^1] or m.bit_length()==41 and m not in known:
            support[m] = e
    require(len(support)==1837676,'wrong starting residual size')
    return support


def projective_pairs(constants, support):
    """Recover the two individual cubic logs and the five pair logs from the earlier trace lines."""
    params = constants.parameters()
    rows = []
    for side in (0,1):
        a,b,c = constants.compact(params,side)
        m = constants.mul(b,constants.inv(a))
        n = constants.mul(c,constants.inv(a))
        argument = constants.mul(n,constants.inv(constants.mul(m,m)))
        split = ~constants.trace(argument)
        root = constants.mul(m[split],constants.lift(argument[split]))
        other = root^m[split]
        p,s = (constants.place(z)|MONIC for z in (root,other))
        kp,ks = (constants.norm(z)==R for z in (root,other))
        for P,S,k1,k2,param in zip(p,s,kp,ks,params[split],strict=True):
            P,S = int(P),int(S)
            if k1 and S in support:
                rows.append((S,P,int(param),side,'single'))
            elif k2 and P in support:
                rows.append((P,S,int(param),side,'single'))
            elif P in support and S in support:
                rows.append((P,S,int(param),side,'pair'))
    require(Counter(r[-1] for r in rows)=={'single':2,'pair':5},'incorrect trace-line intersections')
    return rows


def sibling(mask):
    a,b,c=(mask>>20)%Q,(mask>>10)%Q,mask%Q
    return MONIC | (a^1)<<20 | (b^1)<<10 | (a^b^c^1)


def binary_field():
    common, = [z for z in read_data('frobenius-models.json') if z['q']==Q]
    anchor, = [z for z in read_data('height-two-gauss-bridge.json')['elements'] if z['name']=='W0']
    return polynomial(int(common['modulus_hex'],16)),polynomial(int(anchor['power_basis_hex'],16))


def verify_value(z,e,row,field,anchor):
    require(z==polynomial(int(row['coordinate'],16)) and e%COFACTOR==int(row['log']) and
            gcd(e,COFACTOR)==1 and z.pow_mod(KNOWN,field)==anchor.pow_mod(KNOWN*(e%COFACTOR),field) and
            all(z.pow_mod(GROUP//p,field)!=1 for p in PRIMES),'incorrect primitive numerical multiplier')



def compatible_deletions(occurrences,bank,baseline,baseline_log,binary,anchor,receipt):
    """Test all signed subset differences and every primary failure of the sparse residuals."""
    weights=[bank[m][1]*v for m,v in occurrences.items()]
    scale=2*Q*pow(3,-1,COFACTOR)%COFACTOR
    choices=list(product((0,1),repeat=len(weights)))
    offsets=[scale*(baseline_log-sum(a*b for a,b in zip(row,weights)))%COFACTOR for row in choices]
    differences=[]
    for row in product((-1,0,1),repeat=len(weights)):
        if next((a for a in row if a),0)==1:
            differences.append(scale*sum(a*b for a,b in zip(row,weights))%COFACTOR)
    def units(points,first,last):
        ring=fmpz_mod_poly_ctx(COFACTOR)
        poly=balanced_product([ring([i,1]) for i in range(first,last+1)])
        acc=1
        for y in poly.multipoint_evaluate(points):
            acc=acc*int(y)%COFACTOR
        return gcd(acc,COFACTOR)==1
    require(len(differences)==9841 and units(differences,-858,858) and units(offsets,-166,692)
            and all(gcd(j,COFACTOR)==1 for j in range(1,859)),'cofactor collision or nonunit')
    common,=[a for a in read_data('frobenius-models.json') if a['q']==Q]
    root=polynomial(int(common['sparse_root_hex']['seroussi'],16)).pow_mod(10<<1213,binary)
    failures={'multipliers':[],'residuals':[]}
    for p in PRIMES:
        projection=GROUP//p
        step=anchor.pow_mod(projection*(3*pow(2,-1,p)%p),binary)
        y=step.pow_mod((-166)%p,binary)
        shifts={}
        for t in range(-166,693):
            shifts[mask_of(y)]=t
            y=y*step%binary
        require(len(shifts)==859,'repeated primary shifts')
        fixed=baseline.pow_mod(Q*projection%GROUP,binary).xgcd(binary)[1]
        projected=root.pow_mod(projection,binary)
        factors=[polynomial(bank[m][0]).pow_mod((projection*e*Q)%GROUP,binary) for m,e in occurrences.items()]
        for j,row in enumerate(choices):
            multiplier_inverse=fixed
            for use,z in zip(row,factors):
                if use:
                    multiplier_inverse=multiplier_inverse*z%binary
            for value,key in [(multiplier_inverse,'multipliers'),(projected*multiplier_inverse%binary,'residuals')]:
                t=shifts.get(mask_of(value))
                if t is not None:
                    failures[key].append([p,j,t])
    require(failures==receipt,
            'incorrect primary failures among 439808 signed products')
    print(f'All 439,808 multiplier exponents and all their differences are cofactor units; '
          f'{len(failures["residuals"])} residuals fail a known prime.')


def check(args):
    receipt=json.loads(gzip.decompress(RECEIPT.read_bytes()))
    model,field,sc,_,_=read_model()
    ring=field.context()
    terms=remaining(args.terms,sc)
    starting=len(terms)
    cubic=read_data('seroussi-sextic-pencils.json')['cubic']
    literal=int(cubic['target_mask'],16)
    primary=gzip.decompress((DATA/'degree-1229-seroussi-cubic-fibre-primary.bin.gz').read_bytes())
    q241={int.from_bytes(primary[8+164*i:14+164*i],'little') for i in range(241)}
    require(terms.keys() & (q241|{literal})=={literal} and terms[literal]==1,'wrong numerical catalogue overlap')
    for name in ['seroussi-septic-compact-circles.json.gz','seroussi-quartic-compacts.json']:
        require(not (terms.keys() & {int(z['mask'],16) for z in read_data(name)}),'unexpected earlier compact overlap')
    from check_1229_seroussi_degree_ten import cubic_fibre_masks
    from check_1229_seroussi_sextic_quartics import Constants, F, element
    theta=element(5941)
    real=np.array([bits(sum((theta**i for i in range(10) if j>>i&1),F.zero())) for j in range(Q)],dtype=np.int32)
    restrict=np.full(Q**2,-1,dtype=np.int32)
    restrict[real]=np.arange(Q)
    require(terms.keys().isdisjoint(cubic_fibre_masks(Constants(),real,restrict)),'unexpected quartic-column overlap')
    constants=CubicConstants()
    trace=projective_pairs(constants,terms)
    occurrences,requests={},[]
    for P,S,b,side,kind in trace:
        product=P if kind=='single' else packed(unpack(P,ring,sc)*unpack(S,ring,sc))
        exponent=terms.pop(P) if kind=='single' else terms.pop(S)
        if kind=='pair':
            terms[P]-=exponent
            if not terms[P]:
                del terms[P]
        occurrences[product]=exponent
        requests.append((product,S^MONIC if kind=='single' else 0,b,side))
    logs=numerical(constants,requests,cofactor_exponents(BASE_LOGS),COFACTOR,geometry())
    occurrences[literal]=terms.pop(literal)
    logs[literal]=int(read_data('seroussi-cubic-fibre-cofactor-log.json')['cubic'])
    require(starting-len(terms)==11,'wrong trace-line reduction')
    # In degree four the fixed points of translation by one descend directly
    # to known quadratic norms: P(X)=h(X)^2+c h(X)+k.
    quartic_masks=np.fromiter((m for m in terms if m.bit_length()==41),dtype=np.int64)
    a,b,c,d=((quartic_masks>>j)%Q for j in (30,20,10,0))
    shift=(1<<40)|(a<<30)|((a^b)<<20)|((a^c)<<10)|(d^1^a^b^c)
    require(not np.any(np.isin(shift[shift!=quartic_masks],quartic_masks)),'unexpected distinct quartic siblings')
    fixed,=quartic_masks[shift==quartic_masks]
    fixed=int(fixed)
    P=unpack(fixed,ring,sc)
    x=ring.gen()
    h=x*x+x+sc[246]
    c=P[1]
    k=P[0]+sc[246]**2+c*sc[246]
    I=ring([sc[6]**2/k,c*sc[6]/k,sc[1]])
    require(P==h*h+c*h+k and I.is_irreducible() and packed(I)==0x196f1e and fixed==0x1001b86e79f,
            'incorrect fixed quartic descent')
    scalar_index={m:i for i,(m,) in enumerate(struct.iter_unpack('<I',labels()))}
    logs[fixed]=(cofactor_exponents(BASE_LOGS)[scalar_index[packed(I)%(Q**2)]]-1)*pow(Q,-1,COFACTOR)%COFACTOR
    occurrences[fixed]=terms.pop(fixed)
    require(starting-len(terms)==12 and occurrences[fixed]==1,'wrong fixed quartic multiplicity')
    bank={int(m,16):(int(z,16),int(e)) for m,z,e in receipt['group']}
    require(set(logs)==set(bank) and all(e==bank[m][1] for m,e in logs.items()),'incorrect projected logs')
    delta=signed_product(occurrences,field,sc)
    exponent=sum(occurrences[m]*v for m,v in logs.items())%COFACTOR
    row=receipt['multipliers']['numerical']
    bank[packed(delta)]=(int(row['coordinate'],16),exponent)
    native_checks(args.norm_backend,model,bank)
    binary,anchor=binary_field()
    correction=polynomial(int(row['coordinate'],16))
    verify_value(correction,exponent,row,binary,anchor)
    old=read_data('seroussi-degree-fifteen-circle-logs.json.gz')['multipliers']
    local=polynomial(int(old['fifteen']['coordinate'],16))*correction%binary
    local_e=int(old['fifteen']['log'])+exponent
    root=polynomial(int(old['root']['coordinate'],16))*correction.xgcd(binary)[1]%binary
    root=root*polynomial(bank[literal][0]).pow_mod(1<<560,binary)%binary
    root_e=int(old['root']['log'])-exponent+(logs[literal]<<560)
    verify_value(local,local_e,receipt['multipliers']['fifteen'],binary,anchor)
    verify_value(root,root_e,receipt['multipliers']['whole'],binary,anchor)

    # After applying q-Frobenius, a pair P,P(X+1) can be replaced by its
    # image under R. Check this as a B-polynomial identity for every pair.
    x=ring.gen()
    h=x*x+x+sc[246]
    scaled={m:Q*e for m,e in terms.items()}
    pairs=[(m,sibling(m),e) for m,e in terms.items() if m.bit_length()==31 and m<sibling(m)
           and terms.get(sibling(m))==e]
    weight=0
    for m,s,e in pairs:
        P=unpack(m,ring,sc)
        a,b,c=P[2],P[1],P[0]
        z=1+a
        k=1+sc[246]+a+b
        l=z*sc[246]+c
        A=z*z+z+sc[246]
        B=z*k+l+k*k
        C=l*l+l*k+sc[246]*k*k
        u=sc[6]
        image=ring([u**3/C,u*u*A/C,u*B/C,sc[1]])
        H=sum((image[j]*u**j*h**(3-j) for j in range(4)),ring.zero())
        require(H*image[0]**-1==P*unpack(s,ring,sc) and image.is_irreducible(),'incorrect sibling pullback')
        scaled[m]-=Q*e
        scaled[s]-=Q*e
        target=packed(image)
        scaled[target]=scaled.get(target,0)+e
        weight+=e
    scaled={m:e for m,e in scaled.items() if e}
    require(len(pairs)==858 and weight==526,'incorrect sibling transfers')
    digest=sha256()
    with args.export_terms.open('wb') if args.export_terms else nullcontext() as output:
        for m,e in sorted(scaled.items()):
            line=f'{m} {e}\n'.encode('ascii')
            digest.update(line)
            if output is not None:
                output.write(line)
    require(len(scaled)==receipt['residual_count'] and digest.hexdigest()==receipt['residual_sha256'],
            'incorrect residual frontier')
    half=pow(2,-1,GROUP)
    k=(-3*weight*half)%GROUP
    local=local.pow_mod(Q,binary)*anchor.pow_mod(k,binary)%binary
    root=root.pow_mod(Q,binary)*anchor.pow_mod((-k)%GROUP,binary)%binary
    verify_value(local,Q*local_e+k,receipt['multipliers']['folded_fifteen'],binary,anchor)
    verify_value(root,Q*root_e-k,receipt['multipliers']['folded_whole'],binary,anchor)
    baseline=polynomial(int(old['root']['coordinate'],16))*polynomial(bank[literal][0]).pow_mod(1<<560,binary)%binary
    compatible_deletions(occurrences,bank,baseline,int(old['root']['log'])+(logs[literal]<<560),
                         binary,anchor,receipt['primary_failures'])
    print(f'Nine primitive numerical factors/products, 858 sibling substitutions, {len(scaled):,} residual places; '
          'both folded multipliers are primitive.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--terms',required=True,type=Path)
    parser.add_argument('--norm-backend',required=True,type=Path)
    parser.add_argument('--export-terms',type=Path,help='write the final signed residual masks and exponents')
    check(parser.parse_args())
