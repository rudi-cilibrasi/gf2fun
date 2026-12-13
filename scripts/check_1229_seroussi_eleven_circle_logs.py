"""Find and numerically calibrate scalar-circle and translation-fixed quartics in the degree-11 Seroussi branch.

Supply the --export-terms output of check_1229_seroussi_eleven_quartics.py.
Compile check_1229_seroussi_quartic_orders.cpp with C++17, -O3, -fopenmp,
-lntl and -lgmp and supply the binary with --backend. --census independently
reconstructs all successful rows from the 9,717,503 quartic masks. --export-logs
writes decimal (mask, signed multiplicity, log modulo C, group index) rows.
Uses CPython 3.11, python-flint 0.9.0, NumPy and SymPy.
"""
import argparse
from collections import Counter
from hashlib import sha256
import gzip
from itertools import combinations
import json
from math import gcd, prod
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

import numpy as np

from check_1229_height_two_norm_pairs import labels, model_parameters, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import F,K,T,bits,element
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import BASE_LOGS, native_checks, signed_product
from check_1229_seroussi_eleven_quartics import prescribed_logs
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import Q,packed,read_model,unpack
from check_1229_seroussi_real_blocks import base_tables
from check_1229_seroussi_sextic_quartics import Constants,circle,scalar_indices
from check_degree_1229 import COFACTOR,GROUP,KNOWN,PRIMES
from check_factor_base import DATA,polynomial

RECEIPT=DATA/'degree-1229-seroussi-eleven-circle-logs.json.gz'
BATCH=150000


def search(batch,ring,sc,table,inv):
    """Solve the two affine coefficient equations in each quartic residue field."""
    masks=batch['mask']
    mod=np.asarray([(masks>>(10*j))%Q for j in range(4)],dtype=np.uint16)
    x=ring.gen()
    h=x*x+x+sc[246]
    D=x*h
    den=D+sc[6]
    def reduce(p):
        for i in reversed(range(4,len(p))):
            for j in range(4):
                p[i-4+j]^=table[p[i],mod[j]]
        return p[:4]
    def vector(f):
        return np.array([np.full(len(masks),bits(f[j]),dtype=np.uint16) for j in range(4)])
    def mul(a,b):
        p=np.zeros((7,len(masks)),dtype=np.uint16)
        for i in range(4):
            for j in range(4):
                p[i+j]^=table[a[i],b[j]]
        return reduce(p)
    def frobenius(a):
        for _ in range(10):
            p=np.zeros((7,len(masks)),dtype=np.uint16)
            p[::2]=table.diagonal()[a]
            a=reduce(p)
        return a
    g=vector(den)
    gq=frobenius(g)
    def difference(a):
        return mul(frobenius(a),g)^mul(a,gq)
    target=difference(vector(D))^mul(g,gq)
    left=difference(vector(sc[6]*x))
    right=difference(vector(h))
    a=np.zeros(len(masks),dtype=np.uint16)
    c=a.copy()
    assigned=np.zeros(len(masks),dtype=bool)
    for i,j in combinations(range(4),2):
        det=table[left[i],right[j]]^table[left[j],right[i]]
        use=(det!=0)&(~assigned)
        k=inv[det[use]]
        a[use]=table[k,(table[target[i],right[j]]^table[target[j],right[i]])[use]]
        c[use]=table[k,(table[left[i],target[j]]^table[left[j],target[i]])[use]]
        assigned|=use
    require(assigned.all(),'singular coefficient system at a quartic')
    rows=[]
    fixed=(mod[3]==0)&((mod[2]^mod[1])==1)
    for j in np.flatnonzero(fixed):
        rows.append([int(masks[j]),int(batch['weight'][j])])
    for j in np.flatnonzero(np.all(target==(table[a,left]^table[c,right]),axis=0)):
        mask=int(masks[j])
        P=unpack(mask,ring,sc)
        z=(D+sc[a[j]]*sc[6]*x+sc[c[j]]*h)*den.inverse_mod(P)%P
        rho=z*(z+1)%P
        require(z.pow_mod(Q,P)+z==1 and rho.degree()<=0,'incorrect nonreal coefficient')
        if rho[0]!=sc[a[j]]*sc[c[j]]:
            rows.append([mask,int(batch['weight'][j]),int(a[j]),int(c[j]),bits(rho[0])])
    return sorted(rows)


def memberships(path,rows,scan):
    expected={m:e for m,e,*_ in rows}
    quartics=0
    found=set()
    digest=sha256()
    if scan:
        _,field,sc,*_=read_model()
        ring=field.context()
        table,inv,_=base_tables(sc)
        table=table.astype(np.uint16)
        batch=np.empty(BATCH,dtype=[('mask','<u8'),('weight','<i8')])
        used=0
        recovered=[]
    with path.open('rb') as src:
        for line in src:
            digest.update(line)
            m,e=map(int,line.split())
            if m.bit_length()!=41:
                continue
            quartics+=1
            if m in expected:
                require(e==expected[m] and m not in found,'incorrect signed quartic occurrence')
                found.add(m)
            if scan:
                batch[used]=(m,e)
                used+=1
                if used==len(batch):
                    recovered.extend(search(batch,ring,sc,table,inv))
                    used=0
    if scan:
        if used:
            recovered.extend(search(batch[:used],ring,sc,table,inv))
        require(recovered==rows,'incomplete scalar-circle or fixed-quartic census')
    frontier=read_data('seroussi-eleven-quartics.json.gz')['frontier']
    require(len(rows)==len(expected)==len(found)==9422 and quartics==9717503 and
            digest.hexdigest()==frontier['sha256'],'incorrect original signed support')


def logarithms(rows):
    theta=element(5941)
    emb=[sum((theta**i for i in range(10) if j>>i&1),F.zero()) for j in range(Q)]
    real=np.array([bits(z) for z in emb],dtype=np.int32)
    restrict=np.full(Q*Q,-1,dtype=np.int32)
    restrict[real]=np.arange(Q)
    const=Constants()
    scalar_id=scalar_indices(const,restrict)
    index={k:i for i,(k,) in enumerate(struct.iter_unpack('<I',labels()))}
    logs=cofactor_exponents(BASE_LOGS)
    h=T*T+T+emb[246]
    u=emb[6]
    beta={}
    values=[]
    for m,_,*circle_data in rows:
        P=K([emb[(m>>(10*j))%Q] for j in range(5)])
        if circle_data:
            a,c,rho=circle_data
            if rho not in beta:
                beta[rho]=min((z for z,_ in (T*T+T+emb[rho]).roots()),key=bits)
            b=beta[rho]
            require(b+b.frobenius(10)==1 and b*(b+1)!=emb[a]*emb[c],'degenerate circle')
            J=u*(emb[a]*T+b)+((b+1)*T+emb[c])*h
            factor=J.gcd(P).monic()
            remainder,rem=divmod(J,factor)
            require(factor.degree()==2 and factor.is_irreducible() and rem.is_zero() and remainder.degree()==1 and
                    factor*K([z.frobenius(10) for z in factor])==P,'incorrect quartic compact')
            pts=circle(const,real,int(real[a]),bits(b),int(real[c]))
            pole=bits(remainder[0]/remainder[1])
            e=sum(logs[i] for i in scalar_id[pts])-1-Q*logs[scalar_id[pole]]
        else:
            c=P[1]
            k=P[0]+emb[246]**2+c*emb[246]
            t,n=u*c/k,u*u/k
            require(P==h*h+c*h+k,'incorrect translation-fixed polynomial')
            label=Q*int(restrict[bits(t)])+int(restrict[bits(n)])
            require(label in index and t!=0,'image is not an irreducible quadratic')
            e=logs[index[label]]-1
        values.append(e*pow(Q,-1,COFACTOR)%COFACTOR)
    require(len(set(values))==len(values),'repeated cofactor logarithm')
    return values


def direct(backend,rows,exponents,degree=4):
    common,=[z for z in read_data('frobenius-models.json') if z['q']==Q]
    base,=[z for z in read_data('height-two-gauss-bridge.json')['elements'] if z['name']=='W0']
    header=[*model_parameters(common,(6,246)),int(base['power_basis_hex'],16),*PRIMES]
    with TemporaryDirectory() as temporary:
        t=Path(temporary)
        masks,coordinates,flags,logs=(t/n for n in ('masks','coordinates','flags','logs'))
        masks.write_bytes(b''.join(struct.pack('<Q',row[0]) for row in rows))
        logs.write_bytes((1).to_bytes(118,'little')+exponents)
        mode = ['--targets'] if degree==4 else ['--degree',str(degree)]
        subprocess.run([backend.resolve(),*mode,masks,coordinates,flags,*([logs] if exponents else [])],
                       input=' '.join(map(str,header))+'\n',text=True,check=True)
        out=coordinates.read_bytes()
        fail=flags.read_bytes()
    require(len(out)==160*len(rows) and len(fail)==1+len(rows) and fail[0]==0,'incorrect native return size')
    return out,fail[1:]


def check(args):
    rec=json.loads(gzip.decompress(RECEIPT.read_bytes()))
    rows=rec['rows']
    memberships(args.terms,rows,args.census)
    values=logarithms(rows)
    raw=b''.join(e.to_bytes(118,'little') for e in values)
    coords,fail=direct(args.backend,rows,raw)
    require(sha256(raw).hexdigest()==rec['logs_sha256'] and sha256(coords).hexdigest()==rec['coordinates_sha256'],
            'original norm or projected log changed')
    binary,base=binary_field()
    groups={}
    indices=[]
    missing=[]
    for j,(row,e,flag) in enumerate(zip(rows,values,fail,strict=True)):
        m,weight=row[:2]
        z=polynomial(int.from_bytes(coords[160*j:160*j+160],'little'))
        groups[weight]=groups.get(weight,polynomial(1))*z%binary
        indices.append(gcd(e,COFACTOR)*prod(p for i,p in enumerate(PRIMES) if flag>>i&1))
        if flag:
            missing.append([m,weight,flag])
    require(missing==rec['missing'] and Counter(indices)=={1:9421,36871:1},'incorrect group-index distribution')
    delta=polynomial(1)
    for weight,z in groups.items():
        delta=delta*z.pow_mod(weight%GROUP,binary)%binary
    de=sum(e*row[1] for row,e in zip(rows,values))%COFACTOR
    previous=read_data('seroussi-eleven-quartics.json.gz')
    local=polynomial(int(previous['orders']['coordinate'],16))*delta%binary
    le=(int(previous['frontier']['exponent'])+de)%COFACTOR
    correction=-(22*Q**3+11*Q**2)*pow(2,-1,GROUP)%GROUP
    branch=base.pow_mod(correction,binary)*local.xgcd(binary)[1]%binary
    branch_e=(correction-le)%COFACTOR
    large=read_data('seroussi-large-places.json')
    literal=read_data('seroussi-sextic-pencils.json')['cubic']
    known=polynomial(int(large['solved_coordinate'],16))*polynomial(int(literal['target_coordinate'],16))%binary
    whole=known.pow_mod(Q**4,binary)*branch%binary
    whole_e=(Q**4*(int(large['solved_log'])+prescribed_logs()[0x4b393fe6])+branch_e)%COFACTOR
    for name,z,e in [('increment',delta,de),('degree11',local,le),('degree44',branch,branch_e),('whole',whole,whole_e)]:
        r=rec['multipliers'][name]
        require(z==polynomial(int(r['coordinate'],16)) and e==int(r['log']) and gcd(e,COFACTOR)==1 and
                z.pow_mod(KNOWN,binary)==base.pow_mod(KNOWN*e,binary) and
                all(z.pow_mod(GROUP//p,binary)!=1 for p in PRIMES),'incorrect primitive multiplier')
    if args.aggregate_backend:
        model,ext,sc,_,_=read_model()
        value=signed_product({r[0]:r[1] for r in rows},ext,sc)
        increment=rec['multipliers']['increment']
        native_checks(args.aggregate_backend,model,{packed(value):(int(increment['coordinate'],16),de)})
    if args.export_logs:
        with args.export_logs.open('w') as stream:
            for row,e,idx in zip(rows,values,indices):
                stream.write(f'{row[0]} {row[1]} {e} {idx}\n')
    print('9,422 numerical quartic logs: 9,421 primitive norms and one index 36,871. '
          'The signed increment and all three updated multipliers are primitive.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--terms',required=True,type=Path)
    parser.add_argument('--backend',required=True,type=Path)
    parser.add_argument('--census',action='store_true')
    parser.add_argument('--export-logs',type=Path)
    parser.add_argument('--aggregate-backend',type=Path,help='check the signed product in E with check_1229_height_two_norm_bank.cpp')
    check(parser.parse_args())
