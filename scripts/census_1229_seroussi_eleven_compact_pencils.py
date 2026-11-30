"""Enumerate the Hermitian compact incidences for signed degree-eleven cubic and quartic places."""
import argparse
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

import numpy as np

from check_1229_height_two_norm_pairs import require
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_large_places import Q,bits,packed,read_model,unpack
from check_1229_seroussi_real_blocks import base_tables
from check_1229_seroussi_quartic_compacts import circle_basis


def solve(target,left,right,table,inv):
    """Yield all solutions in the two unknowns, including deficient ranks."""
    d,n=target.shape
    b=np.zeros(n,dtype=np.uint16)
    c=b.copy()
    assigned=np.zeros(n,dtype=bool)
    for i,j in combinations(range(d),2):
        det=table[left[i],right[j]]^table[left[j],right[i]]
        use=(det!=0)&(~assigned)
        scale=inv[det[use]]
        b[use]=table[scale,(table[target[i],right[j]]^table[target[j],right[i]])[use]]
        c[use]=table[scale,(table[left[i],target[j]]^table[left[j],target[i]])[use]]
        assigned|=use
    for j in np.flatnonzero(assigned & np.all(target==(table[b,left]^table[c,right]),axis=0)):
        yield j,int(b[j]),int(c[j])
    for j in np.flatnonzero(~assigned):
        L,R,T=left[:,j],right[:,j],target[:,j]
        piv=np.flatnonzero(R)
        if len(piv):
            i=piv[0]
            for u in range(Q):
                v=table[T[i]^table[u,L[i]],inv[R[i]]]
                if np.array_equal(T,table[u,L]^table[v,R]):
                    yield j,u,int(v)
        elif np.any(L):
            i=np.flatnonzero(L)[0]
            u=table[T[i],inv[L[i]]]
            if np.array_equal(T,table[u,L]):
                for v in range(Q):
                    yield j,int(u),v
        else:
            require(np.any(T),'a rank-zero incidence has all circles through it')


def search(ms,ws,degree,ring,sc,table,inv,basis):
    n=len(ms);d=degree
    A,H,D,V=basis
    mod=np.asarray([(ms>>(10*j))%Q for j in range(d)],dtype=np.uint16)
    def reduce(p):
        for i in reversed(range(d,len(p))):
            for j in range(d):
                p[i-d+j]^=table[p[i],mod[j]]
        return p[:d]
    def vector(f):
        return reduce(np.array([np.full(n,bits(f[j]),dtype=np.uint16) for j in range(7)]))
    def frob(z):
        for _ in range(10):
            p=np.zeros((2*d-1,n),dtype=np.uint16)
            p[::2]=table.diagonal()[z]
            z=reduce(p)
        return z
    def mul(x,y):
        p=np.zeros((2*d-1,n),dtype=np.uint16)
        for i in range(d):
            for j in range(d):
                p[i+j]^=table[x[i],y[j]]
        return reduce(p)
    a,h,v=map(vector,(A,H,V))
    rows=[]
    cache={}
    def record(j,params,J):
        key=tuple(params)
        if key not in cache:
            cache[key]=[(packed(p),e) for p,e in J.factor()[1]]
        original=cache[key]
        mask=int(ms[j])
        require(any(m==mask for m,e in original),'missing proposed compact factor')
        rows.append([mask,int(ws[j]),params,original])
    for j,b,c in solve(a,h,v,table,inv):
        if c!=table[b,b]:
            record(j,[1,0,int(table[b,b]),c],A+sc[b]*H+sc[c]*V)
    # A real circle through infinity is H+cV.
    pivot=np.argmax(v!=0,axis=0)
    idx=np.arange(n)
    c=table[h[pivot,idx],inv[v[pivot,idx]]]
    require(np.all(np.any(v,axis=0)|np.any(h,axis=0)),'common zero of H and V')
    for j in np.flatnonzero(np.any(v,axis=0)&np.all(h==table[c,v],axis=0)):
        record(j,[0,0,1,int(c[j])],H+sc[c[j]]*V)
    if degree==3:
        return rows
    # A nonreal coefficient is detected without a quartic factorization over the quadratic extension.
    require(np.all(np.any(h,axis=0)),'nonreal denominator vanishes')
    hq=frob(h)
    def delta(z):
        return mul(frob(z),h)^mul(z,hq)
    lhs=delta(a)
    lhs1=delta(vector(D))^mul(h,hq)
    rhs=delta(v)
    def add_nonreal(j,lead,tau,c):
        if tau==0:
            return
        P=unpack(int(ms[j]),ring,sc)
        N=sc[lead]*A+sc[tau]*D+sc[c]*V
        z=N*H.inverse_mod(P)%P
        rho=z*(z+sc[tau])%P
        require(z.pow_mod(Q,P)+z==sc[tau] and rho.degree()<=0,'incorrect nonreal coefficient')
        if rho[0]!=sc[lead]*sc[c]:
            record(j,[lead,tau,bits(rho[0]),c],N*N+sc[tau]*N*H+rho[0]*H*H)
    for j,tau,c in solve(lhs,lhs1,rhs,table,inv):
        add_nonreal(j,1,tau,c)
    # When a=0 normalize the trace to one; only the affine slope c is free.
    pivot=np.argmax(rhs!=0,axis=0)
    c=table[lhs1[pivot,idx],inv[rhs[pivot,idx]]]
    for j in np.flatnonzero(np.any(rhs,axis=0)&np.all(lhs1==table[c,rhs],axis=0)):
        add_nonreal(j,0,1,int(c[j]))
    for j in np.flatnonzero(~np.any(rhs,axis=0)&~np.any(lhs1,axis=0)):
        for c0 in range(Q):
            add_nonreal(j,0,1,c0)
    return rows


def run(path,degree):
    _,field,sc,_,_=read_model()
    ring=field.context()
    table,inv,_=base_tables(sc)
    table=table.astype(np.uint16)
    basis=circle_basis(ring,sc)[2:]
    require(sorted(p.degree() for p,e in basis[1].factor()[1] for _ in range(e))==[1,1,2,2],
            'unexpected zero of the nonreal denominator')
    rec=read_data('seroussi-eleven-quartics.json.gz')
    old4={r[0] for r in read_data('seroussi-eleven-circle-logs.json.gz')['rows']}
    direct={int(m,16) for m,*_ in rec['pencil']}
    expected=rec['frontier']['profile'][str(degree)]
    ms=np.empty(expected,dtype=np.uint64); ws=np.empty(expected,dtype=np.int64)
    digest=sha256();i=0
    with path.open('rb') as stream:
        for row in stream:
            digest.update(row)
            m,e=map(int,row.split())
            if m.bit_length()==10*degree+1:
                ms[i]=m;ws[i]=e;i+=1
    require(i==expected and digest.hexdigest()==rec['frontier']['sha256'],'incorrect signed frontier')
    if degree==3:
        keep=(ms%Q)!=(table[((ms>>20)%Q)^1,246]^6)
    else:
        keep=~np.isin(ms,sorted(old4|direct))
    ms,ws=ms[keep],ws[keep]
    rows=[]
    for i in range(0,len(ms),128000):
        rows.extend(search(ms[i:i+128000],ws[i:i+128000],degree,ring,sc,table,inv,basis))
    return sorted(rows)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--terms',type=Path,required=True)
    p.add_argument('--degree',type=int,choices=[3,4],required=True)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    rows=run(args.terms,args.degree)
    args.output.write_text(json.dumps(rows,separators=(',',':'))+'\n')
    print(len(rows),'compact incidences,',len({r[0] for r in rows}),'distinct targets.')
