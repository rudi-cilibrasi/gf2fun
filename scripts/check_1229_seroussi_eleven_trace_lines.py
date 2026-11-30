"""Check trace-line substitutions in the already folded degree-eleven Seroussi frontier.

Pass --terms the output of check_1229_seroussi_eleven_siblings.py --export-terms.
Build the two C++17 NTL backends check_1229_height_two_trace_line_orders.cpp
(with OpenMP) and check_1229_height_two_norm_bank.cpp. Requires NumPy, SymPy
and python-flint 0.9.0. --export-terms writes the lowered signed frontier.
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from math import gcd, prod
import os
from pathlib import Path
import subprocess

import numpy as np
from check_1229_height_two_norm_pairs import model_parameters, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_height_two_trace_line_descent import CubicConstants, LAMBDA, model, MU, Q, T, circle_logs, circle_table
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import BASE_LOGS, native_checks, signed_product
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import packed, read_model, unpack
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial

RECEIPT = DATA/'degree-1229-seroussi-eleven-trace-lines.json.gz'


def trace_edges(f):
    params = f.parameters()
    rows = []
    for side in (0,1):
        a,b,c = f.compact(params,side)
        m,n = f.mul(b,f.inv(a)),f.mul(c,f.inv(a))
        value = f.mul(n,f.inv(f.mul(m,m)))
        split = ~f.trace(value)
        z = f.mul(m[split],f.lift(value[split]))
        rows.append(np.array([f.place(z)|(1<<30), f.place(z^m[split])|(1<<30),
                              params[split], np.full(sum(split),side)]))
    edges = np.concatenate(rows,axis=1)
    require(edges.shape==(4,349646) and len(np.unique(edges[:2]))==699292,'incorrect trace-line partition')
    return edges


def memberships(f, edges, path, recorded, export):
    previous = read_data('seroussi-eleven-siblings.json')
    rows = np.loadtxt(path,dtype='<i8')
    require(sha256(rows.tobytes()).hexdigest()==previous['folded_sha256'] and
            np.all(rows[1:,0]>rows[:-1,0]) and np.all(rows[:,1]),'incorrect signed frontier')
    ends = edges[:2]
    pos = np.searchsorted(rows[:,0],ends)
    weights = np.where(rows[pos,0]==ends,rows[pos,1],0)
    circles = ends%Q == (f.table[((ends>>20)%Q)^1,246]^6)
    single = np.any(circles,axis=0)
    require(single.sum()==691 and not np.any(weights[circles]),'incorrect folded circle absorption')
    result = []
    for j in np.flatnonzero(single & np.any(weights!=0,axis=0)):
        k = int(circles[0,j])
        result.append((int(ends[k,j]),int(ends[1-k,j]),int(edges[2,j]),int(edges[3,j]),int(weights[k,j]),0))
    for j in np.flatnonzero(~single & np.all(weights!=0,axis=0)):
        a,b,param,side = map(int,edges[:,j])
        e,g = map(int,weights[:,j])
        if (abs(e),a)>(abs(g),b):
            a,b,e,g = b,a,g,e
        result.append((a,b,param,side,e,g))
    result.sort()
    require(result==[tuple(r) for r in recorded] and len(result)==478 and
            sum(r[5]==0 for r in result)==16 and sum(r[4]==r[5] for r in result)==416,
            'incorrect trace-line memberships or weights')
    for a,b,param,side,e,g in result:
        rows[np.searchsorted(rows[:,0],a),1] -= e
        if g:
            rows[np.searchsorted(rows[:,0],b),1] -= e
    residual = rows[rows[:,1]!=0]
    require(len(residual)==12575525+9707916 and np.count_nonzero(residual[:,0]<(1<<31))==12575525,
            'incorrect residual degree counts')
    if export:
        np.savetxt(export,residual,fmt='%d')
    return result


def numerical(f, rows, new):
    logs = cofactor_exponents(BASE_LOGS)
    keys, exponents = circle_logs(logs,COFACTOR,model())
    circles = circle_table(f,keys,exponents)
    half = pow(2,-1,COFACTOR)
    invq = pow(Q,-1,COFACTOR)
    def linear(s):
        return int(logs[f.squares[s]])*half % COFACTOR
    chart = int(f.table[LAMBDA^f.table[MU,T],f.reciprocal[1^T]])
    mu = linear(MU)
    def total(param,side):
        source = sum(circles[int(i)]-3*mu for i in f.line(param,side))
        return (source*invq + 3*(linear(chart)-mu) + 3*(linear(LAMBDA)-mu)*(side==0) + 6*mu)%COFACTOR
    values = [(total(param,side)-(0 if g else circles[b^(1<<30)])) % COFACTOR for a,b,param,side,e,g in rows]
    parent = (total(new['param'],new['side']) - circles[int(new['partner'],16)^(1<<30)]) % COFACTOR
    child = ((parent-3*half)*invq - circles[int(new['circle'],16)^(1<<30)]) % COFACTOR
    require(child==int(new['log']), 'incorrect new individual cubic logarithm')
    return values, child


def alternatives(rec, field, sc):
    ring = field.context()
    x = ring.gen()
    h = x*x+x+sc[246]
    fixed = x*h+sc[6]
    new = rec['new']
    def decode(mask):
        return unpack(int(mask,16),ring,sc)
    target = decode(new['mask'])
    sibling = decode(new['circle'])
    parent = decode(new['parent'])
    require(target.is_irreducible() and target==sibling(x+1) and
            sum((parent[i]*sc[6]**i*h**(3-i) for i in range(4)),ring.zero())==parent[0]*sibling*target,
            'incorrect sibling or projected parent')
    first = read_data('seroussi-eleven-quartics.json.gz')['quintics']
    original = {m: (a,b) for m,a,b in first}
    for m, a, d, residual in rec['alternatives']:
        p,A,D,rest = map(decode,(m,a,d,residual))
        require(m in original and p.is_irreducible() and A.gcd(D).is_one() and
                A.degree()==4 and A%target==0 and not (rest%target).is_zero(),
                'incorrect cubic place on an alternative')
        compact = sum(((A[i]*D+D[i]*A)*sc[6]**i*h**(4-i) for i in range(5)),ring.zero())
        require(compact==p*fixed*rest and rest.degree()<=4 and
                compact.pow_mod(Q,field)==h.pow_mod(4*Q,field)*(A.pow_mod(Q,field)*D+D.pow_mod(Q,field)*A)%field,
                'incorrect original-field alternative')
        old_a,old_d = map(decode,original[m])
        ratio = (old_a*old_d.inverse_mod(target))%target
        old_compact = sum(((old_a[i]*old_d+old_d[i]*old_a)*sc[6]**i*h**(4-i)
                          for i in range(5)),ring.zero())
        require(ratio.degree()>0 and not (old_compact%target).is_zero(),'baseline pencil already contains the cubic')
    require(len(rec['alternatives'])==len({r[0] for r in rec['alternatives']})==34,'incorrect alternative count')


def prime_checks(backend, masks, values, source, jobs):
    common, = [r for r in read_data('frobenius-models.json') if r['q']==Q]
    large,theta,period,emb,small,small_period,_ = model_parameters(common,[6,246])
    header = [large,theta,*PRIMES,period,small,small_period,emb,
              *(int(source['sparse_root_hex'][name],16) for name in ('product','seroussi'))]
    rows = []
    for mask,e in zip(masks,values,strict=True):
        degree = (mask.bit_length()-1)//10
        require(degree in (3,6),'invalid place or pair-product degree')
        rows.append((degree,mask^(1<<(10*degree)),0,0,-1,-1,e))
    text = '\n'.join(' '.join(map(str,row)) for row in [header,*rows])+'\n'
    run = subprocess.run([backend.resolve()],input=text,text=True,capture_output=True,check=True,
                         env=dict(os.environ,OMP_NUM_THREADS=str(jobs)))
    output = [list(map(int,line.split())) for line in run.stdout.splitlines()]
    require([r[:4] for r in output]==[list(r[:4]) for r in rows],'incomplete native replay')
    return [gcd(e,COFACTOR)*prod(p for i,p in enumerate(PRIMES) if r[-1]>>i&1)
            for e,r in zip(values,output,strict=True)]


def run(args):
    rec = json.loads(gzip.decompress(RECEIPT.read_bytes()))
    f = CubicConstants()
    edges = trace_edges(f)
    new = rec['new']
    j, = np.flatnonzero(np.any(edges[:2]==int(new['parent'],16),axis=0))
    require(set(edges[:2,j])=={int(new[k],16) for k in ('parent','partner')} and
            tuple(edges[2:,j])==(new['param'],new['side']),'incorrect additional trace-line pair')
    rows = memberships(f,edges,args.terms,rec['rows'],args.export_terms)
    values, new_e = numerical(f,rows,new)
    require(sha256(b''.join(e.to_bytes(118,'little') for e in values)).hexdigest()==rec['exponents_sha256'],
            'incorrect complete exponent column')
    model_data,field,sc,_,_ = read_model()
    alternatives(rec,field,sc)
    terms, masks = {}, []
    for a,b,param,side,e,g in rows:
        terms[a]=e
        if g:
            terms[b]=e
            masks.append(packed(unpack(a,field.context(),sc)*unpack(b,field.context(),sc)))
        else:
            masks.append(a)
    indices = prime_checks(args.orders_backend,[*masks,int(new['mask'],16)],[*values,new_e],model_data,args.jobs)
    require(Counter(indices[:-1])=={int(k):v for k,v in rec['indexes'].items()} and indices[-1]==new['index'],
            'incorrect individual/pair orders')
    common,anchor = binary_field()
    delta_log = sum(r[4]*v for r,v in zip(rows,values,strict=True))%COFACTOR
    delta = polynomial(int(rec['increment']['coordinate'],16))
    require(delta_log==int(rec['increment']['log']),'incorrect numerical increment')
    selected = signed_product(terms,field,sc)
    require(rec['increment']['index']==1 and gcd(delta_log,COFACTOR)==1,'incorrect increment index')
    native_checks(args.norm_backend,model_data,{
        packed(selected):(int(rec['increment']['coordinate'],16),delta_log),
        int(new['mask'],16):(int(new['coordinate'],16),new_e),
    })
    previous = read_data('seroussi-eleven-siblings.json')['multipliers']
    for key,sign in [('degree11',1),('degree44',-1),('whole',-1)]:
        z = polynomial(int(previous[key]['coordinate'],16))*(delta if sign==1 else delta.xgcd(common)[1])%common
        e = (int(previous[key]['log'])+sign*delta_log)%COFACTOR
        expected = rec['multipliers'][key]
        require(expected['index']==1 and e==int(expected['log']) and z==polynomial(int(expected['coordinate'],16)) and gcd(e,COFACTOR)==1 and
                z.pow_mod(KNOWN,common)==anchor.pow_mod(KNOWN*e,common) and
                all(not z.pow_mod(GROUP//p,common).is_one() for p in PRIMES),'incorrect updated multiplier')
    print('Verified 16 individual cubics, 462 trace-line products and the new numerical cubic on 34 alternative pencils.')
    print('The residual consists of 12,575,525 cubics and 9,707,916 quartics. All three updated multipliers are primitive.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--terms',type=Path,required=True)
    parser.add_argument('--orders-backend',type=Path,required=True)
    parser.add_argument('--norm-backend',type=Path,required=True)
    parser.add_argument('--export-terms',type=Path)
    parser.add_argument('--jobs',type=int,default=4)
    run(parser.parse_args())
