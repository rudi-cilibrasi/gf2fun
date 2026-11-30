"""Recover 680 degree-fifteen branch logarithms from the full Seroussi pencil.

Use the signed --export-terms from check_1229_seroussi_degree_fifteen_quartics.py,
the cubic-fibre solver's sq.masks and --coordinates output of
check_1229_seroussi_quartic_orders.py. Set --cofactor-logs to a recovered SCFA
archive to verify and export the individual logarithms. --norm-backend is the
NTL binary built from check_1229_height_two_norm_bank.cpp.
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import subprocess

import numpy as np

from check_1229_height_two_norm_pairs import require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import K,T,F,bits,element
from check_1229_seroussi_cubic_fibre_system import read_record
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import BASE_LOGS,native_checks
from check_1229_seroussi_fifteen_fibre_transfers import remaining,binary_field,RECEIPT as FOLDS
from check_1229_seroussi_large_places import Q,read_model
from check_1229_seroussi_quartic_compacts import circle_basis
from check_1229_seroussi_sextic_quartics import Constants,circle,scalar_indices
from check_degree_1229 import COFACTOR,GROUP,KNOWN,PRIMES
from check_factor_base import DATA,polynomial
from recover_1229_seroussi_quartic_logs import decode_archive
from period_coordinate import mask_of

RECEIPT=DATA/'degree-1229-seroussi-fifteen-compact-pencils.json.gz'
PUBLISHED=DATA/'degree-1229-seroussi-fifteen-compact-logs.json.gz'


def slope_factors(const,real,restrict,scalar_id,masks):
    """Factor f+t*g simultaneously for all t, using the quadratic formula in characteristic two."""
    Z=const.elements
    mul=const.multiply
    inv=const.power[(-const.log)%(Q**2-1)]
    c,b,a=[real[u]^mul(Z,real[v]) for u,v in zip((932,1,689),(1,609,205),strict=True)]
    first,second,col=[np.full(len(Z),-1,dtype=np.int32) for _ in range(3)]
    linear=(a==0)
    require(np.all(b[linear]!=0),'degree loss in the numerator and denominator')
    first[linear]=scalar_id[mul(c[linear],inv[b[linear]])]
    repeated=(a!=0)&(b==0)
    sqrt=np.empty_like(Z)
    sqrt[const.square]=Z
    first[repeated]=scalar_id[sqrt[mul(c[repeated],inv[a[repeated]])]]
    second[repeated]=first[repeated]
    regular=np.flatnonzero((a!=0)&(b!=0))
    u=mul(b[regular],inv[a[regular]])
    v=mul(c[regular],inv[a[regular]])
    lifts=np.full(len(Z),-1,dtype=np.int32)
    lifts[const.square^Z]=Z
    z=lifts[mul(v,inv[const.square[u]])]
    split=z>=0
    one=mul(u[split],z[split])
    first[regular[split]]=scalar_id[one]
    second[regular[split]]=scalar_id[one^u[split]]
    u,v=u[~split],v[~split]
    U,V=const.bar[u],const.bar[v]
    quartic=np.full(len(u),1<<40,dtype=np.uint64)
    for j,c in enumerate((mul(v,V),mul(u,V)^mul(v,U),v^V^mul(u,U),u^U)):
        require(np.min(restrict[c])>=0,'coefficient norm outside the base field')
        quartic|=restrict[c].astype(np.uint64)<<(10*j)
    order=np.argsort(masks)
    positions=order[np.searchsorted(masks[order],quartic)]
    require(np.array_equal(masks[positions],quartic) and len(np.unique(positions))==262144,
            'quadratic parameter does not give a pencil column')
    col[regular[~split]]=positions
    return first,second,col


def folded_transfer(path,rows,results,binary,anchor):
    fold=json.loads(gzip.decompress(FOLDS.read_bytes()))
    raw=path.read_bytes()
    require(sha256(raw).hexdigest()==fold['residual_sha256'],'incorrect signed folded frontier')
    coord={r[0]:r[-1] for r in rows}
    weights={}
    for line in raw.splitlines():
        m,e=map(int,line.split())
        if m in coord:
            weights[m]=e
    require(Counter((m.bit_length()-1)//10 for m in weights)=={3:645,4:33},'incorrect folded compact incidences')
    value=polynomial(1)
    groups={}
    for m,e in weights.items():
        groups[e]=groups.get(e,polynomial(1))*polynomial(int(coord[m],16))%binary
    for e,z in groups.items():
        value=value*z.pow_mod(e%GROUP,binary)%binary
    complete=all(results[m] is not None for m in weights)
    out={}
    for name,sign in [('folded_fifteen',1),('folded_whole',-1)]:
        row=fold['multipliers'][name]
        z=polynomial(int(row['coordinate'],16))*(value if sign==1 else value.xgcd(binary)[1])%binary
        failed=[p for p in PRIMES if z.pow_mod(GROUP//p,binary)==1]
        out[name]={'coordinate':hex(mask_of(z)),'failed_known_primes':failed}
        if complete:
            e=(int(row['log'])+sign*sum(weights[m]*int(results[m]) for m in weights))%COFACTOR
            require(z.pow_mod(KNOWN,binary)==anchor.pow_mod(KNOWN*e,binary),'incorrect numerical folded multiplier')
            out[name]['cofactor_log']=str(e)
            out[name]['cofactor_index']=str(gcd(e,COFACTOR))
        print(f'{name} after 678 further substitutions: known prime failures {failed}.')
    return out


def published(args):
    rows=json.loads(gzip.decompress(RECEIPT.read_bytes()))
    receipt=json.loads(gzip.decompress(PUBLISHED.read_bytes()))
    model,*_=read_model()
    values={int(m):int(e) for m,e in receipt['places'].items()}
    require(len(rows)==len(values)==len(set(values.values()))==680 and set(values)=={r[0] for r in rows} and
            all(0<=e<COFACTOR for e in values.values()),'incorrect published signed target set')
    native_checks(args.norm_backend,model,{r[0]:(int(r[-1],16),values[r[0]]) for r in rows})
    if args.folded_terms:
        binary,base=binary_field()
        updated=folded_transfer(args.folded_terms,rows,values,binary,base)
        require(updated==receipt['multipliers'],'incorrect folded numerical multipliers')
    print(f'Original-field powers verified for all 680 published compact logarithms; '
          f'{sum(gcd(e,COFACTOR)==1 for e in values.values())} are primitive.')


def check(args):
    rows=json.loads(gzip.decompress(RECEIPT.read_bytes()))
    model,_,sc,_,_=read_model()
    support=remaining(args.terms,sc)
    binary,anchor=binary_field()
    keys=args.masks.read_bytes()
    require(sha256(keys).hexdigest()==read_record(True)['square_sha256']['masks'],'incorrect ordered column masks')
    masks=np.frombuffer(keys,dtype='<u8')
    coords=args.coordinates.read_bytes()
    require(sha256(coords).hexdigest()=='61c03737e2f888bf8ac897e5d4a5c876f1fb147fcce74df8bd19ed720eefeabe',
            'incorrect original-field column coordinates')
    base=anchor.pow_mod(KNOWN,binary)
    p=PRIMES[0]
    small=anchor.pow_mod(GROUP//p,binary)
    dlog={}
    z=polynomial(1)
    for j in range(p):
        dlog[mask_of(z)]=j
        z=z*small%binary
    require(len(dlog)==p,'incorrect small prime generator')
    const=Constants()
    theta=element(5941)
    embed=[sum((theta**i for i in range(10) if j>>i&1),F.zero()) for j in range(Q)]
    real=np.array([bits(z) for z in embed],dtype=np.int32)
    restrict=np.full(Q**2,-1,dtype=np.int32)
    restrict[real]=np.arange(Q)
    scalar_id=scalar_indices(const,restrict)
    first,second,columns=slope_factors(const,real,restrict,scalar_id,masks)
    scalar_logs=cofactor_exponents(BASE_LOGS)
    _,_,A,H,D,V=circle_basis(K,embed)
    numerical=decode_archive(args.cofactor_logs,b'SCFA',262144) if args.cofactor_logs else None
    primary=gzip.decompress((DATA/'degree-1229-seroussi-cubic-fibre-primary.bin.gz').read_bytes())
    seeds=gzip.decompress((DATA/'degree-1229-seroussi-cubic-fibre-cofactor-quartics.bin.gz').read_bytes())
    known={int.from_bytes(primary[8+164*i:14+164*i],'little'):
           int.from_bytes(seeds[8+118*i:8+118*(i+1)],'little') for i in range(241)}
    known_cols={i:known[int(m)] for i,m in enumerate(masks) if int(m) in known}
    require(len(known_cols)==241,'missing a solved quartic')
    result,prime_rows,union,counts={},[],set(),Counter()
    columns_used={}
    total_columns=0
    for row in rows:
        m,weight=row[:2]
        d=(m.bit_length()-1)//10
        counts[d]+=1
        require(m not in result and support[m]==weight!=0,'duplicate or missing signed target')
        P=K([embed[(m>>(10*j))%Q] for j in range(d+1)])
        if d==3:
            b,c=(embed[i] for i in row[2:4])
            J=A+b*H+c*V
            factor=P
            scale=2
        else:
            tau,rho,c=(embed[i] for i in row[2:5])
            b=min((z for z,_ in (T*T+tau*T+rho).roots()),key=bits)
            J=A+b*H+tau*D+c*V
            factor=P.gcd(J).monic()
            require(factor.degree()==2 and factor*K([z.frobenius(10) for z in factor])==P,
                    'incorrect compact quadratic norm')
            scale=1
        rem,remainder=divmod(J,factor)
        roots=rem.roots()
        require(remainder.is_zero() and sum(e for z,e in roots)==rem.degree(),'compact remainder does not split')
        pts=circle(const,real,1,bits(b),bits(c))
        norm_rows=np.concatenate([a[pts][a[pts]>=0]for a in (first,second)])
        offset=(sum(scalar_logs[i] for i in norm_rows)-2-
                Q*sum(e*scalar_logs[scalar_id[bits(z)]] for z,e in roots))%COFACTOR
        cols,exponents=np.unique(columns[pts][columns[pts]>=0],return_counts=True)
        require(np.all(exponents==scale) and len(pts)==Q+1,'unexpected column multiplicity')
        union.update(map(int,cols))
        columns_used[m]=set(map(int,cols))-known_cols.keys()
        total_columns+=len(cols)
        product=polynomial(1)
        for j in cols:
            z=polynomial(int.from_bytes(coords[160*j:160*j+160],'little'))
            product=product*z%binary
        target=polynomial(int(row[-1],16))
        fixed=target.pow_mod(Q*scale,binary)*product.pow_mod(scale,binary).xgcd(binary)[1]%binary
        require(fixed.pow_mod(KNOWN,binary)==base.pow_mod(offset,binary),'incorrect signed field equation')
        prime_rows.append([m,int(row[-1],16),dlog[mask_of(target.pow_mod(GROUP//p,binary))]])
        if numerical is not None or not columns_used[m]:
            vector=numerical if numerical is not None else known_cols
            exponent=(offset+scale*sum(vector[j] for j in cols))*pow(scale*Q,-1,COFACTOR)%COFACTOR
            require(base.pow_mod(exponent,binary)==target.pow_mod(KNOWN,binary),'incorrect recovered logarithm')
            result[m]=str(exponent)
        else:
            result[m]=None
    common,=[a for a in read_data('frobenius-models.json') if a['q']==Q]
    w0,=[a for a in read_data('height-two-gauss-bridge.json')['elements'] if a['name']=='W0']
    header=[int(model['binary_modulus_hex'],16),int(common['modulus_hex'],16),
            int(model['constant_generator_hex'],16),int(model['certified_generator_hex'],16),
            int(w0['power_basis_hex'],16),p,*PRIMES,len(prime_rows)]
    payload='\n'.join(' '.join(map(str,row))for row in [header,*prime_rows])+'\n'
    subprocess.run([args.norm_backend.resolve()],input=payload,text=True,check=True)
    require(counts=={3:647,4:33} and total_columns==183287 and len(union)==131681,'incorrect verified place or column counts')
    print(f'Checked {len(result)} original norms, {total_columns:,} column incidences on {len(union):,} distinct columns.')
    private=Counter(j for values in columns_used.values() for j in values)
    lone=[m for m,v in columns_used.items() if not v]
    literal=read_data('seroussi-sextic-pencils.json')['cubic']
    require(lone==[int(literal['target_mask'],16)] and result[lone[0]]==read_data('seroussi-cubic-fibre-cofactor-log.json')['cubic'],
            'failed independently recovered numerical literal cubic')
    require(all(any(private[j]==1 for j in v) for v in columns_used.values() if v),'a compact has no private unknown column')
    updated=folded_transfer(args.folded_terms,rows,result,binary,anchor) if args.folded_terms else {}
    if numerical is not None:
        print(f'{sum(gcd(int(e),COFACTOR)==1 for e in result.values())} recovered norms have full multiplicative order.')
    if args.output:
        require(numerical is not None,'--output requires --cofactor-logs')
        args.output.write_text(json.dumps({'places':result,'multipliers':updated},separators=(',',':'))+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--norm-backend',required=True,type=Path)
    for name in ('terms','masks','coordinates'):
        parser.add_argument('--'+name,type=Path)
    parser.add_argument('--published',action='store_true',
                        help='check the numerical archive directly in the original field')
    parser.add_argument('--cofactor-logs',type=Path)
    parser.add_argument('--folded-terms',type=Path,help='signed frontier from the fibre-transfers verifier')
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    if args.published:
        published(args)
    else:
        require(args.terms and args.masks and args.coordinates,'supply --terms, --masks and --coordinates')
        check(args)
