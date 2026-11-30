"""Recover the degree-eleven signed compact transfers in the (6,246) model.

Use the two compiled NTL checkers check_1229_seroussi_{quartic_orders,compact_orders}.cpp,
the verified SCFA column masks and norm coordinates, and the degree-eleven verifier's
signed --export-terms. Optional --census independently enumerates all incidences.
CPython 3.11, python-flint 0.9.0, NumPy and SymPy.
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from math import gcd, prod
from pathlib import Path
import subprocess

import numpy as np

from check_1229_height_two_norm_pairs import model_parameters,require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import K,T,F,bits,element
from check_1229_seroussi_cubic_fibre_system import read_record
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import BASE_LOGS,native_checks,signed_product
from check_1229_seroussi_fifteen_compact_pencils import slope_factors
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import Q,packed as place_mask,read_model
from check_1229_seroussi_quartic_compacts import circle_basis
from check_1229_seroussi_sextic_quartics import Constants,circle,scalar_indices
from check_degree_1229 import COFACTOR,GROUP,KNOWN,PRIMES
from check_factor_base import DATA,polynomial
from period_coordinate import mask_of
from recover_1229_seroussi_quartic_logs import decode_archive

RECEIPT=DATA/'degree-1229-seroussi-eleven-compact-pencils.json.gz'
LOGS=DATA/'degree-1229-seroussi-eleven-compact-logs.bin.gz'


def degree(m):
    return (m.bit_length()-1)//10


def signed_memberships(args,rows,direct):
    expected={m:e for _,terms in rows for m,e in terms}
    expected.update({int(m,16):e for m,e,_,_ in direct})
    found={}
    digest=sha256()
    with args.terms.open('rb') as stream:
        for line in stream:
            digest.update(line)
            m,e=map(int,line.split())
            if m in expected:
                require(m not in found,'duplicate signed term')
                found[m]=e
    old=read_data('seroussi-eleven-quartics.json.gz')
    require(found==expected and digest.hexdigest()==old['frontier']['sha256'],
            'incorrect original signed frontier or membership')
    if args.census:
        from census_1229_seroussi_eleven_compact_pencils import run
        from check_1229_seroussi_real_blocks import base_tables
        all_rows=run(args.terms,3)+run(args.terms,4)
        targets={m:w for m,w,_,_ in all_rows}
        systems={tuple(par):fs for m,w,par,fs in all_rows}
        types=Counter((degree(m),bool(par[1]),bool(par[0])) for m,w,par,fs in all_rows)
        require(types=={(3,False,True):12508,(3,False,False):13,(4,False,True):15,
                        (4,True,True):9492,(4,True,False):14},'incorrect normalized chart counts')
        recovered=[]
        external=Counter()
        for par,fs in systems.items():
            extra=[m for m,e in fs if degree(m)>2 and m not in targets]
            if extra:
                external.update(extra)
            else:
                positives=sorted([m,targets[m]] for m,e in fs if degree(m)>2)
                require(all(e==1 for m,e in fs if degree(m)>2),'unexpected compact multiplicity')
                recovered.append([list(par),positives])
        _,_,sc,_,_=read_model()
        mult,_,_=base_tables(sc)
        removed={m for m,*_ in read_data('seroussi-eleven-circle-logs.json.gz')['rows']}
        removed.update(int(m,16) for m,*_ in direct)
        require(not (removed & external.keys()) and not any(degree(m)==3 and m%Q==
                (int(mult[((m>>20)%Q)^1,246])^6) for m in external),
                'an external quantity is a previously removed scalar or direct column')
        require(len(all_rows)==22042 and len(targets)==22042 and len(systems)==21989 and
                len(external)==14394 and set(external.values())=={1} and sorted(recovered)==rows,
                'incorrect complete pencil incidence census')


def packed(values,width):
    return b''.join(int(z).to_bytes(width,'little') for z in values)


def native(backend,arguments,parameters):
    subprocess.run([backend.resolve(),*arguments],input=' '.join(map(str,parameters))+'\n',text=True,check=True)


def targets(args,rows,direct):
    binary,base=binary_field()
    common,=[z for z in read_data('frobenius-models.json') if z['q']==Q]
    anchor=mask_of(base)
    header=[*model_parameters(common,(6,246)),anchor,*PRIMES]
    masks=sorted({m for _,terms in rows for m,_ in terms})
    p=args.work
    padded=[m<<10 if degree(m)==3 else m for m in masks]
    (p/'padded.masks').write_bytes(packed(padded,8))
    native(args.quartic_backend,['--targets',p/'padded.masks',p/'padded.coords',p/'padded.flags'],header)
    raw=(p/'padded.coords').read_bytes()
    require(len(raw)==160*len(masks),'incorrect native coordinate count')
    inv_x=base.pow_mod(-pow(2,-1,GROUP)%GROUP,binary)
    coords={}
    for i,m in enumerate(masks):
        z=polynomial(int.from_bytes(raw[i*160:(i+1)*160],'little'))
        coords[m]=z*inv_x%binary if degree(m)==3 else z
    target_values=[]
    for _,terms in rows:
        z=polynomial(1)
        for m,_ in terms:
            z=z*coords[m]%binary
        target_values.append(mask_of(z))
    direct_values=[int(s,16) for _,_,_,s in direct]
    require(len(set(target_values+direct_values))==len(rows)+len(direct),'repeated compact or direct target value')
    (p/'targets').write_bytes(packed([anchor,*target_values],160))
    (p/'all.targets').write_bytes(packed([anchor,*target_values,*direct_values],160))
    return target_values


def compacts(args,rows):
    raw=args.masks.read_bytes()
    require(sha256(raw).hexdigest()==read_record(True)['square_sha256']['masks'],'incorrect ordered quartic masks')
    masks=np.frombuffer(raw,dtype='<u8')
    theta=element(5941)
    emb=[sum((theta**i for i in range(10) if j>>i&1),F.zero()) for j in range(Q)]
    real=np.array([bits(z) for z in emb],dtype=np.int32)
    restrict=np.full(Q**2,-1,dtype=np.int32)
    restrict[real]=np.arange(Q)
    const=Constants()
    scalar_id=scalar_indices(const,restrict)
    first,second,columns=slope_factors(const,real,restrict,scalar_id,masks)
    logs=cofactor_exponents(BASE_LOGS)
    _,g,A,H,D,V=circle_basis(K,emb)
    g_roots=g.roots()
    require(sum(e for z,e in g_roots)==g.degree(),'source member at infinity does not split')
    infinity=sum(e*logs[scalar_id[bits(z)]] for z,e in g_roots)
    pointers=[0]
    groups=[]
    offsets=[]
    values_b={}
    for (a,tau,rho,c),terms in rows:
        if (tau,rho) not in values_b:
            poly=T*T+emb[tau]*T+emb[rho]
            values_b[tau,rho]=min((z for z,_ in poly.roots()),key=bits)
        b=values_b[tau,rho]
        require(b+b.frobenius(10)==emb[tau] and b*b.frobenius(10)==emb[rho],
                'invalid normalized circle coefficient')
        J=emb[a]*A+b*H+emb[tau]*D+emb[c]*V
        P=K.one()
        for m,_ in terms:
            ph=K([emb[(m>>(10*j))%Q] for j in range(degree(m)+1)])
            P*=ph
        if tau:
            factor=J.gcd(P).monic()
            require(len(terms)==1 and factor.degree()==2 and factor*K([z.frobenius(10) for z in factor])==P,
                    'incorrect compact norm of a relative quadratic')
            scale=1
        else:
            factor=P
            scale=2
        rem,r=divmod(J,factor)
        roots=rem.roots()
        require(r.is_zero() and sum(e for z,e in roots)==rem.degree(),'non-split compact remainder')
        pts=circle(const,real,bits(emb[a]),bits(b),bits(emb[c]))
        ids=np.concatenate((first[pts],second[pts]))
        offset=(sum(logs[i] for i in ids[ids>=0])+(infinity if a==0 else 0)-2-
                Q*sum(e*logs[scalar_id[bits(z)]] for z,e in roots))
        cols,cnt=np.unique(columns[pts][columns[pts]>=0],return_counts=True)
        require(np.all(cnt==scale),'incorrect source multiplicities')
        groups.append(cols.astype('<u4'))
        pointers.append(pointers[-1]+len(cols))
        offsets.append(offset*pow(scale,-1,COFACTOR)%COFACTOR)
    columns=np.concatenate(groups)
    require((len(columns),len(np.unique(columns)))==(2347952,262122),'incorrect source column counts')
    path=args.work
    np.asarray(pointers,dtype='<u4').tofile(path/'ptr')
    columns.tofile(path/'col')
    (path/'offset.logs').write_bytes(packed([1,*offsets],118))
    print(f'{len(rows):,} compacts use {len(columns):,} incidences on {len(np.unique(columns)):,} different SCFA columns.',flush=True)
    return groups,offsets


def prepare(args,rows,direct):
    signed_memberships(args,rows,direct)
    require(sha256(args.coordinates.read_bytes()).hexdigest()=='61c03737e2f888bf8ac897e5d4a5c876f1fb147fcce74df8bd19ed720eefeabe',
            'incorrect original-field quartic bank')
    targets(args,rows,direct)
    compacts(args,rows)
    p=args.work
    field,base=binary_field()
    native(args.order_backend,['equations',p/'targets',args.coordinates,p/'ptr',p/'col',
           p/'offset.coords',p/'offset.flags',p/'offset.logs'],[mask_of(field),KNOWN,*PRIMES])
    receipt=read_data('seroussi-eleven-compact-pencils.json.gz')
    require(sha256((p/'offset.logs').read_bytes()).hexdigest()==receipt['offset_sha256'] and
            sha256((p/'offset.coords').read_bytes()).hexdigest()==receipt['offset_coordinates_sha256'],
            'original scalar coordinates or logarithms changed')
    print('All scalar offsets passed the original-field projected-power tests.',flush=True)


def result(args,rows,direct):
    p=args.work
    binary,base=binary_field()
    if args.published_logs:
        raw=gzip.decompress(LOGS.read_bytes())
        require(len(raw)==118*(len(rows)+len(direct)),'incorrect archived logarithm count')
        exponents=[int.from_bytes(raw[i:i+118],'little') for i in range(0,len(raw),118)]
    else:
        nums=decode_archive(args.cofactor_logs,b'SCFA',262144)
        ptr=np.fromfile(p/'ptr',dtype='<u4')
        col=np.fromfile(p/'col',dtype='<u4')
        rr=(p/'offset.logs').read_bytes()
        require(len(ptr)==len(rows)+1 and len(rr)==len(ptr)*118 and len(col)==ptr[-1],'invalid source arrays')
        exponents=[]
        for i in range(len(rows)):
            offset=int.from_bytes(rr[118*(1+i):118*(2+i)],'little')
            exponents.append((offset+sum(nums[j] for j in col[ptr[i]:ptr[i+1]]))*pow(Q,-1,COFACTOR)%COFACTOR)
        exponents.extend(nums[j] for _,_,j,_ in direct)
        raw=packed(exponents,118)
    require(len(set(exponents))==len(exponents),'duplicate projected target logarithms')
    (p/'all.logs').write_bytes(packed([1],118)+raw)
    native(args.order_backend,['powers',p/'all.targets',p/'all.flags',p/'all.logs'],[mask_of(binary),KNOWN,*PRIMES])
    flags=(p/'all.flags').read_bytes()[1:]
    indices=[gcd(e,COFACTOR)*prod(t for i,t in enumerate(PRIMES) if flag>>i&1) for e,flag in zip(exponents,flags,strict=True)]
    coord=(p/'all.targets').read_bytes()[160:]
    require(len(coord)==160*len(exponents),'invalid target coordinates')
    weights=[terms[-1][1] for _,terms in rows]+[w for _,w,_,_ in direct]
    groups={}
    for i,w in enumerate(weights):
        z=polynomial(int.from_bytes(coord[160*i:160*(i+1)],'little'))
        groups[w]=groups.get(w,polynomial(1))*z%binary
    delta=polynomial(1)
    for w,z in groups.items():
        delta=delta*z.pow_mod(w%GROUP,binary)%binary
    de=sum(w*e for w,e in zip(weights,exponents,strict=True))%COFACTOR
    baseline=read_data('seroussi-eleven-circle-logs.json.gz')['multipliers']
    multipliers={}
    for name,sign in [('increment',1),('degree11',1),('degree44',-1),('whole',-1)]:
        old=baseline[name]
        z=polynomial(1) if name=='increment' else polynomial(int(old['coordinate'],16))
        e=0 if name=='increment' else int(old['log'])
        z=z*delta.pow_mod(sign%GROUP,binary)%binary
        e=(e+sign*de)%COFACTOR
        index=gcd(e,COFACTOR)*prod(p for p in PRIMES if z.pow_mod(GROUP//p,binary)==1)
        require(z.pow_mod(KNOWN,binary)==base.pow_mod(KNOWN*e,binary),'incorrect signed multiplier')
        multipliers[name]={'coordinate':hex(mask_of(z)),'log':str(e),'index':str(index)}
    if args.aggregate_backend:
        model,ext,sc,_,_=read_model()
        signed={m:terms[-1][1] for _,terms in rows for m,_ in terms}
        signed.update({int(m,16):w for m,w,_,_ in direct})
        quantity=signed_product(signed,ext,sc)
        native_checks(args.aggregate_backend,model,{place_mask(quantity):(mask_of(delta),de)})
    counts={}
    for typ,ids in [('singles',[i for i,(_,terms) in enumerate(rows) if len(terms)==1]),
                    ('pairs',[i for i,(_,terms) in enumerate(rows) if len(terms)==2]),
                    ('direct',range(len(rows),len(exponents)))]:
        counts[typ]={str(k):v for k,v in sorted(Counter(indices[i] for i in ids).items())}
    print('Full-order profile:',counts,'; signed multiplier indices:',{n:z['index'] for n,z in multipliers.items()},flush=True)
    report={'indices':counts,'logs_sha256':sha256(raw).hexdigest(),'coordinates_sha256':sha256(coord).hexdigest(),
            'multipliers':multipliers,'exceptions':[[i,str(idx)] for i,idx in enumerate(indices) if idx!=1]}
    if args.output:
        args.output.write_text(json.dumps(report,separators=(',',':'))+'\n')
    if args.export:
        args.export.write_bytes(gzip.compress(raw,mtime=0))
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ['quartic-backend','order-backend','work']:
        parser.add_argument('--'+name,type=Path,required=True)
    for name in ['terms','masks','coordinates','aggregate-backend']:
        parser.add_argument('--'+name,type=Path)
    parser.add_argument('--census',action='store_true')
    source=parser.add_mutually_exclusive_group()
    source.add_argument('--cofactor-logs',type=Path)
    source.add_argument('--published-logs',action='store_true',
                        help='check all published numerical exponents in the original field without the SCFA table')
    parser.add_argument('--output',type=Path)
    parser.add_argument('--export',type=Path)
    args=parser.parse_args()
    args.work.mkdir(parents=True,exist_ok=True)
    receipt=json.loads(gzip.decompress(RECEIPT.read_bytes()))
    rows=receipt['rows']
    direct=read_data('seroussi-eleven-quartics.json.gz')['pencil']
    require(len(rows)==8771 and len(direct)==10,'incorrect number of compacts or direct columns')
    seen={m for _,terms in rows for m,e in terms}
    single=Counter(degree(terms[0][0]) for _,terms in rows if len(terms)==1)
    pair=Counter(tuple(e for m,e in terms) for _,terms in rows if len(terms)==2)
    require(len(seen)==8824 and single=={3:8317,4:401} and
            pair=={(1,1):47,(1,-1024):3,(1,2):2,(2,1):1},'incorrect signed absorption profile')
    if args.published_logs:
        if args.terms:
            signed_memberships(args,rows,direct)
        else:
            require(not args.census,'--census requires the signed --terms')
        targets(args,rows,direct)
    else:
        require(args.terms and args.masks and args.coordinates,
                'the full reconstruction requires --terms, --masks and --coordinates')
        prepare(args,rows,direct)
    if args.cofactor_logs or args.published_logs:
        actual=result(args,rows,direct)
        if 'result' in receipt:
            require(actual==receipt['result'],'recovered numerical receipt differs')
