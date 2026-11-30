"""Find the degree-11 frontier's quartic columns and apply the recovered SCFA vector.

Pass the repaired square's sq.masks. --terms optionally checks the exported
signed support from check_1229_seroussi_eleven_quartics.py. With --cofactor-logs
and --norm-backend, verify the individual exponents and update all three
multipliers in the generator field. Build check_1229_height_two_norm_bank.cpp
with C++17 and -lntl -lgmp for the original-field replay.
"""
import argparse
import gzip
import hashlib
import json
from math import gcd
from pathlib import Path
import struct
import subprocess

from check_1229_seroussi_cubic_fibre_system import read_record
from check_1229_seroussi_eleven_quartics import RECEIPT
from check_1229_height_two_norm_pairs import require
from check_degree_1229 import COFACTOR,GROUP,KNOWN,PRIMES
from check_factor_base import DATA,polynomial
from recover_1229_seroussi_quartic_logs import N, decode_archive


def run(args):
    rec=json.loads(gzip.decompress(RECEIPT.read_bytes()))
    rows=[(int(m,16),weight,i,int(z,16)) for m,weight,i,z in rec['pencil']]
    masks=args.masks.read_bytes()
    require(hashlib.sha256(masks).hexdigest()==read_record(True)['square_sha256']['masks'] and len(masks)==8*N,
            'wrong repaired square columns')
    require(len({i for _,_,i,_ in rows})==len(rows)==10 and
            all(w==1 and struct.unpack_from('<Q',masks,8*i)[0]==m for m,w,i,_ in rows),
            'wrong quartic column or multiplicity')
    if args.terms:
        columns={m for m, in struct.iter_unpack('<Q',masks)}
        digest=hashlib.sha256()
        hits=[]
        with args.terms.open('rb') as stream:
            for line in stream:
                digest.update(line)
                m,e=map(int,line.split())
                if m in columns:
                    hits.append((m,e))
        require(digest.hexdigest()==rec['frontier']['sha256'] and hits==[(m,w) for m,w,_,_ in rows],
                'incorrect signed support or incomplete quartic intersection')
    f=int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'],16)
    field=polynomial(f)
    require(all(all(polynomial(z).pow_mod(GROUP//p,field)!=1 for p in PRIMES) for _,_,_,z in rows),
            'a pencil quartic fails a primary test')
    print('All ten degree-11 frontier columns pass all four known prime-index tests.')
    circles=json.loads(gzip.decompress((DATA/'degree-1229-seroussi-eleven-circle-logs.json.gz').read_bytes()))
    require({r[0] for r in circles['rows']}.isdisjoint(m for m,_,_,_ in rows),
            'pencil increment was already absorbed')
    increment=polynomial(1)
    for _,w,_,z in rows:
        increment=increment*polynomial(z).pow_mod(w,field)%field
    multipliers={}
    for name in ('degree11','degree44','whole'):
        old=circles['multipliers'][name]
        z=polynomial(int(old['coordinate'],16))
        revised=z*(increment if name=='degree11' else increment.xgcd(field)[1])%field
        primary_index=1
        for p in PRIMES:
            if revised.pow_mod(GROUP//p,field)==1:
                primary_index*=p
        multipliers[name]=(revised,int(old['log']),primary_index)
        print(name,'updated known-prime index',primary_index)

    if args.cofactor_logs:
        logs=decode_archive(args.cofactor_logs,b'SCFA',N)
        model,=[r for r in json.loads(gzip.decompress((DATA/'degree-1229-height-two-models.json.gz').read_bytes()))['models']
                if (r['u'],r['v'])==(6,246)]
        anchor,=[int(r['power_basis_hex'],16) for r in json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())['elements']
                 if r['name']=='W0']
        header=[int(model['binary_modulus_hex'],16),f,int(model['constant_generator_hex'],16),
                int(model['certified_generator_hex'],16),anchor,COFACTOR,*PRIMES,len(rows)]
        lines=[header,*[(m,z,logs[i]) for m,_,i,z in rows]]
        subprocess.run([args.norm_backend.resolve()],input='\n'.join(' '.join(map(str,r)) for r in lines)+'\n',
                       text=True,check=True)
        delta=sum(w*logs[i] for m,w,i,z in rows)%COFACTOR
        result={'quartics':{},'multipliers':{}}
        for m,_,i,_ in rows:
            index=gcd(logs[i],COFACTOR)
            result['quartics'][hex(m)]={'log':str(logs[i]),'index':str(index)}
            print(hex(m),'cofactor logarithm',logs[i],'full index',index)
        base=polynomial(anchor).pow_mod(KNOWN,field)
        for name,(z,old_e,primary_index) in multipliers.items():
            e=(old_e+(delta if name=='degree11' else -delta))%COFACTOR
            require(z.pow_mod(KNOWN,field)==base.pow_mod(e,field),'updated logarithm failed')
            index=primary_index*gcd(e,COFACTOR)
            result['multipliers'][name]={'log':str(e),'index':str(index)}
            print(name,'updated cofactor logarithm',e,'full index',index)
        if args.output:
            args.output.write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('masks',type=Path)
    p.add_argument('--terms',type=Path)
    p.add_argument('--cofactor-logs',type=Path)
    p.add_argument('--norm-backend',type=Path)
    p.add_argument('--output',type=Path,help='write the verified individual and aggregate logarithms')
    args=p.parse_args()
    if bool(args.cofactor_logs)!=bool(args.norm_backend):
        p.error('supply --cofactor-logs and --norm-backend together')
    if args.output and not args.cofactor_logs:
        p.error('--output requires the recovered logarithms')
    run(args)
