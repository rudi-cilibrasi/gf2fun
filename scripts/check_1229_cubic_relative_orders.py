"""Verify relative-order components in the 1,955 irreducible Z^3+Z=beta^3 fibres.

The default reconstitutes every row and bound from the signed sparse census.
Compile the adjacent C++17 program with -O3 -fopenmp -lntl -lgmp, then pass
--backend PATH to redo all power tests in two independent degree-3,687 bases
and recover three small logarithms at each of the eight lightest selected lifts.
Use --basis u or --basis z to restrict the field replay to one basis.
"""
import argparse
import base64
import csv
import gzip
from hashlib import sha256
import io
import json
from math import gcd, prod
import os
from pathlib import Path
import subprocess
import zlib
from collections import Counter

from flint import fmpz

from check_1229_elliptic_norm_divisibility import ARCHIVE, DIGEST
from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_1229_weighted_cubic_fibres import trisection_mask
from check_degree_1229 import GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA

RECEIPT=DATA/'degree-1229-cubic-relative-orders.json'


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def census():
    source=gzip.decompress(SUPPORTS.read_bytes())
    flags=gzip.decompress(ARCHIVE.read_bytes())
    require(sha256(source).hexdigest()==SUPPORT_DIGEST and sha256(flags).hexdigest()==DIGEST,
            'incorrect sparse catalogue or signed classes')
    selected=[]
    for i,row in enumerate(csv.DictReader(io.StringIO(source.decode('ascii')))):
        direct=tuple(int(row[k]) for k in 'abc')
        for j,taps in enumerate((direct,tuple(N-e for e in reversed(direct)))):
            if flags[2*i+j] in (5,6):
                require(int(row['missing_mask'])==0,'sparse root fails a known-prime test')
                selected.append(taps)
    require(len(selected)==len(set(selected))==1955,'incorrect irreducible untranslated inputs')
    return selected


def verify_data(rows, receipt, primes):
    raw=base64.b64decode(receipt['classes_packed_little_2bit'],validate=True)
    require(len(raw)==(len(rows)+3)//4 and raw[-1]<64,'invalid class record size or padding')
    classes=[(raw[i//4]>>(2*(i%4)))&3 for i in range(len(rows))]
    require(Counter(classes)=={0:275,1:844,2:836},'invalid seventh-root histogram')
    expected=[(int(t==0),1,1,t) for t in classes]
    packed=''.join('%d %d %d %d\n'%r for r in expected).encode('ascii')
    require(sha256(packed).hexdigest()==receipt['field_rows_sha256'],'incorrect full field row digest')
    powers=[1]
    for _ in range(N):
        powers.append((powers[-1]<<3)^(powers[-1]<<1))
    weighted=[(int(t==0),trisection_mask(taps,powers).bit_count(),taps) for t,taps in zip(classes,rows,strict=True)]
    light=sorted(sorted(r for r in weighted if r[0]==missing)[:4] for missing in (0,1))
    wanted=[r for block in light for r in block]
    samples=receipt['least_weight_logs']
    require([(r['missing_mask'],r['weight'],tuple(r['r_taps'])) for r in samples]==wanted,
            'incorrect least-weight selection')
    for row in samples:
        values=row['logs']
        require(len(values)==3 and all(0<=k<p for k,p in zip(values,primes,strict=False))
                and (values[0]==0)==bool(row['missing_mask']) and all(values[1:]),'invalid small logarithm')
    return expected,samples


def normalized_choices(rows, receipt, original):
    raw=zlib.decompress(base64.b64decode(receipt['normalized_lift_bytes_zlib_base64'],validate=True))
    require(len(raw)==3*len(rows),'incorrect normalized lift count')
    choices=[tuple(raw[i:i+3]) for i in range(0,len(raw),3)]
    text=''.join('%d %d %d\n'%v for v in choices).encode('ascii')
    require(sha256(text).hexdigest()==receipt['normalized_lift_rows_sha256'],'incorrect lift digest')
    require(Counter(m for m,j,k in choices)=={0:1689,1:266} and
            Counter((j,k) for m,j,k in choices)=={(0,0):1689,(0,1):213,(1,0):45,(2,0):7,(3,0):1},
            'incorrect lift selection or original V classes')
    for (m,j,k), (missing,_,_,_) in zip(choices,original,strict=True):
        require((j!=0)==(missing==m==1) and (k==1)==(j==0 and m==1),
                'choice inconsistent with known seventh-root classes')
    require([t for t,(_,j,_) in zip(rows,choices,strict=True) if j==3]==[(675,691,1226)],
            'incorrect final repair')
    return choices


def replay(backend,mode,rows,primes,jobs):
    payload='\n'.join([str(KNOWN),' '.join(map(str,primes)),*(' '.join(map(str,r)) for r in rows)])+'\n'
    result=subprocess.run([backend,mode],input=payload,text=True,stdout=subprocess.PIPE,check=True,
                          env={**os.environ,'OMP_NUM_THREADS':str(jobs)})
    return [tuple(map(int,s.split())) for s in result.stdout.splitlines()]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend',type=Path)
    parser.add_argument('--basis',choices=('both','u','z'),default='both')
    parser.add_argument('--jobs',type=int,default=8)
    parser.add_argument('--list-common-seven',action='store_true',help='print all 53 common 7-failures with their least repair j')
    args=parser.parse_args()
    if args.jobs<1:
        parser.error('--jobs must be positive')
    r=json.loads(RECEIPT.read_text())
    earlier=json.loads((DATA/'degree-1229-weighted-cubic-fibres.json').read_text())
    primes=earlier['relative_primes']
    q=GROUP+1
    relative=q*q+q+1
    L=prod(primes)
    require(len(set(primes))==7 and primes[:3]==[7,884881,31118281] and all(fmpz(p).is_prime() for p in (*PRIMES,*primes)),
            'incorrect prime lists')
    require(GROUP%KNOWN==relative%L==0 and gcd(GROUP//KNOWN,KNOWN)==gcd(relative//L,L)==gcd(GROUP,relative)==1,
            'incorrect coprime factors')
    B=int(json.loads((DATA/'degree-1229-prime-pair-front.json').read_text())['floor'])
    H=1+6*N*2**(2*earlier['relative_progression']['log_block'])
    require(gcd(earlier['relative_progression']['product'],relative//L)==1 and (B,H)==(306778565127438235945,506737421451265),
            'incorrect cofactor prime floors')
    rows=census()
    expected,samples=verify_data(rows,r,primes)
    choices=normalized_choices(rows,r,expected)
    if args.list_common_seven:
        for taps,(_,j,_) in zip(rows,choices,strict=True):
            if j:
                print(*taps,j)
    bounds=[KNOWN*B,L//7*H,L*H,KNOWN*B*(L//7)*H,KNOWN*B*L*H]
    require([(v**1000).bit_length()-1 for v in bounds]==[354533,386175,388982,740709,743516],
            'incorrect base, relative or lifted order bound')
    if args.backend:
        backend=args.backend.resolve()
        for mode in (('u','z') if args.basis=='both' else (args.basis,)):
            require(replay(backend,mode,rows,primes,args.jobs)==expected,f'{mode.upper()} field replay disagrees')
            if mode=='u':
                require(replay(backend,'lifts',rows,primes,args.jobs)==choices,'incorrect least norm-adjusted lift')
            else:
                selected=[(*taps,j,k) for taps,(_,j,k) in zip(rows,choices,strict=True)]
                require(replay(backend,'normalized',selected,primes,args.jobs)==[(len(rows),)],
                        'incorrect normalized count, norm or order')
            print(f'All 1,955 seven-prime and residual tests agree in the {mode.upper()} basis.',flush=True)
        require(replay(backend,'logs',[r['r_taps'] for r in samples],primes,args.jobs)==[tuple(r['logs']) for r in samples],
                'incorrect numerical logarithms')
        print('Recovered and exponentiated 24 numerical logarithms in the original 3,687-degree fields.')
    print('All 1,955 base roots pass four prime tests. The relative orders contain all seven primes on 1,680 fibres and all except 7 on 275.')
    print('The W and Z orders exceed 2^743.516 on 1,680 supports and 2^740.709 on the other 275.')
    print('Every one of the 1,955 base roots has an explicit normalized lift of order above 2^743.516.')


if __name__=='__main__':
    main()
