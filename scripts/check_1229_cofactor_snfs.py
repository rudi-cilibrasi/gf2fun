"""Check and export a bounded CADO-NFS relation pilot on (2^1229-1)/K.

Default verification tests every prime and both complete homogeneous norm
factorizations. --export DIR writes the ceiling polynomial and its relations
at each degree. To regenerate the sieve, also give --makefb EXE and --las EXE.
The upstream CADO-NFS revision and all sieve settings are in the receipt.
"""
import argparse
from collections import Counter
from functools import cache
import gzip
import json
from math import gcd, prod
from pathlib import Path
import re
import subprocess

from flint import fmpz

from check_degree_1229 import COFACTOR, GROUP, KNOWN, N
from check_factor_base import DATA

ARCHIVE=DATA/'degree-1229-cofactor-snfs.json.gz'


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


@cache
def model(d, high):
    t=(N+d-1)//d if high else N//d
    delta=d*t-N
    lead=1<<max(-delta,0)
    constant=1<<max(delta,0)
    m=1<<t
    require(gcd(d,abs(delta))==1 and lead*m**d-constant==constant*GROUP,'bad binomial resultant')
    return m,lead,constant


def polynomial_file(d,high):
    m,lead,constant=model(d,high)
    return f'n: {COFACTOR}\nskew: 1.0\nc0: {-constant}\nc{d}: {lead}\nY0: {-m}\nY1: 1\n'


@cache
def is_prime(p):
    return bool(fmpz(p).is_prime())


def parse(d,high,line):
    ab,s0,s1=line.split(':')
    a,b=map(int,ab.split(','))
    require(b>0 and gcd(a,b)==1,'nonprimitive lattice point')
    factors=[sorted(int(p,16) for p in side.split(',') if p) for side in (s0,s1)]
    m,lead,constant=model(d,high)
    norms=abs(a-m*b),abs(lead*a**d-constant*b**d)
    require(all(is_prime(p) and p<1<<limit for side,limit in zip(factors,(38,40)) for p in side) and
            tuple(map(prod,factors))==norms,'invalid prime or incomplete norm factorization')
    return a,b,factors


def format_row(a,b,factors):
    return f'{a},{b}:'+':'.join(','.join(format(p,'x') for p in sorted(side)) for side in factors)


def canonical(d,high,line):
    a,b,factors=parse(d,high,line)
    if not high:
        h=gcd(2,b)
        a,b=2*a//h,b//h
        delta=d*((N+d-1)//d)-N
        for side,k in zip(factors,(1,delta) if h==1 else (0,delta-d)):
            if k>=0:
                side.extend([2]*k)
            else:
                for _ in range(-k):
                    side.remove(2)
    result=format_row(a,b,factors)
    parse(d,True,result)
    return result


def singletons(d,rows,bound):
    columns=[]
    for s in rows:
        _,_,factors=parse(d,True,s)
        columns.append({(i,p) for i,side in enumerate(factors) for p,e in Counter(side).items()
                        if p>bound and e%2})
    counts=Counter(p for row in columns for p in row)
    return sum(any(counts[p]==1 for p in row) for row in columns)



def sieve(folder,makefb,las,d,high,r,survey=False):
    label=('survey-' if survey else '')+('ceil' if high else 'floor')+str(d)
    bound=300000 if survey else r['factor_base_bound']
    lpb=(35,35) if survey else (38,40)
    mfb=(105,105) if survey else (110,120)
    poly,fb,out=[folder/f'{label}.{suffix}' for suffix in ('poly','roots.gz','rels')]
    poly.write_text(polynomial_file(d,high))
    subprocess.run([makefb,'-poly',poly,'-lim',str(bound),'-maxbits','10','-t','1',
                    '-side','1','-out',fb],check=True)
    subprocess.run([las,'-poly',poly,'-fb1',fb,'-sqside','0','-q0',str(r['q_start']),
                    '-nq',str(8 if survey else r['special_qs']),'-I','10','-lim0',str(bound),
                    '-lim1',str(bound),'-lpb0',str(lpb[0]),'-lpb1',str(lpb[1]),
                    '-mfb0',str(mfb[0]),'-mfb1',str(mfb[1]),'-lambda0','3.0','-lambda1','3.0','-t','1','-out',out],check=True)
    with out.open() as stream:
        return {canonical(d,high,l.strip()) for l in stream if re.match(r'^-?\d+,',l)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path)
    parser.add_argument('--las',type=Path)
    parser.add_argument('--makefb',type=Path)
    args=parser.parse_args()
    if bool(args.las)!=bool(args.makefb) or (args.las and not args.export):
        parser.error('regeneration needs --las, --makefb and --export together')
    if args.export:
        args.export.mkdir(parents=True,exist_ok=True)
    with gzip.open(ARCHIVE,'rt') as stream:
        data=json.load(stream)
    require(COFACTOR*KNOWN==GROUP==(1<<N)-1 and COFACTOR.bit_length()==943 and len(str(COFACTOR))==284,
            'incorrect cofactor')
    require(data['factor_base_bound']==2000000 and data['q_start']==2**24 and data['special_qs']==96 and
            data['cado_commit']=='692ecb7e62f0f3bdab88ee44cc60b8ded0ea1a1b','incorrect sieve parameters')
    q=data['q_start']
    special=[]
    while len(special)<data['special_qs']:
        q+=1
        if is_prime(q):
            special.append(q)
    require(special[-1]==16778929,'incorrect special-q interval')
    require(data['initial_survey']=={'q_count':8,'factor_base_bound':300000,'lpb':[35,35],
                                    'mfb':[105,105],'lambda':[3,3],'counts':[0]*5},'incorrect initial survey')
    for d in range(4,9):
        if args.las:
            require(not sieve(args.export,args.makefb.resolve(),args.las.resolve(),d,True,data,True),
                    'initial eight-prime survey disagrees')
        block=data['models'][str(d)]
        rows={s:m for m,s in block['rows']}
        require(len(rows)==len(block['rows']),'repeated projective relation')
        require(block['orientations']==([True] if d<7 else [True,False]),'incorrect model coverage')
        coords=set()
        for s,m in rows.items():
            a,b,factors=parse(d,True,s)
            require(s==format_row(a,b,factors) and set(factors[0]).intersection(special) and m in (1,2,3),
                    'unidentified relation or noncanonical factor list')
            coords.add((a,b))
        require(len(coords)==len(rows) and singletons(d,rows,data['factor_base_bound'])==len(rows),
                'unexpected projective duplication or nonempty singleton core')
        if args.export:
            (args.export/f'd{d}.poly').write_text(polynomial_file(d,True))
            (args.export/f'd{d}.rels').write_text(''.join(s+'\n' for s in sorted(rows)))
        allowed=sum(1 if high else 2 for high in block['orientations'])
        require(all(m&~allowed==0 for m in rows.values()),'unused source chart in a relation')
        counts=[]
        for high in block['orientations']:
            mask=1 if high else 2
            source={s for s,m in rows.items() if m&mask}
            counts.append(len(source))
            if args.las:
                require(sieve(args.export,args.makefb.resolve(),args.las.resolve(),d,high,data)==source,
                        f'CADO output disagrees at degree {d}, ceiling={high}')
        require(counts==block['source_counts'] and len(rows)==(0,0,9,78,148)[d-4],
                'incorrect source or canonical counts')
        print(f'Degree {d} has {len(rows)} distinct relations. Source counts {counts}. The singleton core is empty.')


if __name__=='__main__':
    main()
