"""Check the P+1 rough-divisor bound for every p|C with p <= 2^73.

The default checks the covering congruences, certificate arithmetic, and
four planted proper factors. --replay recomputes all four stages, including
the split quadratic resultant products. The optional --backend PATH (adjacent
C++ source, compile with -O3 -lgmpxx -lgmp) accelerates the quadratic trace.
Use python-flint 0.9.0 and gmpy2. RAM for one complete quadratic stage is
several GB; the four branches run sequentially by default.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import gcd, prod
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx, fmpz_poly
import gmpy2

from check_degree_1229 import COFACTOR, GROUP, N, PRIMES
from check_factor_base import DATA
from check_1229_small_factor_floor import verify_archive

S=2**22
WHEEL=30030
BLOCKS=22
COUNT=2**17
BINARY=2**24
LIMIT=WHEEL*BLOCKS*(2*COUNT-1)
RECORD=DATA/'degree-1229-universal-pplus.json'


def require(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def initial(m):
    h=pow(22,-1,m)
    return [(6*pow(5,-1,m)%m,0),(11*pow(7,-1,m)%m,0),(7,0),(29*h%m,h)]


def exponent():
    U=2**73+1
    layers=Counter(min(S,int(gmpy2.iroot(U,k)[0])) for k in range(1,U.bit_length()))
    smooth=prod((gmpy2.primorial(t)**k for t,k in layers.items()),start=gmpy2.mpz(1))
    return smooth*prod((1<<j)-1 for j in range(1,N+1))**3


def ladder(z,n,m):
    """Lucas trace V_n(z), where each pair represents a+b sqrt(5)."""
    def mul(x,y):
        return ((x[0]*y[0]+5*x[1]*y[1])%m,(x[0]*y[1]+x[1]*y[0])%m)
    def sub(x,y):
        return ((x[0]-y[0])%m,(x[1]-y[1])%m)
    a,b=(2,0),z
    for digit in bin(n)[2:]:
        t=sub(mul(a,b),z)
        if digit=='1':
            a,b=t,sub(mul(b,b),(2,0))
        else:
            a,b=sub(mul(a,a),(2,0)),t
    return a


def power_trace(z,n,m,backend):
    if z[1]==0:
        return (int(gmpy2.lucasv_mod(z[0],1,n,m)),0)
    if backend:
        data=f'{m} {z[0]} {z[1]} {n:x}\n'
        out=subprocess.run([backend],input=data,text=True,stdout=subprocess.PIPE,check=True)
        return tuple(map(int,out.stdout.split()))
    return tuple(map(int, ladder(tuple(map(gmpy2.mpz,z)),n,gmpy2.mpz(m))))


def traces(z,m,length):
    a,b,c,d=2,0,*z
    x,y=z
    for _ in range(length):
        yield a,b
        a,b,c,d=c,d,(c*x+5*d*y-a)%m,(c*y+d*x-b)%m


def product_tree(polys):
    levels=[polys]
    while len(levels[-1])>1:
        row=levels[-1]
        up=[row[i]*row[i+1] for i in range(0,len(row)-1,2)]
        if len(row)%2:
            up.append(row[-1])
        levels.append(up)
    return levels


def wheel_product(m,z,wheel=WHEEL,blocks=BLOCKS,count=COUNT):
    ring=fmpz_mod_poly_ctx(m)
    half=wheel*blocks
    def norm(x):
        return (x[0]*x[0]-5*x[1]*x[1])%m
    def factor(x):
        return ring([norm(x),-2*x[0],1]) if z[1] else ring([-x[0],1])
    babies=[factor(t) for i,t in enumerate(traces(z,m,half+1)) if gcd(i,wheel)==1]
    F=product_tree(babies)[-1][0]
    giants=list(traces(ladder(z,2*half,m),m,count))
    value=1
    if z[1]==0:
        for v in F.multipoint_evaluate([t[0] for t in giants]):
            value=value*int(v)%m
        return value
    levels=product_tree([factor(x) for x in giants])
    rem=[F%levels[-1][0]]
    for row in reversed(levels[:-1]):
        rem=[rem[i//2]%poly for i,poly in enumerate(row)]
    for t,poly in zip(giants,rem,strict=True):
        b,a=int(poly[0]),int(poly[1])
        value=value*(b*b+2*a*b*t[0]+a*a*norm(t))%m
    return value


def binary_product(z,count,m,backend):
    if backend:
        out=subprocess.run([backend,'binary'],input=f'{m} {z[0]} {z[1]} {count}\n',text=True,
                           stdout=subprocess.PIPE,check=True)
        return int(out.stdout)
    m=gmpy2.mpz(m)
    a,b=map(gmpy2.mpz,z)
    result=1
    if b==0:
        for _ in range(count):
            a=(a*a-2)%m
            result=result*(a-z[0])%m
    else:
        for _ in range(count):
            a,b=(a*a+5*b*b-2)%m,2*a*b%m
            da,db=a-z[0],b-z[1]
            result=result*((da*da-5*db*db)%m)%m
    return int(result)


def controls(backend):
    # Orders 17 and 11 occur in the small wheel's final and penultimate gaps.
    for i,p,e,order,result in [(0,67,4,17,24656),(1,101,6,17,57570),
                               (2,67,4,17,2881),(3,109,10,11,101152)]:
        m=p*1009
        z=initial(m)[i]
        t=power_trace(z,e,m,backend)
        require(tuple(t)==ladder(z,e,m),'incorrect Lucas transport')
        roots=[s for s in range(p) if s*s%p==5] if i==3 else [0]
        require(roots and all((t[0]+s*t[1])%p!=2 and
                              ladder(((t[0]+s*t[1])%p,0),order,p)==(2,0) for s in roots),
                'incorrect planted order')
        got=wheel_product(m,t,6,1,2)
        require(got==result and gcd(got,m)==p,'planted divisor not recovered')
        stop=4 if order==17 else 5
        require(binary_product(t,stop,m,backend)%p==0 and binary_product(t,stop-1,m,backend)%p!=0,
                'first planted inverse-sign collision differs')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',action='store_true')
    parser.add_argument('--backend',type=Path)
    parser.add_argument('--branch',type=int,choices=range(4),help='restrict --replay to one branch')
    parser.add_argument('--secondary-only',action='store_true',help='on replay, check just the binary products from the archived traces')
    parser.add_argument('--full-control',action='store_true',help='recompute the first stage on the full Mersenne number')
    args=parser.parse_args()
    record=json.loads(RECORD.read_text())
    if (args.branch is not None or args.secondary_only) and not args.replay:
        parser.error('branch selection and secondary-only need --replay')
    require(N==1229 and gcd(COFACTOR,2*3*5*7*11)==1,'invalid target')
    x=fmpz_poly([0,1]); phi=1+x+x**2+x**3+x**4
    sigma=x+x**4; a=2+x; b=2+x**4
    require((sigma**2+sigma-1)%phi==0 and (11*(a**2+b**2)-(15+sigma)*a*b)%phi==0,
            'incorrect real cyclotomic trace identity')
    # The earlier nine-window bound gives t<=30 and q>V. Enumerate every
    # potentially admissible q modulo 120, retaining the 2/p condition.
    floor=verify_archive()
    v=(floor-1)//(2*N)
    require(floor==1+2*N*v and v==124724492279140068 and ((1<<73)-1)//(2*N*(v+1))==30,
            'incorrect starting prime-pair bounds')
    cases=set()
    for t in range(1,31):
        for q in range(120):
            p=(1+2*N*t*q)%120
            if gcd(q*p,120)>1 or p%8 not in (1,7):
                continue
            branch=(0 if p%4==3 else 1 if p%3==2 else 2 if p%5 in (2,3) else 3 if p%5==4 else None)
            require(branch is not None,'uncovered small prime class')
            cases.add(branch)
    require(cases==set(range(4)) and LIMIT==173187394380,'incorrect congruence cover or interval')
    controls(args.backend.resolve() if args.backend else None)
    e=exponent()
    require(e.bit_length()==20906167 and sha256(e.to_bytes((e.bit_length()+7)//8,'big')).hexdigest()==record['exponent_sha256'],
            'incorrect stage-one exponent')
    require(record['wheel']=={'modulus':WHEEL,'half_width':WHEEL*BLOCKS,'giants':COUNT,'upper':LIMIT} and
            [row['discriminant_or_field'] for row in record['branches']]==[-1,-3,5,'Q(zeta_5)'],
            'incorrect wheel or branch table')
    full=record['full_mersenne_stage_one_trace']
    require(0<=full<GROUP and full%COFACTOR==record['branches'][0]['trace'][0]
            and gcd(full-2,GROUP)==PRIMES[0]*PRIMES[1],'incorrect full Mersenne gcd')
    for p in PRIMES:
        z=initial(p)[0][0]
        chi=int(gmpy2.legendre(z*z-4,p))
        require(chi in (-1,1) and full%p==ladder((z,0),e%(p-chi),p)[0],
                'full trace differs at a known prime')
    if args.full_control:
        require(power_trace(initial(GROUP)[0],e,GROUP,None)==(full,0),
                'full Mersenne positive control differs')
    for i,(z,row) in enumerate(zip(initial(COFACTOR),record['branches'],strict=True)):
        t=tuple(row['trace']); value=row['wheel_product']
        require(len(t)==2 and all(0<=x<COFACTOR for x in (*t,value)) and
                gcd((t[0]-2)**2-5*t[1]**2,COFACTOR)==gcd(value,COFACTOR)==1,'nonunit receipt')
        require(record['binary_limit']==BINARY and 0<=row['binary_product']<COFACTOR and
                gcd(row['binary_product'],COFACTOR)==1,'incorrect binary order receipt')
        if args.replay and (args.branch is None or args.branch==i):
            backend=args.backend.resolve() if args.backend else None
            if not args.secondary_only:
                got=power_trace(z,e,COFACTOR,backend)
                require(got==t and wheel_product(COFACTOR,t)==value,'stage-one or stage-two residue differs')
            require(binary_product(t,BINARY,COFACTOR,backend)==row['binary_product'],'binary product differs')
            print(f'Branch {i} requested residues verified.',flush=True)
    print('For each cofactor prime p below 2^73, the full divisor of p+1 supported on primes above 2^22 of binary order above 1,229 exceeds 173,187,394,380.')
    print('If this divisor is prime, its signed binary order exceeds 16,777,216. If composite, it exceeds 2^44.')


if __name__=='__main__':
    main()
