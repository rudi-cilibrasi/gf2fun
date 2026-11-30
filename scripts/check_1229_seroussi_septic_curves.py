"""Check smoothness over the algebraic closure for all 131 septic pencil curves.

Pass --singular /path/to/Singular (4.3.2 tested). CPython 3.11 and python-flint
0.9.0 construct the seven linear equations in Plücker coordinates. Each Singular
calculation tests all fifteen pivot charts, including the projective boundary.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
from itertools import combinations
import json
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, bits, scalar
from check_1229_height_two_norm_pairs import require
from check_1229_height_two_place_halves import unpack
from check_factor_base import DATA

PAIRS = list(combinations(range(6),2))
RECEIPT = DATA/'degree-1229-seroussi-eleven-quartics.json.gz'


def chart_equations(columns, pivots):
    r,s = pivots
    other = [i for i in range(6) if i not in pivots]
    a = {i:f'a{j}' for j,i in enumerate(other)}
    b = {i:f'b{j}' for j,i in enumerate(other)}
    a[r],a[s],b[r],b[s] = '1','0','0','1'
    minors = [f'({a[i]}*{b[j]}+{a[j]}*{b[i]})' for i,j in PAIRS]
    equations = []
    for k in range(7):
        terms = [f'c{z[k]}*{minor}' for z,minor in zip(columns,minors) if z[k]]
        equations.append('+'.join(terms) or '0')
    # Earlier pivot charts already cover points outside this echelon stratum.
    # Only the testing ideal is restricted. The Jacobian always uses all eight variables.
    zeros = [v[i] for i in range(r) for v in (a,b)] + [b[i] for i in range(r+1,s)]
    return ','.join(equations), ','.join(zeros) or '0'


def smooth(mask, singular):
    base = fq_default_ctx(modulus=binary_polynomial(0x409,fmpz_mod_poly_ctx(2)),var='z')
    ring = fq_default_poly_ctx(base)
    p = unpack(mask,ring,[scalar(i,base) for i in range(1024)])
    require(p.degree()==7 and p.is_irreducible(),'invalid target septic')
    x = ring.gen()
    h = x*x+x+scalar(246,base)
    y = scalar(6,base)*h.inverse_mod(p)%p
    columns = []
    for i,j in PAIRS:
        v=(y.pow_mod(i,p)*x.pow_mod(j,p)+y.pow_mod(j,p)*x.pow_mod(i,p))%p
        columns.append([bits(v[k]) for k in range(7)])

    # Choose a root of the recorded binary constant-field modulus in Singular.
    source = ["""
ring R=(2^10,u),(a0,a1,a2,a3,b0,b1,b2,b3),dp;
number theta=1;
int exponent;
for(exponent=0;exponent<1023;exponent++){
    if(theta^10+theta^3+1==0){break;}
    theta=theta*u;
}
if(theta^10+theta^3+1!=0){print("field error"); quit;}
proc smoothChart(ideal equations,ideal stratum){
    ideal S=std(equations+stratum);
    if(S[1]==1){return(1);}
    matrix J=jacob(equations);
    ideal W=std(S+minor(J,7,S));
    return(W[1]==1);
}
if(smoothChart(ideal(a0,a1,a2,a3,b0,b1,b2),ideal(0))!=1
   || smoothChart(ideal(a0^2,a1,a2,a3,b0,b1,b2),ideal(0))!=0
   || smoothChart(ideal(a0^2,a1,a2,a3,b0,b1,b2),ideal(a0+1))!=1){
    print("Jacobian control failed"); quit;
}
"""]
    for value in sorted({v for col in columns for v in col if v}):
        coeff = '+'.join(f'theta^{j}' for j in range(10) if value&(1<<j))
        source.append(f'number c{value}={coeff};')
    for pivots in PAIRS:
        equations,zeros = chart_equations(columns,pivots)
        source.append(f'if(smoothChart(ideal({equations}),ideal({zeros}))!=1){{print("singular");quit;}}')
    source.extend(['print("all 15 charts smooth");','quit;'])
    run=subprocess.run([singular,'-q'],input='\n'.join(source)+'\n',text=True,capture_output=True,check=True)
    require('?' not in run.stdout and 'all 15 charts smooth' in run.stdout.splitlines(),
            f'chart calculation for {mask:x} failed: {run.stdout[-1000:]} {run.stderr[-300:]}')
    return mask


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--singular',type=Path,required=True)
    parser.add_argument('--jobs',type=int,default=1)
    args=parser.parse_args()
    require(args.jobs>0,'expected a positive number of workers')
    rows=json.loads(gzip.decompress(RECEIPT.read_bytes()))['real']
    septics={int(row[0],16) for row in rows if int(row[0],16).bit_length()==71}
    require(len(septics)==131,'wrong septic frontier')
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        verified=set(pool.map(lambda m:smooth(m,args.singular.resolve()),sorted(septics)))
    require(verified==septics,'missing chart checks')
    print('Verified all 1,965 pivot charts for the 131 smooth genus-eight septic pencil curves.')


if __name__=='__main__':
    main()
