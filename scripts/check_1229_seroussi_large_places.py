"""Check bounded-degree signed norm relations for the three large Seroussi places.

Use CPython 3.11 with python-flint. Build check_1229_seroussi_large_place_lines.cpp
and check_1229_height_two_norm_bank.cpp using C++17, -O3 -march=native and -lntl.
Supply the binaries as --lines and --norm-backend. --quick omits the two-round
case. --expand-first HALVER also expands each first line and multiplies all of
its factors in the original relative field, using check_1229_height_two_place_halves.cpp.
"""
import argparse
from collections import Counter
from itertools import combinations
import gzip
import hashlib
import json
from math import gcd
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, bits, scalar
from check_1229_height_two_norm_pairs import require
from check_1229_height_two_place_halves import absolute_parent, unpack
from check_1229_weight99_fractions import fraction
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial

Q = 1024


def packed(poly):
    return sum(bits(c) << (10*i) for i,c in enumerate(poly))


def read_model():
    models = json.loads(gzip.decompress((DATA/'degree-1229-height-two-models.json.gz').read_bytes()))
    model, = [r for r in models['models'] if (r['u'],r['v'])==(6,246)]
    base = fq_default_ctx(modulus=binary_polynomial(0x409,fmpz_mod_poly_ctx(2)),var='z')
    ring = fq_default_poly_ctx(base)
    scalars = [scalar(i,base) for i in range(Q)]
    field = unpack(int(model['relative_modulus_packed_hex'],16),ring,scalars)
    x = ring.gen()
    root = binary_polynomial(int(model['sparse_root_hex']['seroussi'],16),ring)%field
    require((x*(x**(2*Q)+x**Q+scalars[246])+scalars[6])%field==0 and
            sum((root.pow_mod(i,field) for i in (2,6,15,1229)),ring.one()).is_zero(),
            'incorrect original field or Seroussi root')
    literal = json.loads((DATA/'degree-1229-height-two-seroussi-complement.json').read_text())
    places = [unpack(int(mask,16),ring,scalars) for d,k,mask in literal['factors'] if d in (44,430,743) and k==1]
    product = ring.one()
    for place in places:
        require(place.is_irreducible(),'reducible literal place')
        product *= place
    pencils = json.loads((DATA/'degree-1229-height-two-sparse-pencils.json').read_text())
    p643, = [r for r in pencils if (r['u'],r['v'],r['root'],r['j'])==(6,246,'seroussi',643)]
    solved = ring([scalars[v] for v in p643['p']])
    for d,e,mask in literal['factors']:
        if d<=2:
            solved *= unpack(int(mask,16),ring,scalars)**e
    cubic, = [unpack(int(mask,16),ring,scalars) for d,e,mask in literal['factors'] if d==3 and e==1]
    require([p.degree() for p in places]==[44,430,743] and
            root.pow_mod(1<<643,field)==scalars[literal['unit']]*solved*cubic*product%field,
            'wrong literal sparse-root factorization at Frobenius 643')
    return model,field,scalars,{'three':product,'743':places[-1]},solved


def expanded_line(backend,source,parent,field,scalars):
    ring = field.context()
    m = parent.degree()//2
    lines = subprocess.run([backend,'1','128'],input=source,text=True,capture_output=True,check=True).stdout.splitlines()
    require(len(lines)==1027,'incorrect expanded source length')
    sides = {1:ring.one(),-1:ring.one()}
    for i,row in enumerate(lines[1:]):
        tag,sign,mask = row.split()
        sign = int(sign)
        z = unpack(int(mask),ring,scalars)
        require(tag=='child' and sign==(1 if i<1025 else -1) and z.degree()==m,'incorrect child')
        sides[sign] = sides[sign]*z%field
    x = ring.gen()
    h = x*x+x+scalars[246]
    a = (parent*sides[-1]%field).pow_mod(Q,field)
    b = sides[1]*h.pow_mod(Q*m,field)%field
    require((a*b.inverse_mod(field)%field).degree()==0,'expanded signed product failed in E')


def check_line(parent,second,record,args,field,scalars,expanded):
    degree = parent.degree()
    source = f'{degree} {absolute_parent(parent)} {packed(parent)}\n'
    cmd = [args.lines.resolve()]+(['--second'] if second else [])
    out = subprocess.run(cmd,input=source,text=True,capture_output=True,check=True).stdout
    rows = [list(map(int,row.split())) for row in out.splitlines()]
    receipt = record['lines'][str(degree)]
    require(rows[0]==[degree,receipt['first'],1025,1,degree//2] and len(rows)==(1027 if second else 1),
            'incorrect first line or source count')
    if second:
        require(all(r[0]==degree//2 and r[2:]==[1025,1,degree//4] for r in rows[1:]) and
                hashlib.sha256(out.encode()).hexdigest()==receipt['two_rounds_sha256'],
                'incorrect second-level lines')
    mask = packed(parent)
    if args.expand_first and mask not in expanded:
        expanded_line(args.expand_first.resolve(),source,parent,field,scalars)
        expanded.add(mask)


def check():
    ap = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--lines',type=Path,required=True)
    ap.add_argument('--norm-backend',type=Path,required=True)
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--expand-first',type=Path,metavar='HALVER')
    args = ap.parse_args()
    record = json.loads((DATA/'degree-1229-seroussi-large-places.json').read_text())
    model,field,scalars,targets,solved = read_model()
    ring = field.context()
    x = ring.gen()
    cases,rows,expanded,fractions = [],[],set(),{}
    for case in record['reductions']:
        rounds,bound = case['rounds'],case['bound']
        if args.quick and rounds==2:
            continue
        name,j = case['target'],case['frobenius']
        if (name,j) not in fractions:
            value = targets[name].pow_mod(1<<j,field)
            a,b = fraction(field,value,ring)
            require(a==value*b%field,'original-field rational relation failed')
            fractions[name,j] = [z.factor()[1] for z in (a,b)]
        sides = fractions[name,j]
        require([sorted(p.degree() for p,e in fs for _ in range(e)) for fs in sides]==case['degrees'],
                'unexpected rational numerator or denominator')
        known = ring.one()
        profile = Counter()
        x_weight = 0
        for sign,fs in zip((1,-1),sides):
            for p,e in fs:
                d = p.degree()
                weight = sign*e
                if d<=2:
                    factor = p.pow_mod(e*Q**rounds,field)
                    known = known*(factor if sign==1 else factor.inverse_mod(field))%field
                elif d<=bound:
                    profile[d] += e
                else:
                    require(rounds>0 and d%2==0,'unsplit oversized place')
                    second = d//2>bound
                    check_line(p,second,record,args,field,scalars,expanded)
                    x_weight -= weight*(d//2)*Q**(rounds-1)
                    if second:
                        require(rounds==2 and d%4==0 and d//4<=bound,'incorrect second-round degree')
                        # The 1025 source exponents and the compact exponent -1024 sum to one.
                        x_weight -= weight*(d//4)
                        profile[d//4] += 1026**2*e
                    else:
                        profile[d//2] += 1026*e
        require(max(profile)==bound and sum(profile.values())==case['remaining'] and
                x_weight==case['linear_exponent'],'wrong remaining degrees, counts or denominator correction')
        factor = x.pow_mod(abs(x_weight),field)
        known = known*(factor if x_weight>=0 else factor.inverse_mod(field))%field
        exponent = int(case['cofactor_log'])
        require(gcd(exponent,COFACTOR)==1,'numerical cofactor exponent is not a unit')
        rows.extend([packed(known),int(case['binary_coordinate'],16),exponent])
        cases.append((name,j,rounds,bound,sum(profile.values())))
    common, = [r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if r['q']==Q]
    bridge = json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())
    w0, = [r for r in bridge['elements'] if r['name']=='W0']
    binary = polynomial(int(common['modulus_hex'],16))
    anchor = polynomial(int(w0['power_basis_hex'],16)).pow_mod(KNOWN,binary)
    j_log = int(record['solved_log'])
    j_coord = int(record['solved_coordinate'],16)
    require(gcd(j_log,COFACTOR)==1,'the calibrated root factor loses a cofactor prime')
    rows.extend([packed(solved),j_coord,j_log])
    header = [int(model['binary_modulus_hex'],16),int(common['modulus_hex'],16),
              int(model['constant_generator_hex'],16),int(model['certified_generator_hex'],16),
              int(w0['power_basis_hex'],16),COFACTOR,*PRIMES,len(cases)+1]
    subprocess.run([args.norm_backend.resolve()],input=' '.join(map(str,[*header,*rows]))+'\n',text=True,check=True)
    for name,j,rounds,degree,count in cases:
        print(f'{name}, Frobenius {j}, {rounds} rounds: primitive multiplier and {count:,} remaining '
              f'place occurrences of maximum B-degree {degree}.')
    normalized = {'three':[], '743':[]}
    for case in record['reductions']:
        if args.quick and case['rounds']==2:
            continue
        k = case['frobenius']+10*case['rounds']
        multiplier = polynomial(int(case['binary_coordinate'],16))
        log = int(case['cofactor_log'])
        normalized[case['target']].append((multiplier.pow_mod(1<<((-k)%1229),binary),
                                           log*pow(2,-k,COFACTOR)%COFACTOR))
        if case['target']!='three':
            continue
        value = polynomial(j_coord).pow_mod(1<<k,binary)*multiplier%binary
        e = (pow(2,k,COFACTOR)*j_log+log)%COFACTOR
        require(gcd(e,COFACTOR)==1 and anchor.pow_mod(e,binary)==value.pow_mod(KNOWN,binary) and
                all(not value.pow_mod(GROUP//p,binary).is_one() for p in PRIMES),
                'combined sparse-root multiplier failed the cofactor power or an index test')
        print(f'Sparse root exponent 10*2^{643+k}: primitive multiplier, the prescribed cubic '
              f'and {case["remaining"]:,} other place occurrences.')
    for name,terms in normalized.items():
        for (a,e),(b,f) in combinations(terms,2):
            quotient = a*b.xgcd(binary)[1]%binary
            require(gcd(e-f,COFACTOR)==1 and
                    all(not quotient.pow_mod(GROUP//p,binary).is_one() for p in PRIMES),
                    'nonprimitive quotient of normalized complementary products')
        print(f'{name}: every pair of normalized remaining products generates the full group.')
    if not args.quick:
        levels = {r['rounds']:polynomial(int(r['binary_coordinate'],16)) for r in record['reductions']
                  if r['target']=='three' and r['frobenius']==509}
        ratio = levels[1].pow_mod(Q,binary)*levels[2].xgcd(binary)[1]%binary
        w = polynomial(int(w0['power_basis_hex'],16))
        require(ratio.pow_mod(2,binary)*w.pow_mod(46975,binary)%binary==polynomial(1) and
                gcd(46975,GROUP)==1,'incorrect exact power of W0 for the residual quotient')


if __name__=='__main__':
    check()
