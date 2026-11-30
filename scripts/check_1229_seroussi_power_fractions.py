"""Verify two bounded-degree relations for the actual (2,6,15) sparse root.

Use the same python-flint environment, line checker and original-field norm
backend as check_1229_seroussi_large_places.py. --expand-first additionally
takes the place-halves binary and multiplies each first-level pencil in BH.
"""
import argparse
from collections import Counter
import gzip
import json
from math import gcd
from pathlib import Path
import struct
import subprocess

from check_1229_height_two import binary_polynomial, bits
from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_place_halves import unpack
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_large_places import Q, check_line, packed, read_model
from check_1229_weight99_fractions import fraction
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial

RECEIPT = DATA/'degree-1229-seroussi-power-fractions.json'


def inputs():
    model,field,sc,targets,_ = read_model()
    ring = field.context()
    sparse = binary_polynomial(int(model['sparse_root_hex']['seroussi'],16),ring)%field
    a,b = fraction(field,targets['three'].pow_mod(1<<540,field),ring)
    rest = ring.one()
    signed = []
    for sign,side in ((1,a),(-1,b)):
        for p,e in side.factor()[1]:
            if p.degree() in (1,7,10):
                continue
            require(e==1,'repeated place in the shift-540 fraction')
            signed.append(sign*p.degree())
            rest = rest*(p if sign==1 else p.inverse_mod(field))%field
    require(sorted(signed)==[-148,-136,-116,-82,-51,-28,-26,-15,22,108,140,156,181],
            'wrong thirteen-place product')
    return model,field,sc,{'sparse':sparse,'thirteen':rest}


def reduce(target,case,field,scalar_rows,logs):
    ring = field.context()
    a,b = fraction(field,target.pow_mod(case['power']<<case['shift'],field),ring)
    degree_rows,lines = [],[]
    degrees = Counter()
    exponent = x_weight = 0
    known = ring.one()
    for sign,side in ((1,a),(-1,b)):
        factors = side.factor()[1]
        degree_rows.append(sorted(p.degree() for p,k in factors for _ in range(k)))
        for p,k in factors:
            d = p.degree()
            if d<=2:
                label = bits(p[0]**2) if d==1 else Q*bits(p[1])+bits(p[0])
                log = logs[scalar_rows[label]]
                if d==1:
                    log = log*pow(2,-1,COFACTOR)%COFACTOR
                e = k*Q**2
                exponent += sign*e*log
                value = p.pow_mod(e,field)
                known = known*(value if sign==1 else value.inverse_mod(field))%field
            elif d<=case['bound']:
                degrees[d] += k
            else:
                second = d//2>case['bound']
                depth = 2 if second else 1
                require(d%2**depth==0 and d//2**depth<=case['bound'],'invalid requested line depth')
                lines.append((p,second))
                degrees[d//2**depth] += k*(Q+2)**depth
                x_weight -= sign*k*((d//2)*Q+(d//4 if second else 0))
    require(max(degrees)==case['bound'],'incorrect final maximum degree')
    x = ring.gen().pow_mod(abs(x_weight),field)
    known = known*(x if x_weight>=0 else x.inverse_mod(field))%field
    exponent = (exponent+x_weight*pow(2,-1,COFACTOR))%COFACTOR
    return degree_rows,lines,sorted(degrees.items()),x_weight,known,exponent


def check_largest_places(parent,field,sc):
    table = DATA/'degree-1229-seroussi-degree-59-places.txt.gz'
    ring = field.context()
    product,compact = ring.one(),None
    masks = set()
    for row in gzip.decompress(table.read_bytes()).splitlines():
        label,number = row.split()
        mask,weight = int(label,16),int(number)
        place = unpack(mask,ring,sc)
        require(mask not in masks and place.degree()==59 and place.is_monic() and
                place.is_irreducible(),'invalid degree-59 place')
        masks.add(mask)
        if weight==Q:
            product = product*place%field
        else:
            require(weight==-Q**2 and compact is None,'incorrect negative place')
            compact = place
    require(len(masks)==Q+2 and compact is not None,'incomplete largest-place table')
    x = ring.gen()
    h = x*x+x+sc[246]
    lhs = (parent*compact%field).pow_mod(Q,field)
    rhs = product*h.pow_mod(59*Q,field)%field
    require((lhs*rhs.inverse_mod(field)%field).degree()==0,'incorrect degree-59 signed product')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lines',type=Path,required=True)
    parser.add_argument('--norm-backend',type=Path,required=True)
    parser.add_argument('--expand-first',type=Path)
    args = parser.parse_args()
    cases = json.loads(RECEIPT.read_text())
    model,field,sc,targets = inputs()
    scalar_rows = {v:i for i,(v,) in enumerate(struct.iter_unpack('<I',labels()))}
    logs = cofactor_exponents(DATA/'degree-1229-height-two-cofactor.h2log')
    common, = [r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if r['q']==Q]
    anchor, = [r for r in json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())['elements']
               if r['name']=='W0']
    binary = polynomial(int(common['modulus_hex'],16))
    base = polynomial(int(anchor['power_basis_hex'],16)).pow_mod(KNOWN,binary)
    previous = json.loads(gzip.decompress((DATA/'degree-1229-seroussi-degree-ten.json.gz').read_bytes()))['septic']
    norm_rows = []
    for case in cases:
        name = case['target']
        sides,lines,profile,x_weight,known,exponent = reduce(targets[name],case,field,scalar_rows,logs)
        require(sides==case['degrees'] and profile==[tuple(r) for r in case['profile']] and
                x_weight==case['x_weight'] and exponent==int(case['exponent']),
                'incorrect fractions, signed powers or remaining profile')
        expanded = set()
        for parent,second in lines:
            check_line(parent,second,case,args,field,sc,expanded)
            if name=='thirteen' and parent.degree()==118:
                check_largest_places(parent,field,sc)
        coord = int(case['coordinate'],16)
        norm_rows.append([packed(known),coord,exponent])
        value = polynomial(coord)
        require(gcd(exponent,COFACTOR)==1 and gcd(case['power']*10,GROUP)==1,'nonunit exponent')
        if name=='thirteen':
            e = case['power']<<case['shift']
            value = value*polynomial(int(previous['whole_coordinate'],16)).pow_mod(e,binary)%binary
            new_log = (exponent+e*int(previous['whole_exponent']))%COFACTOR
            require(new_log==int(case['whole_exponent']) and gcd(new_log,COFACTOR)==1 and
                    value.pow_mod(KNOWN,binary)==base.pow_mod(new_log,binary) and
                    all(not value.pow_mod(GROUP//p,binary).is_one() for p in PRIMES),
                    'updated whole-root multiplier failed original-field powers')
        print(name, sum(count for _,count in profile), 'residual occurrences, maximum degree',case['bound'])
    header = [int(model['binary_modulus_hex'],16),int(common['modulus_hex'],16),
              int(model['constant_generator_hex'],16),int(model['certified_generator_hex'],16),
              int(anchor['power_basis_hex'],16),COFACTOR,*PRIMES,len(norm_rows)]
    data = '\n'.join(' '.join(map(str,row)) for row in [header,*norm_rows])+'\n'
    subprocess.run([args.norm_backend.resolve()],input=data,text=True,check=True)


if __name__=='__main__':
    main()
