"""Verify an odd-degree descent from the literal Seroussi degree-44 branch.

Use CPython 3.11 and python-flint. Build check_1229_height_two_place_halves.cpp
and check_1229_height_two_norm_bank.cpp with C++17, -O3 -march=native and -lntl.
Pass their executables as --halver and --norm-backend respectively.
"""
import argparse
from collections import Counter
import gzip
import json
from math import gcd
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, bits, scalar
from check_1229_height_two_norm_pairs import require
from check_1229_height_two_place_halves import absolute_parent, unpack, verify_block
from check_degree_1229 import COFACTOR, PRIMES
from check_factor_base import DATA


def packed(poly):
    return sum(bits(c) << (10*i) for i,c in enumerate(poly))


def first_compact(halver, parent, field, scalars):
    ring = parent.context()
    h = ring.gen()**2 + ring.gen() + scalars[246]
    source = f'44 {absolute_parent(parent)} {packed(parent)}\n'
    run = subprocess.run([halver,'2','128'],input=source,text=True,capture_output=True,check=True)
    entries = run.stdout.splitlines()
    require(entries[0]=='line 44 3 1025 1' and len(entries)==1+3*1026,'unexpected degree-44 pencil')
    products = {1:ring.one(),-1:ring.one()}
    for i in range(1026):
        tag,sign,mask = entries[3*i+1].split()
        sign = int(sign)
        require(tag=='child' and sign==(1 if i<1025 else -1),'incorrect first-level source')
        z = unpack(int(mask),ring,scalars)
        require(z.degree()==22,'incorrect first-level degree')
        products[sign] = products[sign]*z%field
    ratio = (parent*products[-1]%field).pow_mod(1024,field)
    ratio = ratio*(h.pow_mod(22*1024,field)*products[1]%field).inverse_mod(field)%field
    require(ratio.degree()==0,'first-level equation failed in E')
    child = unpack(int(entries[1].split()[2]),ring,scalars)
    require(entries[2]=='line 22 2 1025 1','unexpected first child pencil')
    tag,source,mask = entries[3].split()
    target = unpack(int(mask),ring,scalars)
    require(tag=='block' and int(mask)==2152917158712416916301229759057919 and
            target.is_irreducible(),'incorrect prescribed degree-11 compact')
    verify_block(int(source),target,child,ring,scalars,h)
    return target


def signed_pencil(target, field, scalars):
    ring = target.context()
    x = ring.gen()
    h = x*x + x + scalars[246]
    a = ring([scalars[v] for v in (0,607,440,654,655,201,349,848,199,372,1)])
    b = ring([scalars[v] for v in (1,239,64)])
    require(a.gcd(b).is_one(),'pencil generators have a common factor')
    compact = sum(((a[i]*b+b[i]*a)*scalars[6]**i*h**(10-i) for i in range(11)),ring.zero())
    quotient,remainder = divmod(compact,target)
    factors = quotient.factor()[1]
    require(remainder.is_zero() and sorted(p.degree() for p,e in factors for _ in range(e))==
            [1,2,3,3,10],'incorrect compact cofactor')
    powers = Counter()
    for source in [b, *(a+c*b for c in scalars)]:
        for p,e in source.factor()[1]:
            powers[packed(p)] += e
    require(len(powers)==2961,'incorrect number of distinct source factors')
    for p,e in factors:
        powers[packed(p)] -= 1024*e
    powers[packed(h)] += 10240
    powers = {m:e for m,e in powers.items() if e}
    degrees = Counter((m.bit_length()-1)//10 for m in powers)
    require([degrees[d] for d in range(1,11)]==[1024,462,346,264,207,169,130,124,132,108]
            and len(powers)==2966,'incorrect signed degree profile')
    sides = {1:ring.one(),-1:ring.one()}
    solved = {1:ring.one(),-1:ring.one()}
    circle = []
    for mask,e in powers.items():
        p = unpack(mask,ring,scalars)
        sign = 1 if e>0 else -1
        factor = p.pow_mod(abs(e),field)
        sides[sign] = sides[sign]*factor%field
        if p.degree()==3 and p[0] == (p[2]+scalars[1])*scalars[246]+scalars[6]:
            circle.append(mask)
        elif p.degree()>2:
            continue
        solved[sign] = solved[sign]*factor%field
    require(circle==[0x4c1cf61f] and powers[circle[0]]==1,'incorrect calibrated circle cubic')
    require(target.pow_mod(1024,field)*sides[-1]%field==scalars[64]*sides[1]%field,
            'signed pencil product failed in the original degree-1229 relative field')
    return packed(solved[1]*solved[-1].inverse_mod(field)%field)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--halver',type=Path,required=True)
    parser.add_argument('--norm-backend',type=Path,required=True)
    args = parser.parse_args()
    cert = json.loads((DATA/'degree-1229-height-two-seroussi-complement.json').read_text())
    require(cert['model']==[6,246] and cert['conjugate']==643 and cert['root']=='seroussi',
            'incorrect literal complement')
    base = fq_default_ctx(modulus=binary_polynomial(0x409,fmpz_mod_poly_ctx(2)),var='z')
    ring = fq_default_poly_ctx(base)
    scalars = [scalar(i,base) for i in range(1024)]
    models = json.loads(gzip.decompress((DATA/'degree-1229-height-two-models.json.gz').read_bytes()))['models']
    model, = [r for r in models if (r['u'],r['v'])==(6,246)]
    field = unpack(int(model['relative_modulus_packed_hex'],16),ring,scalars)
    q = 1024
    p, = [unpack(int(m,16),ring,scalars) for d,e,m in cert['factors'] if d==44 and e==1]
    root = binary_polynomial(int(model['sparse_root_hex']['seroussi'],16),ring)%field
    x = ring.gen()
    require((x*(x**(2*q)+x**q+scalars[246])+scalars[6])%field==0 and
            sum((root.pow_mod(i,field) for i in (2,6,15,1229)),ring.one()).is_zero(),
            'incorrect height-two embedding or sparse root')
    require(p.is_irreducible() and (root.pow_mod(1<<643,field)%p).is_zero(),
            'prescribed degree-44 factor missing')
    target = first_compact(args.halver.resolve(),p,field,scalars)
    product = signed_pencil(target,field,scalars)
    common, = [r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if r['q']==q]
    bridge = json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())
    anchor, = [r for r in bridge['elements'] if r['name']=='W0']
    exponent = int('22155375371059239959074542990155959041995519190989306504258151855431919510374814904464134585536357267330159951914690132378951896910233559177219990539100603430501013953791437992899643573049215771162227210528071993803849189545602184054703749084025713923062790092287422834249953998813535')
    coordinate = int('19c2f8defc3ca15e395982392257729d0b6dee79b21ba0ce181d0fd631c65f705bda61ea85bcb0c41a1545ae1eb53e5d3371a26083274fc50941e094702da782960c2ae6b88111ce86d9e6505554dfee406e682b30edb858a63cea9620dad020180a229eccd34782a35d9e0b94dec0ef6602d9d9aea66066bb34f4b160bfcf10cbd2fbaeca2f12790a62d346c74dce20d73e6b4477897abef6cd',16)
    header = [int(model['binary_modulus_hex'],16),int(common['modulus_hex'],16),
              int(model['constant_generator_hex'],16),int(model['certified_generator_hex'],16),
              int(anchor['power_basis_hex'],16),COFACTOR,*PRIMES,1]
    require(gcd(exponent,COFACTOR)==1,'known multiplier loses a cofactor prime')
    subprocess.run([args.norm_backend.resolve()],text=True,check=True,
                   input=' '.join(map(str,[*header,product,coordinate,exponent]))+'\n')
    print('Verified the degree-11 compact equation: 1487 calibrated terms form a primitive multiplier; '
          '1479 other places have degrees 3 through 10.')


if __name__=='__main__':
    main()
