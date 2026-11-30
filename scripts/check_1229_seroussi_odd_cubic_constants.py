"""Verify the degree-15 and degree-51 places in the shift-540 Seroussi relation.

Use CPython 3.11, python-flint 0.9.0 and NumPy. Build both tracked NTL sources
check_1229_height_two_place_halves.cpp and check_1229_seroussi_large_place_lines.cpp
with C++17, -O3, -lntl and -lgmp. Supply the executables as --halver and --lines.
--export DIR writes the first two signed supports and the degree-five support.
--expand-17 also regenerates, combines, and checks all 514053 degree-17 places.
"""
import argparse
from collections import Counter
from hashlib import sha256
import gzip
import json
from math import gcd
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, bits
from check_1229_height_two_norm_pairs import require
from check_1229_height_two_place_halves import absolute_parent
from check_1229_hermitian_descent import product
from check_1229_seroussi_degree_ten import ARCHIVE as PREVIOUS, signed_product
from check_1229_seroussi_large_places import Q, fraction, packed, read_model, unpack
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, irreducible, polynomial

RECEIPT = DATA/'degree-1229-seroussi-odd-cubic-constants.json'


def rows(terms):
    return ''.join(f'{m} {e}\n' for m,e in sorted(terms.items()) if e).encode('ascii')


def first_pencil(rec,parent,field,scalars):
    s = parent.degree()//3
    binary = int(rec['constant_modulus'],16)
    require(binary.bit_length()==10*s+1 and irreducible(polynomial(binary)), 'wrong constant field')
    k = fq_default_ctx(modulus=binary_polynomial(binary,fmpz_mod_poly_ctx(2)),var='v')
    ring = fq_default_poly_ctx(k)
    def element(mask):
        return k([mask>>j & 1 for j in range(mask.bit_length())])
    theta = element(int(rec['subfield_generator'],16))
    require((theta**10+theta**3+1).is_zero(), 'wrong embedding of the base field')
    base = [binary_polynomial(i,ring)(theta) for i in range(Q)]
    restrict = {bits(v):i for i,v in enumerate(base)}
    require(len(restrict)==Q, 'base-field embedding is not injective')
    def decode(key):
        return ring([element(int(v,16)) for v in rec[key]])
    def twist(p):
        return ring([a.frobenius(10) for a in p])
    def norm(p):
        factors = []
        t = p
        for _ in range(s):
            factors.append(t)
            t = twist(t)
        require(t==p,'incorrect constant Frobenius')
        return field.context()([scalars[restrict[bits(c)]] for c in product(factors)])
    a,b,target = map(decode,('a','b','target'))
    require(a.gcd(b).is_one() and max(a.degree(),b.degree())==2 and target.is_irreducible()
            and target.degree()==3 and norm(target)==parent,'wrong source pair or cubic place')
    x = ring.gen()
    h,u = x*x+x+base[246],base[6]
    def pull(p):
        return sum((p[i]*(u**i)*(h**(2-i)) for i in range(3)),ring.zero())
    compact = twist(a)*pull(b)+twist(b)*pull(a)
    quotient,remainder = divmod(compact,target)
    require(remainder.is_zero() and not quotient.is_zero() and
            sorted(p.degree() for p,e in quotient.factor()[1] for _ in range(e))==rec['compact_degrees'],
            'wrong compact quotient')
    if s==5:
        require(b.degree()==2 and b[2].is_one() and b[1].is_zero() and not a[1].is_zero(),
                'wrong square source member')
        v = a(b[0].sqrt())/a[1]**2
        require(sum((v.frobenius(10*i) for i in range(s)),k.zero()).is_zero()
                and int((a[2]*v).trace())==0, 'source does not split by the trace criterion')
    terms = Counter()
    members = [b, *(a+t*b for t in base)]
    source_quadratics = 0
    for weight,polys in ((1,members),(-Q,[quotient])):
        for member in polys:
            for factor,e in member.factor()[1]:
                require(factor.degree()<=2,'oversized relative place')
                if weight==1 and factor.degree()==2:
                    source_quadratics += e
                orbit = norm(factor).factor()[1]
                require(len(orbit)==1,'one coefficient norm has two distinct B-prime factors')
                (prime,multiplicity), = orbit
                terms[packed(prime)] += weight*e*multiplicity
    require(source_quadratics==rec['source_quadratics'],'wrong number of irreducible source quadratics')
    terms = {m:e for m,e in terms.items() if e}
    counts = Counter((m.bit_length()-1)//10 for m in terms)
    require(counts=={int(j):n for j,n in rec['profile'].items()} and
            sha256(rows(terms)).hexdigest()==rec['sha256'],'wrong signed first-level factors')
    x = field.context().gen()
    correction = (x*x+x+scalars[246]).pow_mod(2*s*Q,field)
    require(parent.pow_mod(Q,field)==scalars[rec['scalar']]*correction*signed_product(terms,field,scalars)%field,
            'the complete first-level product fails in the original field')
    return terms


def verify_halvings(terms,rec,parent,field,scalars,args):
    s = parent.degree()//3
    large = {m:e for m,e in terms.items() if (m.bit_length()-1)//10==2*s}
    expected = rec['line_indices']
    require(len(expected)==len(large),'wrong number of second-level places')
    expand = s==5 or getattr(args,"expand_17",False)
    pure = Counter({m:e*(1 if s==5 else Q) for m,e in terms.items() if m not in large})
    for (mask,e),index in zip(sorted(large.items()),expected):
        p = unpack(mask,field.context(),scalars)
        src = f'{2*s} {absolute_parent(p)} {mask}\n'
        if expand:
            out = subprocess.run([args.halver.resolve(),'1','128'],input=src,text=True,
                                 capture_output=True,check=True).stdout.splitlines()
            require((s!=5 or e==-Q) and out[0]==f'line {2*s} {index} 1025 1' and len(out)==1027,'wrong halving')
            for j,line in enumerate(out[1:]):
                tag,sign,leaf = line.split()
                leaf = int(leaf)
                require(tag=='child' and int(sign)==(1 if j<Q+1 else -1)
                        and (leaf.bit_length()-1)//10==s, 'incorrect signed halving leaf')
                pure[leaf] += (-1 if s==5 else e)*(1 if j<Q+1 else -Q)
        else:
            out = subprocess.run([args.lines.resolve()],input=src,text=True,
                                 capture_output=True,check=True).stdout.split()
            require(list(map(int,out))==[2*s,index,Q+1,1,s],'incorrect exact degree-17 subline')
    if s==5:
        pure = {m:e for m,e in pure.items() if e}
        x = field.context().gen()
        h = x*x+x+scalars[246]
        require(len(pure)==3076 and sha256(rows(pure)).hexdigest()==rec['pure_sha256'] and
                parent.pow_mod(Q,field)==scalars[905]*h.pow_mod(5*Q,field)*signed_product(pure,field,scalars)%field,
                'the full all-quintic product fails in the original field')
        if args.export:
            (args.export/'pure-5.tsv').write_bytes(rows(pure))
    else:
        require(Counter(large.values())=={1:499,-Q:1},'wrong signs on degree-34 parents')
        require(2*s*Q+s*sum(large.values())==17*1523,'wrong degree-17 correction')
        if expand:
            pure = {m:e for m,e in pure.items() if e}
            x = field.context().gen()
            h = x*x+x+scalars[246]
            raw = rows(pure)
            require(len(pure)==514053 and sha256(raw).hexdigest()==rec['pure_sha256'] and
                    parent.pow_mod(Q*Q,field)==scalars[883]*h.pow_mod(25891*Q,field)*signed_product(pure,field,scalars)%field,
                    'full degree-17 product failed in the original field')
            if args.export:
                (args.export/'pure-17.tsv').write_bytes(raw)
    return pure


def multiplier():
    prev = json.loads(gzip.decompress(PREVIOUS.read_bytes()))['septic']
    common, = [r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if r['q']==Q]
    field = polynomial(int(common['modulus_hex'],16))
    rows_ = json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())['elements']
    w0, = [r for r in rows_ if r['name']=='W0']
    anchor = polynomial(int(w0['power_basis_hex'],16))
    power = 31011*pow(2,-1,GROUP)%GROUP
    e = (int(prev['whole_exponent'])+power)%COFACTOR
    z = polynomial(int(prev['whole_coordinate'],16))*anchor.pow_mod(power,field)%field
    require(gcd(e,COFACTOR)==1 and z.pow_mod(KNOWN,field)==anchor.pow_mod(KNOWN*e,field)
            and all(not z.pow_mod(GROUP//p,field).is_one() for p in PRIMES),
            'updated whole-root multiplier has incorrect exponent or index')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lines',type=Path,required=True)
    parser.add_argument('--halver',type=Path,required=True)
    parser.add_argument('--export',type=Path)
    parser.add_argument('--expand-17',action='store_true',help='also factor and multiply all degree-17 sublines')
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True,exist_ok=True)
    _,field,scalars,products,_ = read_model()
    a,b = fraction(field,products['three'].pow_mod(1<<540,field),field.context())
    require(a==products['three'].pow_mod(1<<540,field)*b%field and a.gcd(b).is_one(),'incorrect root fraction')
    parents = {p.degree():p for p,e in b.factor()[1] if p.degree() in (15,51) and e==1}
    receipt = json.loads(RECEIPT.read_text())
    require(set(parents)=={15,51} and [r['degree'] for r in receipt]==[15,51],'wrong literal places')
    for rec in receipt:
        d = rec['degree']
        p = parents[d]
        require(packed(p)==int(rec['parent'],16),'incorrect degree-15 or degree-51 denominator factor')
        terms = first_pencil(rec,p,field,scalars)
        verify_halvings(terms,rec,p,field,scalars,args)
        if args.export:
            (args.export/f'first-{d}.tsv').write_bytes(rows(terms))
        print(f'Degree {d}: original product, signed support and all {len(rec["line_indices"])} halvings passed.',flush=True)
    multiplier()
    print('The updated whole-root multiplier is primitive.')


if __name__=='__main__':
    main()
