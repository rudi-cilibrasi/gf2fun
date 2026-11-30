"""Verify the two degree-ten semilinear pencils through the private Seroussi compacts.

Build the adjacent C++ source with -O3 -march=native -std=c++17 -lntl -lgmp
and pass its executable, followed by the executable built with the same flags
from check_1229_height_two_norm_bank.cpp. Requires NumPy, SymPy and python-flint.
"""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from math import gcd
import struct
from pathlib import Path
import subprocess

from flint import fq_default_ctx, fq_default_poly_ctx
from check_1229_height_two_norm_pairs import labels
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_height_two_place_halves import absolute_parent, require, unpack
from check_1229_seroussi_large_places import Q, bits, packed, read_model
from check_1229_seroussi_degree_ten import BASE_LOGS, native_checks
from check_degree_1229 import COFACTOR
from check_1229_seroussi_septic import signed_product
from check_factor_base import DATA


def input_row(f):
    return f'{f.degree()} {absolute_parent(f)} {packed(f)}\n'


def extend(scalars):
    constants = fq_default_ctx(2,20,var='v')
    ring = fq_default_poly_ctx(constants)
    t = ring.gen()
    z = min((a for a,_ in (t**10+t**3+1).roots()),key=bits)
    embedding = [constants.zero()]
    for i in range(10):
        embedding += [a+z**i for a in embedding]
    inverse = {bits(a):v for a,v in zip(embedding,scalars)}
    return ring,embedding,inverse


def twist(f):
    return f.context()([c**Q for c in f])


def relation(row, parent, field, scalars, extension):
    ring,embed,back = extension
    t = ring.gen()
    base = field.context()
    x = base.gen()
    h = t*t+t+embed[246]
    hb = x*x+x+scalars[246]
    omega,other = [a for a,e in (t*t+embed[row['trace']]*t+embed[row['norm']]).roots()]
    require(omega**Q==other and omega!=other,'incorrect quadratic coefficient extension')

    def decode(digits):
        require(len(digits)==22 and all(0<=k<Q for k in digits),'incorrect coefficient encoding')
        return ring([embed[r]+omega*embed[s] for r,s in zip(digits[:11],digits[11:])])

    a,b = (decode(row[key]) for key in ('a','b'))
    require(a.gcd(b).is_one() and max(a.degree(),b.degree())==10,'incorrect semilinear pencil')
    aq,bq = twist(a),twist(b)
    compact = sum(((a[i]*bq+b[i]*aq)*embed[6]**i*h**(10-i) for i in range(11)),ring.zero())
    powers = Counter()
    def record(f, weight):
        conjugate = twist(f)
        place = f if f==conjugate else f*conjugate
        base_place = base([back[bits(c)] for c in place])
        require(base_place.is_irreducible(),'coefficient norm has unexpected factorization')
        powers[packed(base_place)] += weight*(2 if f==conjugate else 1)
        return base_place

    residual_degrees = []
    target_weight = 0
    for f,e in compact.factor()[1]:
        lifted = record(f,-Q*e)
        if lifted==parent:
            target_weight += e
        else:
            residual_degrees.extend([f.degree()]*e)
    require(target_weight==1 and sorted(residual_degrees)==row['compact'] and max(residual_degrees)<=10,
            'incorrect compact division')
    for member in [b,*(a+c*b for c in embed)]:
        for f,e in member.factor()[1]:
            record(f,e)
    for f,e in hb.factor()[1]:
        powers[packed(f)] += 20*Q*e
    require(powers.pop(packed(parent))==-Q,'unexpected source occurrence of the target')
    powers = {m:v for m,v in powers.items() if v}
    groups = defaultdict(list)
    for mask,v in powers.items():
        groups[v].append(unpack(mask,base,scalars))
    scalar = parent.pow_mod(Q,field)*signed_product(groups,field).inverse_mod(field)%field
    require(scalar.degree()==0 and not scalar.is_zero(),'signed product fails in the original field')
    return powers,bits(scalar[0])


def check_block(parent, block, compact, scalars, h):
    # S(X,Y) is the coefficient norm of L(X,Y); it has bidegree at most (m,m).
    base = h.context()
    m = parent.degree()//2
    q1 = m+1
    columns = [base([scalars[(block>>(10*(i*q1+j)))&1023] for i in range(q1)]) for j in range(q1)]
    require(block>0 and block.bit_length()<=10*q1*q1,'incorrect source block')
    image = sum((col*scalars[6]**j*h**(m-j) for j,col in enumerate(columns)),base.zero())
    require(image.monic()==parent*compact and compact.degree()==m,'invalid halved compact')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend',type=Path)
    parser.add_argument('norm_backend',type=Path)
    args = parser.parse_args()
    backend = args.backend.resolve()
    model,field,scalars,_,_ = read_model()
    ring = field.context()
    literal = json.loads((DATA/'degree-1229-height-two-seroussi-complement.json').read_text())
    parent, = [unpack(int(z,16),ring,scalars) for d,e,z in literal['factors'] if (d,e)==(44,1)]
    output = subprocess.run([backend,'parents'],input=input_row(parent),text=True,check=True,capture_output=True)
    masks = list(map(int,output.stdout.split()))
    data = json.loads((DATA/'degree-1229-seroussi-private-compacts.json').read_text())
    require(masks==[int(r['target'],16) for r in data],'incorrect private compacts')
    extension = extend(scalars)
    logs = cofactor_exponents(BASE_LOGS)
    scalar_index = {v:i for i,(v,) in enumerate(struct.iter_unpack('<I',labels()))}
    offsets = {}
    for row,mask in zip(data,masks):
        private = unpack(mask,ring,scalars)
        powers,scalar = relation(row,private,field,scalars,extension)
        stream = ''.join(f'{m} {e}\n' for m,e in sorted(powers.items()))
        require(sha256(stream.encode()).hexdigest()==row['signed_sha256'] and scalar==row['scalar'],
                'signed first-level receipt mismatch')
        terms = {m:unpack(m,ring,scalars) for m in sorted(powers)}
        high = {m:f for m,f in terms.items() if f.degree()>=10}
        require(all(f.degree()%2==0 and f.degree()<=20 for f in high.values()),'unexpected high child')
        print('First level',dict(sorted(Counter(f.degree() for f in terms.values()).items())),flush=True)
        source = ''.join(input_row(f) for f in high.values())
        result = subprocess.run([backend,'halve'],input=source,text=True,capture_output=True,check=True)
        lines = result.stdout.splitlines()
        require(len(lines)==len(high),'missing second-level rows')
        h = ring.gen()**2+ring.gen()+scalars[246]
        nested_count = 0
        for (m,f),line in zip(high.items(),lines):
            nested,p,index,block,compact = map(int,line.split())
            require(nested==(1026 if f.degree()==20 else 0),'missing nested degree-ten elimination')
            nested_count += nested
            require(p==m and 1<=index<=128,'unexpected pencil')
            check_block(f,block,unpack(compact,ring,scalars),scalars,h)
        require(nested_count==97470,'incorrect number of nested eliminations')
        print(f'{len(high)} first halvings and {nested_count} nested halvings; maximum final degree nine.',flush=True)

        # Every linear pencil contributes h^(q*m) for a parent of degree 2*m.
        # In a halved twenty the 1025 sources have weight +1 and its compact -q.
        a = sum((f.degree()//2)*powers[m] for m,f in high.items())
        b = sum(powers[m] for m,f in high.items() if f.degree()==20)
        h_exponent = Q*Q*a+5*Q*b
        require(h_exponent==row['h_exponent'],'incorrect signed denominator correction')
        groups = defaultdict(list)
        e = 0
        for m,f in terms.items():
            if f.degree()==2:
                groups[powers[m]*Q*Q].append(f)
                e += powers[m]*logs[scalar_index[m%(Q*Q)]]
        groups[h_exponent].append(h)
        selected = signed_product(groups,field)
        # w(h)^q = w(x)^(-1) and w(x)^2 = W0.
        e = (e*Q*Q-(Q*a+5*b)*pow(2,-1,COFACTOR))%COFACTOR
        require(e==int(row['cofactor']) and gcd(e,COFACTOR)==1 and not row['failed'],
                'incorrect primitive multiplier exponent')
        offsets[packed(selected)] = int(row['coordinate'],16),e
    require(len(offsets)==2,'expected two numerical multipliers')
    native_checks(args.norm_backend,model,offsets)


if __name__=='__main__':
    main()
