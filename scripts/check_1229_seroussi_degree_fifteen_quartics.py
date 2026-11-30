"""Reduce every quintic in the literal degree-15 Seroussi denominator to degrees at most four.

Pass --halver the NTL binary from check_1229_height_two_place_halves.cpp and
--norm-backend the one from check_1229_height_two_norm_bank.cpp. Both compile
with C++17, -O3, -lntl and -lgmp. Compile factor_1229_seroussi_quintic_pencils.cpp
with C++17 and -O3 and pass it as --factors. CPython 3.11, python-flint 0.9.0 and
NumPy verify the recombined product. --export-terms PATH saves the complete signed terms.
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import struct
import subprocess
import numpy as np

from check_1229_height_two import bits
from check_1229_height_two_norm_pairs import labels,require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_degree_ten import ARCHIVE as PREVIOUS, BASE_LOGS, native_checks, signed_product
from check_1229_seroussi_degree_ten import F, T, Constants, bits as kbits, element, numeric_quartics, scalar_indices
from check_1229_seroussi_large_places import Q, fraction, packed, read_model, unpack
from check_1229_seroussi_odd_cubic_constants import RECEIPT as PARENTS, first_pencil, verify_halvings
from check_degree_1229 import COFACTOR,GROUP,KNOWN,PRIMES
from check_factor_base import DATA,polynomial

RECEIPT = DATA/'degree-1229-seroussi-degree-fifteen-quartics.json.gz'
CIRCLES = DATA/'degree-1229-seroussi-degree-fifteen-circle-logs.json.gz'


def calibrated_terms(terms,sc,logs,index):
    """Recover logarithms of scalar norms and of the recorded real-circle cubic family."""
    from check_1229_seroussi_real_blocks import base_tables
    table,inv,_ = base_tables(sc)
    expected_constant = [int(table[a,246]) ^ 6 for a in range(Q)]
    half = pow(2,-1,COFACTOR)
    scale = pow(2*Q,-1,COFACTOR)
    exponent = 0
    known,rest = {},{}
    for m,e in terms.items():
        d = (m.bit_length()-1)//10
        constant = m%Q
        if d==1:
            value = logs[index[int(table[constant,constant])]]*half
        elif d==2:
            value = logs[index[m%(Q*Q)]]
        elif d==3 and constant==expected_constant[((m>>20)%Q)^1]:
            # Normalize the real circle to Norm(t)+s*Trace(t)=k,
            # or to Trace(t)=c for the projective chart with slope at infinity.
            c = ((m>>20)%Q)^1
            b = int(table[((m>>10)%Q)^246^c,inv[6]])
            if b:
                slope,intercept = int(inv[b]),int(table[c,inv[b]])
                labels = [(tr,intercept^int(table[slope,tr])) for tr in range(Q)]
            else:
                labels = [(c,norm) for norm in range(Q)]
            total = sum((1+int(tr!=0))*logs[index[Q*tr+norm]] for tr,norm in labels if Q*tr+norm in index)
            value = (total-1)*scale
        else:
            rest[m]=e
            continue
        known[m]=e
        exponent += e*value
    return known,rest,exponent%COFACTOR


def check():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--halver',type=Path,required=True)
    parser.add_argument('--norm-backend',type=Path,required=True)
    parser.add_argument('--factors',type=Path,required=True)
    parser.add_argument('--export-terms',type=Path)
    args = parser.parse_args()
    rec = json.loads(gzip.decompress(RECEIPT.read_bytes()))
    model,field,sc,products,_ = read_model()
    ring = field.context()
    _,D = fraction(field,products['three'].pow_mod(1<<540,field),ring)
    parent, = [p for p,e in D.factor()[1] if p.degree()==15 and e==1]
    first, = [r for r in json.loads(PARENTS.read_text()) if r['degree']==15]
    require(packed(parent)==int(first['parent'],16),'incorrect degree-15 parent')
    terms = first_pencil(first,parent,field,sc)
    pure = verify_halvings(terms,first,parent,field,sc,argparse.Namespace(halver=args.halver,export=None))
    require(len(pure)==3076 and sum(pure.values())==Q+1,'incorrect signed quintic degree total')

    x = ring.gen()
    h = x*x+x+sc[246]
    fixed = x*h+sc[6]
    linear = x+sc[569]
    quadratic = x*x+sc[568]*x+sc[661]
    require(fixed==linear*quadratic and quadratic.is_irreducible(),'incorrect fixed factors')
    # All row coefficients are in B; evaluate q-th powers using the same
    # reduced powers of x^q for every row.
    q_powers = [ring.one()]
    xq = x.pow_mod(Q,field)
    for _ in range(12):
        q_powers.append(q_powers[-1]*xq%field)
    h4q = h.pow_mod(4*Q,field)
    weighted_powers = [h4q*t%field for t in q_powers[:5]]
    factor_inputs = []
    leading = sc[905]
    weights = pure.copy()
    for encoded in rec['pencils']:
        p,a,b = (unpack(int(v,16),ring,sc) for v in encoded)
        weight = weights.pop(packed(p))
        require(a.gcd(b).is_one() and max(a.degree(),b.degree())==4,'invalid real pencil')
        compact = sum(((a[i]*b+b[i]*a)*sc[6]**i*h**(4-i) for i in range(5)),ring.zero())
        residual,rem = divmod(compact,p*fixed)
        require(rem.is_zero() and not residual.is_zero() and residual.degree()<=4,
                'incorrect compact remainder')
        lhs = sum((z*q_powers[i] for i,z in enumerate(compact)),ring.zero())
        rhs = sum((z*(a[i]*b+b[i]*a) for i,z in enumerate(weighted_powers)),ring.zero())%field
        require(lhs==rhs,'original-field pencil failed')
        coeffs = (a[i]*b[j]+b[i]*a[j] for i in reversed(range(5)) for j in reversed(range(5)))
        source_leading = next(c for c in coeffs if not c.is_zero())
        leading *= (source_leading/residual.leading_coefficient())**(weight%(Q-1))
        factor_inputs.append(f'{weight} {packed(a)} {packed(b)} {packed(residual)}')
    require(bits(leading)==rec['scalar'],'incorrect product of leading coefficients')
    raw = subprocess.run([args.factors.resolve()],input=('\n'.join(factor_inputs)+'\n').encode('ascii'),
                         capture_output=True,check=True).stdout
    require(sha256(raw).hexdigest()==rec['signed_sha256'],'incorrect signed factor list')
    expanded = dict(tuple(map(int,row.split())) for row in raw.splitlines())
    require(Counter((m.bit_length()-1)//10 for m in expanded)=={int(d):n for d,n in rec['profile'].items()},
            'incorrect factor degrees')
    require(not weights,'quintic without a pencil')
    hpower = 5*Q**2+4*Q*(Q+1)
    fpower = -Q*(Q+1)
    numerator = h.pow_mod(hpower,field)
    correction = numerator*fixed.pow_mod(-fpower,field).inverse_mod(field)%field

    index = {m:i for i,(m,) in enumerate(struct.iter_unpack('<I',labels()))}
    logs = cofactor_exponents(BASE_LOGS)
    fixed_e = (pow(2,-1,COFACTOR)*logs[index[bits(sc[569]**2)]]+
               logs[index[Q*568+661]])%COFACTOR
    factor_e = (-(9*Q+4)*pow(2,-1,COFACTOR)+fpower*fixed_e)%COFACTOR
    previous = json.loads(gzip.decompress(PREVIOUS.read_bytes()))['septic']
    root_e = (int(previous['whole_exponent'])-factor_e+25891*pow(2,-1,COFACTOR))%COFACTOR
    verified = {}
    for name,e,p in [('fixed',fixed_e,fixed),('fifteen',factor_e,correction)]:
        row = rec['multipliers'][name]
        require(e==int(row['log']) and gcd(e,COFACTOR)==1,'incorrect numerical cofactor logarithm')
        verified[packed(p)]=int(row['coordinate'],16),e
    known,rest,known_e = calibrated_terms(expanded,sc,logs,index)
    counts = Counter((mask.bit_length()-1)//10 for mask in known)
    require(counts=={1:998,2:413552,3:1022} and len(rest)==1838445,'incorrect calibrated support')
    known_poly = correction*signed_product(known,field,sc)%field
    known_e = (known_e+factor_e)%COFACTOR
    known_row = rec['absorbed']['fifteen']
    require(known_e==int(known_row['log']) and gcd(known_e,COFACTOR)==1,'incorrect fully calibrated exponent')
    verified[packed(known_poly)]=(int(known_row['coordinate'],16),known_e)
    circles = json.loads(gzip.decompress(CIRCLES.read_bytes()))
    theta = element(5941)
    embed = [sum((theta**i for i in range(10) if m>>i&1),F.zero()) for m in range(Q)]
    real = np.array([kbits(z) for z in embed],dtype=np.int32)
    restrict = np.full(Q**2,-1,dtype=np.int32)
    restrict[real] = np.arange(Q)
    constants = Constants()
    quartics = numeric_quartics(circles['rows'],rest,embed[6],T*T+T+embed[246],real,restrict,
                               constants,scalar_indices(constants,restrict),logs)
    require(len(quartics)==len({e for _,e in quartics.values()})==769,'incorrect quartic log count')
    verified.update(quartics)
    selected = {m:rest.pop(m) for m in quartics}
    delta = signed_product(selected,field,sc)
    delta_e = sum(selected[m]*v[1] for m,v in quartics.items())%COFACTOR
    final_poly = known_poly*delta%field
    final_e = (known_e+delta_e)%COFACTOR
    for name,p,e in [('update',delta,delta_e),('fifteen',final_poly,final_e)]:
        row = circles['multipliers'][name]
        require(gcd(e,COFACTOR)==1 and e==int(row['log']),'incorrect quartic correction')
        verified[packed(p)] = (int(row['coordinate'],16),e)
    native_checks(args.norm_backend,model,verified)
    common, = [r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if r['q']==Q]
    binary = polynomial(int(common['modulus_hex'],16))
    w0, = [r for r in json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())['elements']
           if r['name']=='W0']
    base = polynomial(int(w0['power_basis_hex'],16))
    factor_z = polynomial(int(rec['multipliers']['fifteen']['coordinate'],16))
    updated = polynomial(int(previous['whole_coordinate'],16))*factor_z.xgcd(binary)[1]%binary
    updated = updated*base.pow_mod(25891*pow(2,-1,GROUP)%GROUP,binary)%binary
    root = rec['multipliers']['root']
    require(updated==polynomial(int(root['coordinate'],16)) and root_e==int(root['log']) and
            gcd(root_e,COFACTOR)==1 and updated.pow_mod(KNOWN,binary)==base.pow_mod(KNOWN*root_e,binary) and
            all(not updated.pow_mod(GROUP//p,binary).is_one() for p in PRIMES),'incorrect root multiplier')
    known_z=polynomial(int(known_row['coordinate'],16))
    updated=polynomial(int(previous['whole_coordinate'],16))*known_z.xgcd(binary)[1]%binary
    updated=updated*base.pow_mod(25891*pow(2,-1,GROUP)%GROUP,binary)%binary
    root_e=(int(previous['whole_exponent'])+25891*pow(2,-1,COFACTOR)-known_e)%COFACTOR
    root=rec['absorbed']['root']
    require(updated==polynomial(int(root['coordinate'],16)) and root_e==int(root['log']) and
            gcd(root_e,COFACTOR)==1 and updated.pow_mod(KNOWN,binary)==base.pow_mod(root_e*KNOWN,binary) and
            all(not updated.pow_mod(GROUP//p,binary).is_one() for p in PRIMES),'incorrect fully calibrated root')
    delta_z = polynomial(verified[packed(delta)][0])
    updated = updated*delta_z.xgcd(binary)[1]%binary
    root_e = (root_e-delta_e)%COFACTOR
    root = circles['multipliers']['root']
    require(updated==polynomial(int(root['coordinate'],16)) and root_e==int(root['log']) and
            gcd(root_e,COFACTOR)==1 and updated.pow_mod(KNOWN,binary)==base.pow_mod(root_e*KNOWN,binary) and
            all(not updated.pow_mod(GROUP//p,binary).is_one() for p in PRIMES),'incorrect final root multiplier')
    require(Counter((m.bit_length()-1)//10 for m in rest)=={3:1049265,4:788411},'incorrect final support')
    total = final_poly*signed_product(rest,field,sc)%field
    require(parent.pow_mod(Q**2,field)==leading*total%field,'combined signed product failed')
    if args.export_terms:
        args.export_terms.write_bytes(raw)
    print('All 3,076 original-field quintic substitutions have residual degrees at most four. '
          'Absorbed 416,341 places, including 769 individually primitive quartics. '
          'The 1,837,676 remaining cubics and quartics give both primitive multipliers.')


if __name__=='__main__':
    check()
