"""Verify a degree-four descent for the septic in the Seroussi three-place relation.

Build scripts/check_1229_height_two_norm_bank.cpp with C++17, -O3, -lntl and
-lgmp, then pass the executable as --norm-backend. Python requires python-flint.
The compact certificate holds the pencils and one numerical aggregate. This
replay regenerates every signed irreducible from those pencils.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from math import gcd
from pathlib import Path
import subprocess

from check_1229_height_two_norm_pairs import require
from check_1229_height_two_place_halves import unpack
from check_1229_seroussi_large_places import Q, packed, read_model
from check_1229_weight99_fractions import fraction
from check_degree_1229 import COFACTOR, PRIMES
from check_factor_base import DATA


def pencil(target, a, b, field, scalars, expected_degree=None):
    ring = field.context()
    x = ring.gen()
    h = x*x + x + scalars[246]
    degree = max(a.degree(), b.degree())
    if expected_degree is None:
        expected_degree = (target.degree()+3)//2
    require(a.gcd(b).is_one() and degree == expected_degree,
            'incorrect pencil degree or common factor')
    compact = sum(((a[i]*b + b[i]*a) * scalars[6]**i * h**(degree-i)
                   for i in range(degree+1)), ring.zero())
    quotient, remainder = divmod(compact, target)
    require(remainder.is_zero() and not quotient.is_zero(), 'target missing from compact side')
    factors = quotient.factor()[1]
    require(max(f.degree() for f,e in factors) <= degree, 'oversized compact cofactor')

    # D prod_s (A+sD) = A^q D + A D^q, including the projective endpoint.
    source = (a.pow_mod(Q,field)*b + b.pow_mod(Q,field)*a) % field
    require(compact.pow_mod(Q,field) == h.pow_mod(Q*degree,field)*source % field,
            'compact equation failed at the original field generator')
    powers = Counter()
    for member in [b, *(a+c*b for c in scalars)]:
        for f,e in member.factor()[1]:
            powers[packed(f)] += e
    for f,e in factors:
        powers[packed(f)] -= Q*e
    powers[packed(h)] += Q*degree
    return {m:e for m,e in powers.items() if e}


def profile(powers):
    return Counter((m.bit_length()-1)//10 for m,e in powers.items() if e)


def signed_product(groups, field):
    product = field.context().one()
    for exponent, factors in groups.items():
        level = factors
        while len(level) > 1:
            pairs = [level[i]*level[i+1] % field for i in range(0,len(level)-1,2)]
            if len(level)%2:
                pairs.append(level[-1])
            level = pairs
        power = level[0].pow_mod(abs(exponent),field)
        product = product * (power if exponent>0 else power.inverse_mod(field)) % field
    return product


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--norm-backend',required=True,type=Path)
    parser.add_argument('--export-terms',type=Path,metavar='PATH',
                        help='write sorted signed decimal mask and multiplicity pairs after verification')
    args = parser.parse_args()
    receipt = json.loads((DATA/'degree-1229-seroussi-septic.json').read_text())
    require(receipt['model']==[6,246] and receipt['frobenius']==540,'incorrect target model or conjugate')
    model,field,scalars,targets,_, = read_model()
    ring = field.context()

    def decode(mask):
        return unpack(mask,ring,scalars)

    value = targets['three'].pow_mod(1<<540,field)
    num,den = fraction(field,value,ring)
    require(num == value*den % field and num.gcd(den).is_one(),'invalid three-place fraction')
    septic, = [f for f,e in num.factor()[1] if f.degree()==7 and e==1]
    require(packed(septic)==int(receipt['target'],16),'incorrect numerator septic')
    a,b = [decode(int(v,16)) for v in receipt['septic_line']]
    first = pencil(septic,a,b,field,scalars)
    require(profile(first)=={1:1024,2:496,3:311,4:281,5:212},'incorrect first-level place counts')
    quintics = {m for m in first if (m.bit_length()-1)//10 == 5}
    lines = [[int(s,16) for s in row] for row in receipt['quintic_lines']]
    require(len(lines)==212 and {p for p,_,_ in lines}==quintics,'missing or duplicated quintic pencil')
    combined = Counter({m:Q*e for m,e in first.items() if m not in quintics})
    for target,a,b in lines:
        powers = pencil(decode(target),decode(a),decode(b),field,scalars)
        for m,e in powers.items():
            combined[m] += first[target]*e
    require(profile(combined)=={1:1024,2:98282,3:72786,4:54795},'incorrect final place counts')
    rows = ''.join(f'{m} {e}\n' for m,e in sorted(combined.items()) if e)
    require(hashlib.sha256(rows.encode()).hexdigest() ==
            'dbaac01e3472d8579bef8faf6202f3f395a9ea51d8f7a4a8b1bb1c7f82fe512c',
            'incorrect signed factor list')

    calibrated, residual = defaultdict(list), defaultdict(list)
    counts = Counter()
    for mask,e in combined.items():
        if not e:
            continue
        f = decode(mask)
        d = f.degree()
        if d<=2 or (d==3 and f[0]==(f[2]+scalars[1])*scalars[246]+scalars[6]):
            calibrated[e].append(f)
            counts[d] += 1
        else:
            residual[e].append(f)
    require(counts=={1:1024,2:98282,3:75},'incorrect calibrated subset')
    known = signed_product(calibrated,field)
    other = signed_product(residual,field)
    require(septic.pow_mod(Q*Q,field) == scalars[420]*known*other % field,
            'signed 226887-place equation failed in the original field')

    common, = [r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if r['q']==Q]
    bridge = json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())
    anchor, = [r for r in bridge['elements'] if r['name']=='W0']
    exponent = int(receipt['cofactor_log'])
    require(0<=exponent<COFACTOR and gcd(exponent,COFACTOR)==1,'nonunit projected exponent')
    header = [int(model['binary_modulus_hex'],16),int(common['modulus_hex'],16),
              int(model['constant_generator_hex'],16),int(model['certified_generator_hex'],16),
              int(anchor['power_basis_hex'],16),COFACTOR,*PRIMES,1]
    row = [packed(known),int(receipt['binary_coordinate'],16),exponent]
    subprocess.run([args.norm_backend.resolve()],text=True,check=True,
                   input=' '.join(map(str,[*header,*row]))+'\n')
    if args.export_terms:
        args.export_terms.write_text(rows,encoding='ascii')
    print('Verified the original septic, 212 quintic pencils, and all 226887 signed places. '
          '99381 calibrated places give a primitive multiplier. The residual has 72711 cubics and 54795 quartics.')


if __name__=='__main__':
    main()
