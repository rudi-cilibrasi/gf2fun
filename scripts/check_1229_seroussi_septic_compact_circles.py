"""Recover septic-branch cubic logs from the full Seroussi quartic solver.

Pass the --export-terms output of check_1229_seroussi_septic.py, the checked
sq.masks from check_1229_seroussi_cubic_fibre_system.py, and the executable
built from check_1229_height_two_norm_bank.cpp. With --cofactor-logs, pass the
gzip SCFA archive from recover_1229_seroussi_quartic_logs.py. The optional
--output JSON stores the recovered exponents after original-field verification.
"""
import argparse
from collections import Counter
from hashlib import sha256
import gzip
import json
from math import gcd
from pathlib import Path
import struct
import subprocess

from check_1229_height_two import bits
from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_height_two_place_halves import unpack
from check_1229_seroussi_large_places import Q, packed, read_model
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA, polynomial

PRIME = 36871
RECEIPT = DATA/'degree-1229-seroussi-septic-compact-circles.json.gz'


def parameters(ring, scalars):
    f,g = [ring([scalars[i] for i in seq]) for seq in ((932,1,689),(1,609,205))]
    x = ring.gen()
    h = x*x+x+scalars[246]
    def pull(p):
        return sum((c*scalars[6]**i*h**(2-i) for i,c in enumerate(p)),ring.zero())
    ff,gg = pull(f),pull(g)
    return (ff*f,ff*g+gg*f,gg*g),(f,g)


def incidence(p, compact, scalars):
    """Solve the affine incidence and its real projective endpoint modulo p."""
    z,y,x = [f%p for f in compact]
    for i,j in ((0,1),(0,2),(1,2)):
        det = y[i]*x[j]+y[j]*x[i]
        if not det.is_zero():
            b = (z[i]*x[j]+z[j]*x[i])/det
            c = (y[i]*z[j]+y[j]*z[i])/det
            return ([(b,c)] if z==y*b+x*c and c!=b*b else []),None
    pivot = next((i for i in range(3) if not x[i].is_zero()),None)
    require(pivot is not None,'zero Gg at cubic target')
    result = []
    for b in scalars:
        c = (z[pivot]+b*y[pivot])/x[pivot]
        if c!=b*b and z==y*b+x*c:
            result.append((b,c))
    endpoint = y[pivot]/x[pivot]
    return result,(endpoint if y==endpoint*x else None)


def calibrated(f,scalars):
    return f.degree()<=2 or (f.degree()==3 and f[0]==(f[2]+scalars[1])*scalars[246]+scalars[6])


def census(terms, ring, scalars, compact):
    hits, endpoints = [],[]
    profiles = Counter()
    total = 0
    for m,e in terms.items():
        if m.bit_length()!=31:
            continue
        p = unpack(m,ring,scalars)
        if calibrated(p,scalars):
            continue
        total += 1
        solutions,endpoint = incidence(p,compact,scalars)
        if endpoint is not None:
            quotient,rem = divmod(compact[1]+endpoint*compact[2],p)
            require(rem.is_zero() and quotient.degree()==3 and quotient.is_irreducible(),
                    'unexpected projective compact at infinity')
            cofactor = quotient.monic()
            require(not calibrated(cofactor,scalars),'unexpected calibrated projective cofactor')
            endpoints.append((m,bits(endpoint),packed(cofactor)))
        for b,c in solutions:
            J = compact[0]+b*compact[1]+c*compact[2]
            residual,rem = divmod(J,p)
            require(rem.is_zero() and residual.degree()==3,'incorrect compact factorization')
            factors = residual.factor()[1]
            profile = tuple(sorted(f.degree() for f,k in factors for _ in range(k)))
            profiles[profile] += 1
            if all(calibrated(f,scalars) for f,k in factors):
                hits.append((m,e,b,c,factors))
    require(endpoints==[(0x69641678,534,0x6be33a81)],'wrong incidence from circles through infinity')
    require(total==72711 and profiles=={(1,1,1):12,(1,2):31,(3,):25}
            and len(hits)==43,'incorrect exhaustive real compact census')
    return hits


def split_source(fg,b,c,scalars,artin):
    """Factor the split circle by pairing slopes conjugate over the base."""
    f,g = fg
    count = 1
    factors = Counter()
    def add(member):
        for p,e in member.factor()[1]:
            factors[packed(p)] += e
    add(f+c**(Q//2)*g)
    ff,mix,gg = f*f,f*g,g*g
    for s in scalars[1:]:
        n = b*s+c
        if bits(n/(s*s)) not in artin:
            add(ff+s*mix+n*gg)
            count += 2
    require(count==Q+1,'incorrect real source circle size')
    return factors


def circle_relation(hit, fg, field, scalars, artin, index):
    m,_,b,c,residual = hit
    terms = split_source(fg,b,c,scalars,artin)
    ring = field.context()
    columns = []
    small = Counter()
    for s,e in terms.items():
        degree = (s.bit_length()-1)//10
        if degree<=2:
            small[s] += e
        else:
            require(degree==4 and s in index and e==1,'source outside the solver family or repeated quartic')
            columns.append(index[s])
    for p,e in residual:
        small[packed(p)] -= Q*e
    # h(x)^q=[6]/x. Up to a base constant h(x)^(2q)=x^-2.
    small[packed(ring.gen())] -= 2
    known = ring.one()
    for mask,e in small.items():
        z = unpack(mask,ring,scalars).pow_mod(abs(e),field)
        known = known*(z if e>=0 else z.inverse_mod(field))%field
    product = ring.one()
    for s in terms:
        if s.bit_length()==41:
            product = product*unpack(s,ring,scalars)%field
    target = unpack(m,ring,scalars)
    ratio = target.pow_mod(Q,field)*(known*product%field).inverse_mod(field)%field
    require(ratio.degree()==0,'complete signed source failed in the original field')
    return sorted(columns),small,known,bits(ratio[0])


def recovered(columns,offset,values,modulus):
    return (offset+sum(values[j] for j in columns))*pow(Q,-1,modulus)%modulus


def run(args):
    record = json.loads(gzip.decompress(RECEIPT.read_bytes()))
    masks = args.masks.read_bytes()
    require(sha256(masks).hexdigest()=='7b5bf668a2a9d07dabcb8e14f0be8b9fd817b1697c7fa94d018d32785731ee88',
            'incorrect ordered quartic solver masks')
    index = {m:i for i,(m,) in enumerate(struct.iter_unpack('<Q',masks))}
    require(len(index)==262144,'a solver mask is duplicated')
    raw = args.terms.read_bytes()
    if args.terms.suffix=='.gz':
        raw = gzip.decompress(raw)
    require(sha256(raw).hexdigest()=='dbaac01e3472d8579bef8faf6202f3f395a9ea51d8f7a4a8b1bb1c7f82fe512c',
            'incorrect signed septic terms')
    terms = dict(tuple(map(int,line.split())) for line in raw.splitlines())
    quartics = {m for m in terms if m.bit_length()==41}
    require(len(quartics)==54795 and quartics.isdisjoint(index),'unexpected direct quartic overlap')
    model,field,scalars,_,_ = read_model()
    ring = field.context()
    params = parameters(ring,scalars)
    require(sorted((packed(f),e) for f,e in params[0][1].factor()[1]) ==
            [(0x413,1),(0x639,1),(0x14f6bc,1),(0x18e295,1)],
            'unexpected factors in the obstruction to a nonreal compact circle')
    artin = {bits(x*x+x) for x in scalars}
    hits = census(terms,ring,scalars,params[0])
    require(len(record)==len(hits),'incorrect receipt row count')

    common, = [r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if r['q']==Q]
    bridge = json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())
    anchor, = [r for r in bridge['elements'] if r['name']=='W0']
    H = polynomial(int(common['modulus_hex'],16))
    w0 = polynomial(int(anchor['power_basis_hex'],16))
    base = w0.pow_mod(GROUP//COFACTOR,H)
    small_base = w0.pow_mod(GROUP//PRIME,H)
    bank = args.coordinates.read_bytes()
    require(len(bank)==160*len(index) and sha256(bank).hexdigest()==
            '61c03737e2f888bf8ac897e5d4a5c876f1fb147fcce74df8bd19ed720eefeabe',
            'incorrect original-field quartic coordinates')
    logs = None
    if args.cofactor_logs:
        from recover_1229_seroussi_quartic_logs import decode_archive
        logs = decode_archive(args.cofactor_logs,b'SCFA',len(index))
    require(not args.output or logs is not None,'--output requires a cofactor archive')
    scalar_indices = {m:i for i,(m,) in enumerate(struct.iter_unpack('<I',labels()))}
    scalar_logs = cofactor_exponents(DATA/'degree-1229-height-two-cofactor.h2log')
    prime_logs = [v for v, in struct.iter_unpack('<H',gzip.decompress(
        (DATA/'degree-1229-height-two-radon-36871.bin.gz').read_bytes()))]
    primary, offsets, result = [],[],[]
    union = set()
    count = 0
    joint_value, joint_log = polynomial(1),0
    for hit,row in zip(hits,record):
        m,weight,b,c,_ = hit
        require((m,weight,bits(b),bits(c)) ==
                (int(row['mask'],16),row['weight'],row['b'],row['c']),'incorrect prescribed cubic or circle')
        cols,small,known,unit = circle_relation(hit,params[1],field,scalars,artin,index)
        wide_sum, prime_sum = 0,0
        for s,e in small.items():
            if s.bit_length()==11:
                key = bits(scalars[s%Q]**2)
                # The scalar-table entry for a real slope is the square of w(T+s).
                wide_weight, prime_weight = e*pow(2,-1,COFACTOR), e*pow(2,-1,PRIME)
            else:
                require(s.bit_length()==21,'unexpected scalar offset factor')
                key = s%(Q*Q)
                wide_weight = prime_weight = e
            i = scalar_indices[key]
            wide_sum += wide_weight*scalar_logs[i]
            prime_sum += prime_weight*prime_logs[i]
        require(wide_sum%COFACTOR==int(row['offset']) and prime_sum%PRIME==row['offset_36871'],
                'scalar-table offset disagrees with the signed factorization')
        require(cols==row['columns'] and unit==row['unit'],'incorrect source columns or original-field scalar')
        union.update(cols)
        count += len(cols)
        complete = polynomial(1)
        for i in cols:
            complete = complete*polynomial(int.from_bytes(bank[160*i:160*i+160],'little'))%H
        target = polynomial(int(row['coordinate'],16))
        offset_value = polynomial(int(row['offset_coordinate'],16))
        offset = int(row['offset'])
        require(target.pow_mod(Q,H)==complete*offset_value%H and
                complete.pow_mod(GROUP//PRIME,H)==small_base.pow_mod(row['column_sum_36871'],H),
                'original-field quartic product or prime-field column sum failed')
        require(0<=offset<COFACTOR and gcd(offset,COFACTOR)==1 and 0<=row['offset_36871']<PRIME and 0<=row['log_36871']<PRIME and
                (row['column_sum_36871']+row['offset_36871'])%PRIME==Q*row['log_36871']%PRIME and
                offset_value.pow_mod(GROUP//PRIME,H)==small_base.pow_mod(row['offset_36871'],H),
                'incorrect prime-field functional')
        primary.append([m,int(row['coordinate'],16),row['log_36871']])
        offsets.append([packed(known),int(row['offset_coordinate'],16),offset])
        joint_value = joint_value*offset_value.pow_mod(weight,H)%H
        joint_log = (joint_log+weight*offset)%COFACTOR
        if logs is not None:
            e = recovered(cols,offset,logs,COFACTOR)
            require(target.pow_mod(GROUP//COFACTOR,H)==base.pow_mod(e,H),'incorrect recovered cubic cofactor power')
            result.append({'mask':hex(m),'weight':weight,'log_C':str(e),'index':str(gcd(e,COFACTOR))})
    require(len(union)==10702 and count==10941,'incorrect aggregate column support')

    baseline = json.loads((DATA/'degree-1229-seroussi-septic.json').read_text())
    original_multiplier = polynomial(int(baseline['binary_coordinate'],16))
    refined_value = joint_value*original_multiplier.pow_mod(Q,H)%H
    refined_log = (joint_log+Q*int(baseline['cofactor_log']))%COFACTOR
    for value,e in ((joint_value,joint_log),(refined_value,refined_log)):
        require(gcd(e,COFACTOR)==1 and value.pow_mod(GROUP//COFACTOR,H)==base.pow_mod(e,H)
                and all(value.pow_mod(GROUP//p,H)!=1 for p in PRIMES),
                'nonprimitive combined septic multiplier')

    common_header = [int(model['binary_modulus_hex'],16),int(common['modulus_hex'],16),
                     int(model['constant_generator_hex'],16),int(model['certified_generator_hex'],16),
                     int(anchor['power_basis_hex'],16)]
    for modulus,rows in [(PRIME,primary),(COFACTOR,offsets)]:
        header = [*common_header,modulus,*PRIMES,len(rows)]
        source = '\n'.join(' '.join(map(str,r)) for r in [header,*rows])+'\n'
        subprocess.run([args.norm_backend.resolve()],input=source,text=True,check=True)
    print('68 admissible real circles on 72711 residual cubics. 43 calibrated compact cofactors.')
    print('All 43 direct binary products, numerical offsets, and modulo-36871 projections agree. '
          '10941 incidences use 10702 distinct solver columns.')
    print('The signed product of the 43 offsets and the refined whole-septic multiplier are primitive.')
    if logs is not None:
        if args.output:
            args.output.write_text(json.dumps(result,indent=2)+'\n')
        print('Verified all 43 recovered cofactor exponents in the original binary field.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--terms',required=True,type=Path)
    parser.add_argument('--masks',required=True,type=Path)
    parser.add_argument('--coordinates',required=True,type=Path)
    parser.add_argument('--norm-backend',required=True,type=Path)
    parser.add_argument('--cofactor-logs',type=Path)
    parser.add_argument('--output',type=Path)
    run(parser.parse_args())
