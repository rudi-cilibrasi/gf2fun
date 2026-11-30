"""Rebuild the cubic and quartic descent for a degree-11 compact of the Seroussi degree-44 place.

Compile check_1229_height_two_place_halves.cpp and check_1229_height_two_norm_bank.cpp
with C++17, -O3 and -lntl -lgmp. Compile factor_1229_seroussi_quintic_pencils.cpp
with C++17 and -O3. Pass the binaries as --halver, --norm-backend and --factors.
The replay uses CPython 3.11, NumPy, SymPy and python-flint 0.9.0. Allow 1 GiB
of scratch space. --full-product also multiplies the entire signed frontier in
the original field. --export-terms writes that frontier as sorted decimal pairs.
"""
import argparse
from collections import Counter, defaultdict
from contextlib import ExitStack
import gzip
from hashlib import sha256
from heapq import merge
from itertools import groupby
import json
from math import gcd
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from check_1229_height_two import bits
from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_place_halves import absolute_parent, unpack
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import product
from check_1229_seroussi_degree_fifteen_quartics import calibrated_terms
from check_1229_seroussi_degree_ten import BASE_LOGS, signed_product
from check_1229_seroussi_large_places import Q, packed, read_model
from check_1229_seroussi_odd_terminal import first_compact
from check_1229_seroussi_septic import pencil, profile
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial

RECEIPT = DATA/'degree-1229-seroussi-eleven-quartics.json.gz'


def six_children(halver, p, index, h):
    src = f'6 {absolute_parent(p)} {packed(p)}\n'
    run = subprocess.run([halver, '1', '256'], input=src, text=True, capture_output=True, check=True)
    rows = run.stdout.splitlines()
    require(len(rows)==1027 and rows[0]==f'line 6 {index} 1025 1', 'incorrect sextic subline')
    terms = Counter({packed(h): 3*Q})
    for i,row in enumerate(rows[1:]):
        tag, sign, mask = row.split()
        mask = int(mask)
        require(tag=='child' and int(sign)==(1 if i<1025 else -1) and mask.bit_length()==31,
                'incorrect cubic source or compact')
        terms[mask] += 1 if i<1025 else -Q
    return terms


def through_quintics(rec, halver, target, field, sc):
    ring = field.context()
    def decode(m):
        return unpack(m,ring,sc)

    a,b = (decode(int(s,16)) for s in rec['first'])
    first = pencil(target,a,b,field,sc)
    require(profile(first)=={1:1024,2:509,3:351,4:283,5:204,6:170,7:131},
            'incorrect first pencil')
    require(target.pow_mod(Q,field)==sc[380]*signed_product(first,field,sc)%field,
            'incorrect degree-seven signed expansion')
    x = ring.gen()
    h = x*x+x+sc[246]
    remaining = {m:e for m,e in first.items() if m.bit_length()>51}
    second = Counter({m:Q*e for m,e in first.items() if m not in remaining})
    for row in rec['real']:
        m,aa,bb = (int(z,16) for z in row)
        w = remaining.pop(m)
        a,b = decode(aa),decode(bb)
        degree = max(a.degree(),b.degree())
        require((m.bit_length()==71 and degree==5) or (m.bit_length()==61 and degree in (4,5)),
                'incorrect second real pencil')
        for mask,e in pencil(decode(m),a,b,field,sc,degree).items():
            second[mask] += w*e
    for s,index in rec['sublines']:
        m = int(s,16)
        w = remaining.pop(m)
        for mask,e in six_children(halver,decode(m),index,h).items():
            second[mask] += w*e
    require(not remaining,'unprocessed first-level place')
    terms = {m:e for m,e in second.items() if e}
    require(profile(terms)=={1:1024,2:98973,3:163277,4:54947,5:37669},'incorrect second support')
    require(target.pow_mod(Q**2,field)==sc[973]*signed_product(terms,field,sc)%field,
            'incorrect signed quintic expansion')
    return terms


def final_pencils(rows, second, field, sc, output):
    ring = field.context()
    x = ring.gen()
    h = x*x+x+sc[246]
    fixed = x*h+sc[6]
    require(fixed==(x+sc[569])*(x*x+sc[568]*x+sc[661]),'incorrect fixed cubic')
    lead = sc[973]
    total = 0
    for row in rows:
        m,aa,bb = (int(z,16) for z in row)
        weight = second.pop(m)
        p,a,b = (unpack(z,ring,sc) for z in (m,aa,bb))
        require(p.degree()==5 and max(a.degree(),b.degree())==4 and a.gcd(b).is_one(),
                'invalid quintic pencil')
        compact = sum(((a[i]*b+b[i]*a)*sc[6]**i*h**(4-i) for i in range(5)),ring.zero())
        rest,rem = divmod(compact,p*fixed)
        require(rem.is_zero() and not rest.is_zero() and rest.degree()<=4,'invalid compact quotient')
        coeffs = (a[i]*b[j]+b[i]*a[j] for i in reversed(range(5)) for j in reversed(range(5)))
        leading = next(z for z in coeffs if not z.is_zero())
        lead *= (leading/rest.leading_coefficient())**(weight%(Q-1))
        total += weight
        print(weight,aa,bb,packed(rest),file=output)
    require(bits(lead)==338 and total==1015111 and all(m.bit_length()<=41 for m in second),
            'wrong quintic scalar, total weight or leftover degree')
    left = Counter({m:Q*e for m,e in second.items()})
    left[packed(h)] += 4*Q*total
    for p,e in fixed.factor()[1]:
        left[packed(p)] -= Q*total*e
    return {m:e for m,e in left.items() if e}


def signed_rows(path, leftovers):
    with path.open() as stream:
        factored = (tuple(map(int,row.split())) for row in stream)
        for mask,items in groupby(merge(factored,sorted(leftovers.items())),key=lambda row: row[0]):
            e = sum(x[1] for x in items)
            if e:
                yield mask,e


def prescribed_logs():
    from check_1229_seroussi_cubic_fibre_system import read_record
    r = read_record(True)['cofactor_full_rank']
    coords = gzip.decompress((DATA/'degree-1229-seroussi-cubic-fibre-primary.bin.gz').read_bytes())
    logs = gzip.decompress((DATA/r['quartics_file']).read_bytes())
    require(coords[:8]==struct.pack('<4sI',b'SCF1',241) and len(coords)==8+164*241 and
            logs[:8]==struct.pack('<4sI',b'SCF2',241) and len(logs)==8+118*241,
            'invalid prescribed archive')
    exponents = {int.from_bytes(coords[8+164*i:14+164*i],'little'):
                 int.from_bytes(logs[8+118*i:8+118*(i+1)],'little') for i in range(241)}
    exponents[0x4b393fe6] = int(json.loads((DATA/r['scalar_file']).read_text())['cubic'])
    return exponents


def scan(rows, target, field, sc, full, export):
    from check_1229_seroussi_real_blocks import base_tables
    table,_,_ = base_tables(sc)
    constants = [int(table[i,246])^6 for i in range(Q)]
    extra = prescribed_logs()
    ring = field.context()
    known = {}
    matched = {}
    counts = Counter()
    digest = sha256()
    blocks = defaultdict(list)
    products = {}

    def flush(e):
        blocks_e = blocks[e]
        if blocks_e:
            block = product(blocks_e)%field
            products[e] = products[e]*block%field if e in products else block
            blocks_e.clear()

    last = 0
    for mask,e in rows:
        degree = (mask.bit_length()-1)//10
        require(last<mask and 1<=degree<=4 and mask>>(10*degree)==1,'invalid final place order or degree')
        last = mask
        counts[degree] += 1
        raw = f'{mask} {e}\n'.encode('ascii')
        digest.update(raw)
        if export is not None:
            export.write(raw)
        if mask in extra:
            matched[mask] = e
        elif degree<=2 or (degree==3 and mask%Q==constants[(mask>>20)%Q^1]):
            known[mask] = e
        if full:
            blocks[e].append(unpack(mask,ring,sc))
            if len(blocks[e])==256:
                flush(e)
    if full:
        for e in blocks:
            flush(e)
        value = ring.one()
        for e,z in products.items():
            power = z.pow_mod(abs(e),field)
            value = value*(power if e>0 else power.inverse_mod(field))%field
        require(target.pow_mod(Q**3,field)==sc[338]*value%field,
                'signed quartic product failed in the original field')
        print('The full signed product agrees in the original field.',flush=True)
    logs = cofactor_exponents(BASE_LOGS)
    index = {m:i for i,(m,) in enumerate(struct.iter_unpack('<I',labels()))}
    _,unknown,e = calibrated_terms(known,sc,logs,index)
    require(not unknown,'unlogged factor in scalar/circle selection')
    for m,weight in matched.items():
        known[m]=weight
        e += weight*extra[m]
    selected = signed_product(known,field,sc)
    report = dict(profile=dict(counts),sha256=digest.hexdigest(),known=dict(profile(known)),
                  prescribed={hex(m):v for m,v in matched.items()},exponent=str(e%COFACTOR))
    return report, selected


def check_orders(model, selected, report, backend, recorded):
    field_mask = int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'],16)
    field = polynomial(field_mask)
    bridge = json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())
    w0, = [int(z['power_basis_hex'],16) for z in bridge['elements'] if z['name']=='W0']
    base = polynomial(w0)
    k = polynomial(int(recorded['coordinate'],16))
    e = int(report['exponent'])
    require(gcd(e,COFACTOR)==1, 'calibrated norm loses a cofactor prime')
    header = [int(model['binary_modulus_hex'],16),field_mask,int(model['constant_generator_hex'],16),
              int(model['certified_generator_hex'],16),w0,COFACTOR,*PRIMES,1]
    subprocess.run([backend],input=' '.join(map(str,[*header,packed(selected),int(recorded['coordinate'],16),e]))+'\n',
                   text=True,check=True)
    # P_11 is the compact child in the second halving of P_44, so its sign is negative.
    correction = -(22*Q**3+11*Q**2)*pow(2,-1,GROUP)%GROUP
    branch = base.pow_mod(correction,field)*k.xgcd(field)[1]%field
    branch_e = (correction-e)%COFACTOR
    large = json.loads((DATA/'degree-1229-seroussi-large-places.json').read_text())
    cubic = json.loads((DATA/'degree-1229-seroussi-sextic-pencils.json').read_text())['cubic']
    cal = polynomial(int(large['solved_coordinate'],16))*polynomial(int(cubic['target_coordinate'],16))%field
    cal_e = int(large['solved_log'])+prescribed_logs()[0x4b393fe6]
    whole = cal.pow_mod(Q**4,field)*branch%field
    whole_e = (Q**4*cal_e+branch_e)%COFACTOR
    for name,z,exponent in [('degree44',branch,branch_e),('sparse_root',whole,whole_e)]:
        require(exponent==int(recorded[name]) and gcd(exponent,COFACTOR)==1 and
                z.pow_mod(KNOWN,field)==base.pow_mod(exponent*KNOWN,field) and
                all(not z.pow_mod(GROUP//p,field).is_one() for p in PRIMES),
                f'incorrect {name} multiplier or order')
    print('The degree-11, degree-44 and whole-root multipliers are primitive.',flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('halver','factors','norm-backend'):
        parser.add_argument('--'+arg,type=Path,required=True)
    parser.add_argument('--full-product',action='store_true')
    parser.add_argument('--export-terms',type=Path)
    args=parser.parse_args()
    rec=json.loads(gzip.decompress(RECEIPT.read_bytes()))
    model,field,sc,_,_=read_model()
    literal=json.loads((DATA/'degree-1229-height-two-seroussi-complement.json').read_text())
    p44, = [unpack(int(m,16),field.context(),sc) for d,e,m in literal['factors'] if (d,e)==(44,1)]
    target = first_compact(args.halver.resolve(),p44,field,sc)
    require(packed(target)==int(rec['target'],16),'incorrect degree-11 place')
    second=through_quintics(rec,args.halver.resolve(),target,field,sc)
    print('Verified the first two levels against the original degree-11 place.',flush=True)
    with TemporaryDirectory() as scratch, ExitStack() as files:
        layout = Path(scratch)/'pencils'
        factored = Path(scratch)/'factors'
        with layout.open('w') as stream:
            left = final_pencils(rec['quintics'],second,field,sc,stream)
        with layout.open('rb') as inp, factored.open('wb') as out:
            subprocess.run([args.factors.resolve()],stdin=inp,stdout=out,check=True)
        export = files.enter_context(args.export_terms.open('wb')) if args.export_terms else None
        report,selected=scan(signed_rows(factored,left),target,field,sc,args.full_product,export)
    require(json.loads(json.dumps(report))==rec['frontier'],'incorrect final signed support or exponent')
    check_orders(model,selected,report,args.norm_backend.resolve(),rec['orders'])
    print('Final place counts by degree:',report['profile'],flush=True)


if __name__=='__main__':
    main()
