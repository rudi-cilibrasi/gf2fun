"""Check the nonreal circle transfers into the Seroussi septic and degree-ten branches.

Supply the quartic-orders C++ backend, the ordered sq.masks, and the original
quartic coordinate bank exported by check_1229_seroussi_quartic_orders.py.
--cofactor-logs verifies all seven recovered logarithms by direct field powers.
--terms optionally repeats the search from the signed term lists exported by
check_1229_seroussi_septic.py and check_1229_seroussi_degree_ten.py.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import gzip
import json
from math import gcd
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, scalar
from check_1229_height_two_norm_pairs import labels, load_json, model_parameters, require
from check_1229_height_two_place_halves import unpack
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import K, T, bits, element
from check_1229_seroussi_cubic_fibre_system import read_record
from check_1229_seroussi_sextic_descent import conjugate
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from recover_1229_seroussi_quartic_logs import N, decode_archive

Q = 1024
RECEIPT = DATA/'degree-1229-seroussi-quartic-compacts.json'


def circle_basis(ring, constants):
    x = ring.gen()
    h = x*x+x+constants[246]
    f,g = (ring([constants[i] for i in row]) for row in ((932,1,689),(1,609,205)))
    def pull(z):
        return sum((z[i]*constants[6]**i*h**(2-i) for i in range(3)),ring.zero())
    F,G = pull(f),pull(g)
    return f,g,F*f,F*g+G*f,G*f,G*g


def search(paths, rows):
    flat = []
    expected = ['dbaac01e3472d8579bef8faf6202f3f395a9ea51d8f7a4a8b1bb1c7f82fe512c',
                '177cc139b9bc90e8050aa6b45b7aa2dce29d962dad6e2e375aa48a30717db265']
    for path,digest in zip(paths,expected):
        raw = path.read_bytes()
        if path.suffix=='.gz':
            raw = gzip.decompress(raw)
        require(sha256(raw).hexdigest()==digest,'incorrect signed term list')
        flat.append(dict(tuple(map(int,line.split())) for line in raw.splitlines()))
    for row in rows:
        branch = flat[0 if row['branch']=='septic' else 1]
        require(branch[int(row['mask'],16)]==row['multiplicity']!=0,'incorrect signed occurrence')

    base = fq_default_ctx(modulus=binary_polynomial(0x409,fmpz_mod_poly_ctx(2)),var='z')
    ring = fq_default_poly_ctx(base)
    sc = [scalar(i,base) for i in range(Q)]
    _,_,A,H,D,V = circle_basis(ring,sc)
    masks = np.asarray(sorted({m for terms in flat for m,e in terms.items() if m.bit_length()==41 and e}),dtype='<u8')
    mod = np.asarray([(masks>>(10*j))%Q for j in range(4)],dtype='u2')
    table = np.zeros((Q,Q), dtype='u2')
    for k in range(10):
        bit = 1<<k
        product = np.array([bits(sc[bit]*z) for z in sc],dtype='u2')
        table[bit:2*bit] = table[:bit]^product
    inv = np.array([0]+[bits(sc[1]/a) for a in sc[1:]],dtype='u2')

    # Each array column belongs to the residue field of a different quartic.
    def reduce(p):
        for i in range(len(p)-1,3,-1):
            for j in range(4):
                p[i-4+j] ^= table[p[i],mod[j]]
        return np.array(p[:4],dtype='u2')

    def vector(z):
        return reduce([np.full(len(masks),bits(z[i]),dtype='u2') for i in range(7)])

    def frobenius(z):
        square = table.diagonal()
        for _ in range(10):
            p = np.zeros((7,len(masks)),dtype='u2')
            p[::2] = square[z]
            z = reduce(p)
        return z

    def mul(a,b):
        p = np.zeros((7,len(masks)),dtype='u2')
        for i in range(4):
            for j in range(4):
                p[i+j] ^= table[a[i],b[j]]
        return reduce(p)

    a,h,d,v = map(vector,(A,H,D,V))
    require(np.all(np.any(h,axis=0)),'vanishing circle denominator')
    hq = frobenius(h)
    def diff(z):
        return mul(frobenius(z),h)^mul(z,hq)
    target,left,right = diff(a),diff(d)^mul(h,hq),diff(v)
    b = np.zeros(len(masks),dtype='u2')
    c = b.copy()
    done = np.zeros(len(masks),dtype=bool)
    for i,j in combinations(range(4),2):
        det = table[left[i],right[j]] ^ table[left[j],right[i]]
        use = (det!=0)&(~done)
        scale = inv[det[use]]
        b[use] = table[scale,(table[target[i],right[j]]^table[target[j],right[i]])[use]]
        c[use] = table[scale,(table[left[i],target[j]]^table[left[j],target[i]])[use]]
        done |= use
    require(done.all(),'degenerate linear system in this census')
    found = []
    profiles = Counter()
    for i in np.flatnonzero((b!=0)&np.all(target==(table[b,left]^table[c,right]),axis=0)):
        mask,tau,cc = int(masks[i]),int(b[i]),int(c[i])
        P = unpack(mask,ring,sc)
        Y = A+sc[tau]*D+sc[cc]*V
        beta = Y*H.inverse_mod(P)%P
        norm = beta*(beta+sc[tau])%P
        require(norm.degree()<=0 and beta.pow_mod(Q,P)+beta==sc[tau],'incorrect trace or norm')
        if norm[0]==sc[cc]:
            continue
        quotient,rem = divmod(Y*Y+sc[tau]*Y*H+norm[0]*H*H,P)
        require(rem.is_zero(),'target does not divide the compact product')
        factors = quotient.factor()[1]
        profile = tuple(sorted(z.degree() for z,e in factors for _ in range(e)))
        profiles[profile] += 1
        if profile==(2,2,2,2):
            found.append((mask,tau,bits(norm[0]),cc))
    expected_profiles = {(2,6):84, (8,):57, (2,2,4):51, (4,4):24, (2,2,2,2):7}
    require(len(masks)==218851 and profiles==expected_profiles and
            found==[(int(r['mask'],16),r['trace'],r['norm'],r['c']) for r in rows],
            'incorrect nonreal circle census')
    print(f'{sum(profiles.values())} circles through {len(masks)} tested quartics, {len(found)} with calibrated remainders.')


def verify(args):
    rows = json.loads(RECEIPT.read_text())
    if args.terms:
        search(args.terms,rows)
    masks = args.masks.read_bytes()
    coords = args.coordinates.read_bytes()
    require(sha256(masks).hexdigest()==read_record(True)['square_sha256']['masks'] and
            sha256(coords).hexdigest()=='61c03737e2f888bf8ac897e5d4a5c876f1fb147fcce74df8bd19ed720eefeabe',
            'incorrect pencil coordinates')
    positions = {m:i for i,(m,) in enumerate(struct.iter_unpack('<Q',masks))}
    scalar_rows = {s:i for i,(s,) in enumerate(struct.iter_unpack('<I',labels()))}
    logs = cofactor_exponents(DATA/'degree-1229-height-two-cofactor.h2log')
    all_logs = decode_archive(args.cofactor_logs,b'SCFA',N) if args.cofactor_logs else None
    model, = [r for r in load_json('degree-1229-frobenius-models.json') if r['q']==Q]
    binary = polynomial(int(model['modulus_hex'],16))
    anchor, = [r for r in load_json('degree-1229-height-two-gauss-bridge.json')['elements'] if r['name']=='W0']
    w0 = int(anchor['power_basis_hex'],16)
    base = polynomial(w0).pow_mod(KNOWN,binary)
    with TemporaryDirectory() as scratch:
        s = Path(scratch)
        (s/'masks').write_bytes(b''.join(struct.pack('<Q',int(row['mask'],16)) for row in rows))
        header = [*model_parameters(model,(6,246)),w0,*PRIMES]
        subprocess.run([args.backend.resolve(),'--targets',s/'masks',s/'coords',s/'flags'],
                       input=' '.join(map(str,header))+'\n',text=True,check=True)
        original, flags = (s/'coords').read_bytes(), (s/'flags').read_bytes()
    require(len(original)==160*len(rows) and flags==bytes(1+len(rows)),'unexpected primary tests')

    const = json.loads(gzip.decompress((DATA/'degree-1229-height-two-models.json.gz').read_bytes()))
    theta = element(const['constant_generator_in_quadratic_extension'])
    sc = [binary_polynomial(i,K)(theta) for i in range(Q)]
    restrict = {bits(z):i for i,z in enumerate(sc)}
    f,g,A,H,D,V = circle_basis(K,sc)
    def mask(poly):
        return sum(restrict[bits(a)]<<(10*i) for i,a in enumerate(poly.monic()))
    def scalar_id(z):
        return scalar_rows[Q*restrict[bits(z+z**Q)]+restrict[bits(z**(Q+1))]]
    recovered = {}
    for i,row in enumerate(rows):
        m,tau,cc = int(row['mask'],16),sc[row['trace']],sc[row['c']]
        beta = min((z for z,_ in (T*T+tau*T+sc[row['norm']]).roots()),key=bits)
        require(beta+beta**Q==tau and beta**(Q+1)!=cc,'incorrect nonreal circle')
        J = A+beta*H+tau*D+cc*V
        target = K([sc[(m>>(10*j))%Q] for j in range(5)])
        rest,rem = divmod(J*conjugate(J),target)
        require(rem.is_zero() and sorted(p.degree() for p,_ in target.factor()[1])==[2,2],
                'incorrect compact target')
        compact = rest.roots()
        require(len(compact)==8 and sum(e for _,e in compact)==8,'compact remainder is not split over k')
        # Each conjugate pair of roots contributes one quadratic B-place.
        other = [scalar_id(z) for z,_ in compact if bits(z)<bits(z**Q)]
        require(len(other)==4,'unexpected real compact root')
        offset = -2-Q*sum(logs[j] for j in other)
        circle = (T**(Q+1)+beta*T+beta**Q*T**Q+cc).roots()
        require(len(circle)==Q+1,'invalid source circle')
        cols = Counter()
        for t,multiplicity in circle:
            require(multiplicity==1,'repeated circle parameter')
            for factor,e in (f+t*g).factor()[1]:
                if factor.degree()==1:
                    offset += e*logs[scalar_id(factor[0])]
                else:
                    require(factor.degree()==2,'invalid source degree')
                    cols[positions[mask(factor*conjugate(factor))]] += e
        value = polynomial(int.from_bytes(original[160*i:160*(i+1)],'little'))
        product = polynomial(1)
        for j,e in cols.items():
            z = polynomial(int.from_bytes(coords[160*j:160*(j+1)],'little'))
            product = product*z.pow_mod(e,binary)%binary
        unit, inverse, _ = product.xgcd(binary)
        require(unit.is_one(), 'zero source product')
        multiplier = value.pow_mod(Q,binary)*inverse%binary
        require(multiplier.pow_mod(KNOWN,binary)==base.pow_mod(offset%COFACTOR,binary),
                'scalar offset failed independent field powering')
        require(gcd(offset,COFACTOR)==1 and all(not multiplier.pow_mod(GROUP//p,binary).is_one() for p in PRIMES),
                'compact scalar multiplier is not primitive')
        if all_logs is not None:
            log = (offset+sum(e*all_logs[j] for j,e in cols.items()))*pow(Q,-1,COFACTOR)%COFACTOR
            require(base.pow_mod(log,binary)==value.pow_mod(KNOWN,binary),'recovered quartic log failed')
            recovered[hex(m)] = str(log)
            print(f'{m:#x} cofactor logarithm {log}, exact group index {gcd(log,COFACTOR)}')
        print(f'{m:#x} uses {len(cols)} pencil columns. Four prime tests and primitive scalar multiplier verified.')
    if args.output:
        args.output.write_text(json.dumps(recovered,indent=2)+'\n')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend',type=Path)
    parser.add_argument('masks',type=Path)
    parser.add_argument('coordinates',type=Path)
    parser.add_argument('--terms',type=Path,nargs=2,metavar=('SEPTIC','DEGREE_TEN'))
    parser.add_argument('--cofactor-logs',type=Path)
    parser.add_argument('--output',type=Path,help='save verified individual cofactor logarithms')
    args = parser.parse_args()
    if args.output and not args.cofactor_logs:
        parser.error('--output requires --cofactor-logs')
    verify(args)
