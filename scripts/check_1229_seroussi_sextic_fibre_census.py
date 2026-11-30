"""Check the nonreal fibre system for the j=275 Seroussi sextic.

Use CPython 3.11, NumPy and python-flint 0.9.0 with the same C++ backend as
check_1229_seroussi_cubic_fibre_system.py. This census generates 11 MB of
scratch. It factors twelve complete source and compact polynomials separately.
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess

import numpy as np

from check_1229_height_two import CERTIFICATE, binary_polynomial
from check_1229_height_two_norm_pairs import labels, require
from check_1229_hermitian_descent import K, Q, T, bits, element, matrix, pencil
from check_1229_seroussi_sextic_descent import RECEIPT, conjugate
from check_degree_1229 import GROUP
from check_factor_base import DATA, polynomial


def check(backend, work, threads):
    work.mkdir(parents=True,exist_ok=True)
    subprocess.run([backend.resolve(),'--sextic-census',work],check=True,
                   env={**os.environ,'OMP_NUM_THREADS':str(threads)})
    for name,digest in [
            ('circles','038e93b54282d625ce10e967c49df28cd8c888ba238f2fe46bcb87a95237cce2'),
            ('masks','03e97211582725beb09192fa9590588ea8496b878522e7d6015265a0ddf757e4')]:
        require(sha256((work/('sextic.'+name)).read_bytes()).hexdigest()==digest,
                f'incorrect {name} census')

    theta = element(json.loads(gzip.decompress(CERTIFICATE.read_bytes()))['constant_generator_in_quadratic_extension'])
    base = [binary_polynomial(i,K)(theta) for i in range(Q)]
    restrict = {bits(v):i for i,v in enumerate(base)}
    u,h = base[6],T*T+T+base[246]
    omega = min((z for z,_ in h.roots()),key=bits)

    def relative(v):
        return base[v%Q]+omega*base[v//Q]

    def native(v):
        b = v+v**Q
        return restrict[bits(v+omega*b)] + Q*restrict[bits(b)]

    actual = json.loads(RECEIPT.read_text())['sextic']
    target = K([element(c) for c in actual['relative_factor']])
    packed = sum(restrict[bits(c)] << (10*i) for i,c in enumerate(target*conjugate(target)))
    require(target.is_irreducible() and packed==int(actual['target_mask'],16), 'wrong sextic')
    mat = matrix([element(c) for c in [353794,124472,351281,538120,612448,667114]])
    f,g = (K([r[i] for r in mat]) for i in (0,1))
    require([native(v) for p in (f,g) for v in p]==[804,121888,56049,121943,610,487862]
            and f.gcd(g).is_one() and mat[0][0]*mat[1][1]!=mat[0][1]*mat[1][0],
            'wrong primary pencil columns')
    # Distinct pencils meet at a single B-rational projective quadratic.
    # Its normalized coefficients lie in B, so it splits over k.
    minor = [f[(i+1)%3]*g[(i+2)%3]+f[(i+2)%3]*g[(i+1)%3] for i in range(3)]
    require(any(minor[i]*minor[j]**Q != minor[j]*minor[i]**Q
                for i in range(3) for j in range(i)), 'pencil is defined over B')
    require(not (f.derivative()*g+f*g.derivative()).is_zero() and g.is_irreducible(),
            'inseparable map or split fibre at infinity')
    J = sum((entry*u**i*h**(2-i)*T**j for i,r in enumerate(mat) for j,entry in enumerate(r)),K.zero())
    residual,rem = divmod(J,target)
    require(rem.is_zero() and residual.degree()==3 and len(residual.roots())==3,
            'incorrect split compact residual')
    masks = {int(v):i for i,v in enumerate(np.fromfile(work/'sextic.masks','<u8'))}
    small = np.frombuffer(gzip.decompress((DATA/'degree-1229-height-two-radon-36871.bin.gz').read_bytes()),'<u2')
    bank = {v:i for i,(v,) in enumerate(struct.iter_unpack('<I',labels()))}

    def scalar(z):
        return bank[Q*restrict[bits(z+z**Q)]+restrict[bits(z**(Q+1))]]

    def quartic(p):
        return masks[sum(restrict[bits(c)]<<(10*i) for i,c in enumerate(p*conjugate(p)))]

    weights,columns = Counter({0:-2}),Counter()
    for z,m in residual.roots():
        weights[scalar(z)] -= Q*m
    for a in pencil(mat):
        for p,m in a.factor()[1]:
            if p.degree()==1:
                weights[scalar(p[0])] += m
            else:
                require(p.degree()==2,'wrong source factor')
                columns[quartic(p)] += m
    target_columns = np.array(sorted(columns),'<u4')
    require(len(columns)==483 and set(columns.values())=={1}
            and sha256(target_columns.tobytes()).hexdigest()=='5210b8371a2bd0abbb4eb9d7897fe3333bc05dbcd4520c38cf3989852045d601',
            'wrong 483 prescribed quartics')
    prime,exponent = 36871,16279
    field = polynomial(int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'],16))
    w0, = [r for r in json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())['elements']
           if r['name']=='W0']
    anchor = polynomial(int(w0['power_basis_hex'],16)).pow_mod(GROUP//prime,field)
    sextic = polynomial(int(actual['target_coordinate'],16)).pow_mod(GROUP//prime,field)
    offset = sum(c*int(small[j]) for j,c in weights.items())%prime
    require(anchor!=1 and anchor.pow_mod(exponent,field)==sextic and offset==28942
            and (Q*exponent-offset)%prime==11933,'original-field prime projection failed')

    def pull(p):
        return sum((v*u**i*h**(2-i) for i,v in enumerate(p)),K.zero())

    ff,gg,fb,gb = pull(f),pull(g),conjugate(f),conjugate(g)
    tags = np.fromfile(work/'sextic.circles','<u4')
    for i in np.random.default_rng(615042).choice(len(tags),12,replace=False):
        tag = int(tags[i])
        b,c = relative(tag>>10),base[tag%Q]
        compact = ff*fb+b*ff*gb+b**Q*gg*fb+c*gg*gb
        roots = compact.roots()
        require(compact.degree()==6 and len(roots)==6 and all(h(z)!=0 and g(u/h(z))!=0 and gb(z)!=0 for z,_ in roots),
                'invalid sextic compact')
        circle = (T**(Q+1)+b*T+b**Q*T**Q+c).roots()
        require(len(circle)==Q+1,'invalid sextic source circle')
        for t,_ in circle:
            for p,m in (f+t*g).factor()[1]:
                if p.degree()==2:
                    quartic(p)
    print('1,510,365 oriented circles, 524,287 quartic fibres, 483 distinct prescribed terms.')
    print('12 independently checked source/compact pairs; original sextic log 16279, offset 28942, sum 11933 modulo 36871.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend',type=Path,required=True)
    parser.add_argument('--work-dir',type=Path,required=True)
    parser.add_argument('--threads',type=int,default=4)
    args = parser.parse_args()
    require(args.threads>0,'positive thread count required')
    check(args.backend,args.work_dir,args.threads)
