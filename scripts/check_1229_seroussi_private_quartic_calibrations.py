"""Verify two individual private-branch quartic logs and a translation-fixed circle.

Build scripts/check_1229_height_two_norm_bank.cpp with C++17, -O3 -march=native
-lntl -lgmp and pass the executable. Requires NumPy, SymPy and python-flint 0.9.
The signed private first-level supports are regenerated from the published pencils.
"""
import argparse
from hashlib import sha256
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import struct
import subprocess

import numpy as np

from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_place_halves import unpack
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_degree_ten import BASE_LOGS, native_checks
from check_1229_seroussi_eleven_circle_logs import logarithms, search
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import Q, packed, read_model
from check_1229_seroussi_private_compacts import extend, relation
from check_1229_seroussi_quartic_root_incidence import QuarticGeometry, canonical, determinant
from check_1229_seroussi_quartic_root_lines import Pencil
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


class TranslationQuartics(QuarticGeometry):
    """Use the identity coordinate y=X on the quartic line y^(q^2)=y+1."""
    def __init__(self):
        super().__init__()
        x = self.polys.gen()
        self.num_u,self.den_u = self.polys([self.base[6]]),x*x+x+self.base[246]
        self.num_v,self.den_v = x,self.polys.one()

    def private_incidence(self,mask):
        poly = unpack(mask,self.polys,self.base)
        roots = poly.roots()
        require(len(roots)==4,'incorrect quartic splitting')
        v = roots[0][0]
        u = self.base[6]/(v*v+v+self.base[246])
        points = []
        for _ in range(4):
            points.append((u,v))
            u,v = 1+v.frobenius(10),u.frobenius(10)
        for (u,v),(w,z) in combinations(points,2):
            if (u==w)!=(v==z):
                return None
        triple = next((p for p in combinations(points,3) if len({self.encode(u) for u,v in p})==3),None)
        require(triple is not None,'private target needs an underdetermined projectivity test')
        eq = [[u,self.field.one(),u*v,v] for u,v in triple]
        matrix = canonical([determinant(*(r[:i]+r[i+1:] for r in eq)) for i in range(4)])
        a,b,c,d = matrix
        if a*d==b*c or any(a*u+b!=(c*u+d)*v for u,v in points) or not self.descends(matrix):
            return None
        return self.compact_row(matrix,mask)


def translation_log(pencil,params,logs,index):
    """Sum the 1025 scalar logarithms obtained by the Artin--Schreier quotient."""
    a,g,gb,c = params
    k = pencil.field
    require(a==1 and gb==k.bar(g) and c<Q,'expected a finite nonsingular circle')
    unit = np.flatnonzero(k.norm(np.arange(Q*Q,dtype=np.int64))==1)
    sqrt = np.zeros(Q,dtype=np.int64)
    sqrt[k.squares] = np.arange(Q)
    pts = k.bar(g)^k.mul(unit,sqrt[int(k.norm(np.int64(g)))^c])
    require(len(np.unique(pts))==Q+1 and np.all((k.norm(pts)^k.mul(g,pts)^k.mul(gb,k.bar(pts))^c)==0),
            'incorrect finite projective source')
    # For y=tau+s, y^2+y=z and the monic B-quartic is h^2+trace(z)h+norm(z+[246]).
    z = k.square(pts)^pts^pencil.eta
    linear = z^k.bar(z)
    constant = k.norm(z^246)
    require(np.all((linear>0)&(linear<Q)&(constant>0)),'incorrect source quartic')
    t = pencil.table[pencil.table[6,linear],k.inverses[constant]]
    n = pencil.table[pencil.table[6,6],k.inverses[constant]]
    invq = pow(Q,-1,COFACTOR)
    total = sum((logs[index[int(trace)*Q+int(norm)]]-1)*invq for trace,norm in zip(t,n))
    return (total-2)*invq%COFACTOR


def private_indices(backend,model,old,rec,binary,w0):
    # This second native call checks the parents' original coordinates using
    # their small prime logarithms. Their cofactor logarithms are unknown.
    small = PRIMES[0]
    header = [int(model['binary_modulus_hex'],16),mask_of(binary),
              int(model['constant_generator_hex'],16),int(model['certified_generator_hex'],16),
              mask_of(w0),small,*PRIMES,2]
    rows = [header]
    for i,(prior,pivot,parent) in enumerate(zip(old,rec['ordinary'],rec['parents'],strict=True)):
        y = polynomial(int(parent['coordinate'],16)).pow_mod(Q**3,binary)
        rows.append([int(prior['target'],16),int(parent['coordinate'],16),parent['log_36871']])
        offsets = [(polynomial(1),0),
                   (polynomial(int(prior['coordinate'],16)),int(prior['cofactor'])),
                   (polynomial(int(pivot['updated_coordinate'],16)),int(pivot['updated_log']))]
        if i==1:
            extra = rec['translation']
            offsets.append((polynomial(int(extra['updated_coordinate'],16)),int(extra['updated_log'])))
        require(all(gcd(a-b,COFACTOR)==1 for (_,a),(_,b) in combinations(offsets,2)),
                'nonunit difference between two normalized residual offsets')
        for multiplier,_ in offsets:
            residual = y*multiplier.xgcd(binary)[1]%binary
            require(all(residual.pow_mod(GROUP//p,binary)!=1 for p in PRIMES),
                    'private residual loses a known primary component')
    subprocess.run([backend.resolve()],input='\n'.join(' '.join(map(str,r)) for r in rows)+'\n',
                   text=True,check=True)


def check(backend):
    old = json.loads((DATA/'degree-1229-seroussi-private-compacts.json').read_text())
    rec = json.loads((DATA/'degree-1229-seroussi-private-quartic-calibrations.json').read_text())
    model,ext,sc,_,_ = read_model()
    ring = ext.context()
    extension = extend(sc)
    pencil,geometry = Pencil(),TranslationQuartics()
    ordinary,translated = [],[]
    for i,r in enumerate(old):
        terms,scalar = relation(r,unpack(int(r['target'],16),ring,sc),ext,sc,extension)
        text = ''.join(f'{m} {e}\n' for m,e in sorted(terms.items()))
        require(sha256(text.encode()).hexdigest()==r['signed_sha256'] and scalar==r['scalar'],
                'incorrect incoming signed private equation')
        places = sorted((m,e) for m,e in terms.items() if m.bit_length()==41)
        require(len(places)==(533,504)[i],'incorrect private quartic support')
        batch = np.array(places,dtype=[('mask','<u8'),('weight','<i8')])
        rows = search(batch,ring,sc,pencil.table,pencil.field.inverses)
        row, = rows
        ordinary.append(row)
        for m,e in places:
            match = geometry.private_incidence(m)
            if match:
                translated.append((i,m,e,*match))
    expected = [[int(r['mask'],16),1,*r['circle']] for r in rec['ordinary']]
    require(ordinary==expected,'incorrect individually calibrated private quartics')
    single_logs = logarithms(ordinary)
    tr = rec['translation']
    target = int(tr['target'],16)
    factors = [int(v,16) for v in tr['compact_factors']]
    require(translated==[(1,target,1,tr['circle'],factors)] and factors.count(target)==1,
            'incorrect translation-fixed incidence')
    logs = cofactor_exponents(BASE_LOGS)
    index = {v:j for j,(v,) in enumerate(struct.iter_unpack('<I',labels()))}
    exponent = translation_log(pencil,tr['circle'],logs,index)
    require(exponent==int(tr['cofactor_log']),'incorrect translation-fixed circle sum')
    compact = ring.one()
    for m in factors:
        compact *= unpack(m,ring,sc)
    original = {packed(compact):(int(tr['coordinate'],16),exponent)}
    binary,w0 = binary_field()

    def updated(source,z,e,row):
        initial = polynomial(int(source[0],16))
        result = initial*z.pow_mod(Q*Q,binary)%binary
        value = (int(source[1])+Q*Q*e)%COFACTOR
        require(result==polynomial(int(row['updated_coordinate'],16)) and value==int(row['updated_log'])
                and gcd(value,COFACTOR)==1 and result.pow_mod(KNOWN,binary)==w0.pow_mod(KNOWN*value,binary)
                and all(result.pow_mod(GROUP//p,binary)!=1 for p in PRIMES),'incorrect updated primitive multiplier')

    for row,prior,e in zip(rec['ordinary'],old,single_logs,strict=True):
        m,coord = int(row['mask'],16),int(row['coordinate'],16)
        require(e==int(row['log']) and gcd(e,COFACTOR)==1,'incorrect individual quartic log')
        original[m] = coord,e
        updated((prior['coordinate'],prior['cofactor']),polynomial(coord),e,row)
    prior = rec['ordinary'][1]
    require(gcd(exponent,COFACTOR)==1,'translation compact loses a cofactor prime')
    updated((prior['updated_coordinate'],prior['updated_log']),polynomial(int(tr['coordinate'],16)),exponent,tr)
    native_checks(backend,model,original)
    private_indices(backend,model,old,rec,binary,w0)
    print('Two primitive individual quartics, one primitive three-quartic product and three primitive updated multipliers.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('norm_backend',type=Path)
    check(parser.parse_args().norm_backend)
