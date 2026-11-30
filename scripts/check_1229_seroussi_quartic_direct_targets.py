"""Test all prescribed degrees 6, 8 and 12 in the two original sparse-root orbits.

Compile scripts/check_1229_height_two_sparse_pencils.cpp with C++17,
-O3 -march=native -lntl -lgmp and pass the executable as the sole argument.
The replay also reconstructs the signed first-level terms of the two private
P44 compacts and the denominator sextic of the shift-275 fraction. It requires
python-flint 0.9.0, NumPy and SymPy. --export PATH writes the five-column TSV
(group, Frobenius shift or zero for a private equation, degree, mask, weight).
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from check_1229_height_two import binary_polynomial
from check_1229_height_two_place_halves import require, unpack
from check_1229_height_two_seroussi_complement import frobenius
from check_1229_seroussi_large_places import packed, read_model
from check_1229_seroussi_private_compacts import extend, relation
from check_1229_seroussi_quartic_root_incidence import QuarticGeometry
from check_factor_base import DATA
from period_coordinate import CANDIDATES

DEGREES = (6,8,12)
PINS = {
    'seroussi': ((212,143,111),'5d4fc58f8a75bcf739de9e18bdfafe15c3d340695b01de2bcb638d695af09675'),
    'product': ((209,151,99),'65e2f39bc553a62d920a1d4d61cdddbd4b636bf8d973de560fe3e6858acb8242'),
    'D0': ((343,281,181),'408f1bb573eaf80654795a5e85b4ee6f7d419f74383a7ecbc1074525de8edcd6'),
    'D1': ((317,260,176),'558b3db0dc4b4516b5dc46886482cf44864543dab1a11da234d590d99df8b827'),
}


def orbit(backend, model, name):
    header = [int(model['relative_modulus_packed_hex'],16),int(model['sparse_root_hex'][name],16),
              *CANDIDATES[name]]
    native = subprocess.run([backend,'quartic-targets'],input=' '.join(map(str,header))+'\n',
                            text=True,capture_output=True,check=True)
    rows = sorted(tuple(map(int,line.split())) for line in native.stdout.splitlines())
    shifts = {j for j,d,m,e in rows}
    require(len(shifts)==(395 if name=='seroussi' else 385) and min(shifts)>=0 and max(shifts)<1229
            and all(e==1 for j,d,m,e in rows),'incorrect literal multiplicities or shifts')
    return rows


def denominator_sextic(model,field,scalars):
    ring = field.context()
    root = binary_polynomial(int(model['sparse_root_hex']['seroussi'],16),ring)%field
    quartic, = [v for v in json.loads((DATA/'degree-1229-height-two-sparse-pencils.json').read_text())
                if (v['u'],v['v'],v['root'],v['j'])==(6,246,'seroussi',643)]
    S,rem = divmod(frobenius(root,643,ring,field),ring([scalars[i] for i in quartic['p']]))
    require(rem.is_zero() and S.degree()==1224,'incorrect literal complement')
    value = frobenius(S,275,ring,field)
    a,b,c,d = field,value,ring.zero(),ring.one()
    while b.degree()>1220:
        q,r = divmod(a,b)
        a,b,c,d = b,r,d,c+q*d
    require((value*d)%field==b and b.gcd(d).is_one() and d.degree()==8,'incorrect shift-275 fraction')
    rows = [(275,p.degree(),packed(p),-e) for p,e in d.factor()[1] if p.degree() in DEGREES]
    require(rows==[(275,6,0x15d0acfba70138f2,-1)],'incorrect signed degree-six denominator factor')
    return rows


def check(backend,export):
    model,field,scalars,_,_ = read_model()
    geometry = QuarticGeometry()
    # Three independently published positive controls, one for each prescribed degree.
    controls = ((2158179713173148181,[0,1,1,105]),
                (1303087615089279493672528,[0,1,602113,0]),
                (2266823063907231014400483155804930386,[0,1,602113,453632]))
    for m,circle in controls:
        answer = geometry.lookup(m)
        require(answer is not None and answer[0]==circle and m in answer[1],'positive incidence failed')

    groups = {name:orbit(backend,model,name) for name in ('seroussi','product')}
    require((457,6,0x14d254bbb8d376f5,1) in groups['seroussi'],'missing literal shift-457 sextic')
    extension = extend(scalars)
    private = json.loads((DATA/'degree-1229-seroussi-private-compacts.json').read_text())
    for i,row in enumerate(private):
        parent = unpack(int(row['target'],16),field.context(),scalars)
        terms,scalar = relation(row,parent,field,scalars,extension)
        signed = ''.join(f'{m} {e}\n' for m,e in sorted(terms.items()))
        require(sha256(signed.encode()).hexdigest()==row['signed_sha256'] and scalar==row['scalar'],
                'incorrect signed private pencil')
        groups[f'D{i}'] = sorted((0,(m.bit_length()-1)//10,m,e) for m,e in terms.items()
                                 if (m.bit_length()-1)//10 in DEGREES)
    groups['denominator'] = denominator_sextic(model,field,scalars)
    seen = set()
    for name,rows in groups.items():
        counts = Counter(d for j,d,m,e in rows)
        if name in PINS:
            profile,digest = PINS[name]
            stream = ''.join(f'{j} {d} {m} {e}\n' for j,d,m,e in rows)
            require(tuple(counts[d] for d in DEGREES)==profile and
                    sha256(stream.encode()).hexdigest()==digest,'incorrect ordered target set: '+name)
        for j,d,m,e in rows:
            require(m not in seen and (m.bit_length()-1)//10==d,'duplicate mask or incorrect degree')
            seen.add(m)
            require(geometry.lookup(m) is None,f'quartic-root circle found for {name} {j} {m:#x}')
        print(f'{name}: {len(rows)} places, {dict(sorted(counts.items()))}, zero matches.',flush=True)
    require(len(seen)==2484,'incorrect total number of prescribed places')
    if export:
        export.write_text(''.join(f'{name}\t{j}\t{d}\t{m}\t{e}\n' for name,rows in groups.items()
                                  for j,d,m,e in rows))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend',type=Path)
    parser.add_argument('--export',type=Path)
    args = parser.parse_args()
    check(args.backend.resolve(),args.export)
