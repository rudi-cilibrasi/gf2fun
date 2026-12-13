"""Recover both Seroussi branch cubic sets conditional on their complement.

Use the same --eleven and --fifteen input files as check_1229_cubic_planes.py.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

import numpy as np

from check_1229_cubic_planes import Q, generate, targets
from check_1229_seroussi_eleven_siblings import translate
from seroussi_cubic_pullback_graph import CubicPullbacks, pack


def masks(blocks, field):
    result = []
    mul = field.mul
    v = 713 ^ 879
    for t, pts in enumerate(blocks):
        a, b = np.divmod(pts, Q)
        c = mul[b, t] if t<Q else b
        result.append(pack(a^v, mul[a, v]^246^(b if t<Q else 0), mul[a, 246]^c))
    return np.concatenate(result)


def partition(eleven, fifteen):
    field = CubicPullbacks()
    left = targets(eleven, True)
    right = targets(fifteen, False)
    blocks = [np.union1d(a, b) for a,b in zip(left,right)]
    joint = masks(blocks, field)
    assert len(np.unique(joint)) == len(joint)
    # First use a pullback if neither of the other places is a target.
    outside = np.ones(Q**3, dtype=bool)
    outside[joint-Q**3] = False
    done = np.empty(len(joint), dtype=bool)
    for start in range(0,len(joint),1<<18):
        part = joint[start:start+(1<<18)]
        done[start:start+len(part)] = (outside[translate(part,3)-Q**3] &
                                       outside[field.image(part)-Q**3])
    cuts = np.cumsum([len(a) for a in blocks])
    rest = [a[~d] for a,d in zip(blocks,np.split(done,cuts[:-1]))]
    assert (len(joint),int(done.sum())) == (13586658,12953821)
    print('joint, pullbacks, remaining',len(joint),done.sum(),len(joint)-done.sum(),flush=True)
    return joint, done, rest


def recover(eleven, fifteen):
    joint, done, rest = partition(eleven, fifteen)
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/'planes'
        run(['g++','-std=c++17','-O3','-march=native','-fopenmp',
             Path(__file__).with_name('check_1229_cubic_planes.cpp'),'-o',exe],check=True)
        raw = check_output([exe],input=''.join(generate(rest)).encode())
    rows = [list(map(int, line.split())) for line in raw.splitlines()]
    assert len(rows)==1022 and sum(row[7] for row in rows)==len(joint)-done.sum()
    print('digest',sha256(raw).hexdigest())
    print('private rows, minimum',sum(row[10] for row in rows),min(row[11] for row in rows))
    assert sha256(raw).hexdigest() == 'c0c6f14d71ba41688911c3313a207bfc8bf8cc8ec107ed88b91fc64bb13f4a49'
    assert sum(row[10] for row in rows)==147351757 and min(row[11] for row in rows)==175


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--eleven', type=Path, required=True)
    parser.add_argument('--fifteen', type=Path, required=True)
    args = parser.parse_args()
    recover(args.eleven,args.fifteen)
