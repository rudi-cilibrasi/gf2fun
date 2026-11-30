"""Reproduce the prescribed cubic's numerical calibration and projected rank.

First run check_1229_seroussi_cubic_fibre_system.py in the same work directory.
The CPU replay uses CPython 3.11, NumPy and python-flint 0.9.0.
--cpu N generates N moment pairs via the native builder and certifies its
N/2 leading Hankel minor. --cuda generates the complete sequence with CuPy
and restartable checkpoints, then certifies rank and recovers the target.
--sequence can certify an independently generated stream. The modulus is 36871.
"""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess

import numpy as np

from check_1229_height_two_norm_pairs import require
from check_1229_seroussi_cubic_fibre_system import PRIME, RECORD
from phase2_minpoly import half_gcd_minpoly

DIMENSION = 262144
KERNEL = Path(__file__).with_name('height_two_cofactor')/'cubic_fibre_prime.cu'


def generate(work, prefix):
    from check_low_tap_frobenius import cuda_packages

    cp,_ = cuda_packages()
    def load(name):
        return np.fromfile(work/name,'<u4')
    ptr,cols,diagonal,rhs,probe,target = [cp.asarray(load(name)) for name in
        ['sq.ptr','sq.col','sq.diag','sq.rhs','sq.probe','target.cols']]
    x = (rhs.astype(cp.uint64)*diagonal%PRIME).astype('u4')
    y = cp.empty_like(x)
    module = cp.RawModule(code=KERNEL.read_text())
    multiply,dot,finish = [module.get_function(name) for name in ['mul','dot','finish']]
    partial = cp.empty(256,'u4')
    result = cp.empty(2048,'u4')

    def step(j, v, nxt):
        dot((256,),(256,),(probe,v,partial))
        finish((1,),(256,),(partial,target,v,result,np.int32(j)))
        multiply((DIMENSION//8,),(256,),(ptr,cols,diagonal,v,nxt))

    for j in range(len(prefix)):
        step(j,x,y)
        x,y = y,x
    require(np.array_equal(result[:2*len(prefix)].get().reshape(-1,2),prefix),'CUDA disagrees with CPU prefix')
    state,stream = work/'pilot.state', work/'pilot.stream'
    if state.exists():
        saved = load('pilot.state')
        j = int(saved[0])
        require(len(saved)==DIMENSION+1 and saved[1:].max()<PRIME and 0<=j<=2*DIMENSION
                and stream.stat().st_size>=8*j, 'invalid checkpoint')
        x.set(saved[1:])
    else:
        j = 0
        x = (rhs.astype(cp.uint64)*diagonal%PRIME).astype('u4')
    with stream.open('r+b' if stream.exists() else 'w+b') as out:
        out.truncate(8*j)
        out.seek(0,2)
        while j<2*DIMENSION:
            count = min(1024,2*DIMENSION-j)
            for k in range(count):
                step(k,x,y)
                x,y = y,x
            out.write(result[:2*count].get().astype('<u4').tobytes())
            out.flush()
            os.fsync(out.fileno())
            j += count
            temp = work/'pilot.state.tmp'
            temp.write_bytes(struct.pack('<I',j)+x.get().astype('<u4').tobytes())
            temp.replace(state)
            print(f'{j}/{2*DIMENSION} moment pairs',flush=True)
    return stream


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work-dir',type=Path,required=True)
    parser.add_argument('--backend',type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument('--cpu',type=int,metavar='COUNT')
    action.add_argument('--cuda',action='store_true')
    action.add_argument('--sequence',type=Path)
    parser.add_argument('--threads',type=int,default=4)
    args = parser.parse_args()
    work = args.work_dir
    record = json.loads(RECORD.read_text())
    rng = np.random.default_rng(12292061)
    rng.integers(1,PRIME,DIMENSION,dtype=np.uint32).astype('<u4').tofile(work/'sq.diag')
    rng.integers(0,PRIME,DIMENSION,dtype=np.uint32).astype('<u4').tofile(work/'sq.probe')
    if args.cpu is not None:
        require(args.backend and 32<=args.cpu<=2*DIMENSION and args.cpu%2==0 and args.threads>0,
                'CPU test needs the builder, positive threads and an even moment count >=32')
        subprocess.run([args.backend.resolve(),'--moments',work,str(args.cpu)],check=True,
                       env={**os.environ,'OMP_NUM_THREADS':str(args.threads)})
        path = work/'cpu-moments.bin'
    elif args.cuda:
        path = generate(work,record['prefix'])
    else:
        path = args.sequence
    moments = np.fromfile(path,'<u4').reshape(-1,2)
    require(32<=len(moments)<=2*DIMENSION and not len(moments)%2 and moments.max()<PRIME
            and moments[:32].tolist()==record['prefix'],'incorrect length, residue or checked prefix')
    n = len(moments)//2
    coeff = half_gcd_minpoly(moments[:,0].tolist(),PRIME,certify_rank=True)
    require(len(coeff)==n+1,'projected minor has insufficient degree')
    print(f'Nonsingular Hankel minor of order {n}, recurrence constant {coeff[0]}.')
    if n==DIMENSION:
        cubic_sum = -int(np.dot(moments[:n,1].astype('i8'),np.asarray(coeff[1:],dtype='i8')))*pow(coeff[0],-1,PRIME)%PRIME
        target = json.loads((work/'target.json').read_text())
        cubic_log = (2*cubic_sum+target['offset'])*pow(2048,-1,PRIME)%PRIME
        require(cubic_sum==record['sum_36871'] and cubic_log==record['log_36871'],
                'recovered cubic disagrees with direct original-field power')
        print(f'Target functional {cubic_sum}; original cubic logarithm {cubic_log} modulo {PRIME}.')


if __name__ == '__main__':
    main()
