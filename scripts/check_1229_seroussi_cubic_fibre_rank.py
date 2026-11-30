"""Reproduce the prescribed cubic's numerical calibration and projected rank.

Use --published for a CPU-only replay of the archived repaired recurrence
and target sum. The replay uses CPython 3.11, NumPy, SymPy and python-flint 0.9.0.

To regenerate moments, first run check_1229_seroussi_cubic_fibre_system.py
in the same work directory.
--cpu N generates N moment pairs via the native builder and certifies its
N/2 leading Hankel minor. --cuda generates the complete sequence with CuPy
and restartable checkpoints, then certifies rank and recovers the target.
--sequence can certify an independently generated stream. Add --quartic-stream
FILE to save (or verify) the 241 individual coordinate projections. The
complete optional stream needs 120.5 MiB of disk. The modulus is 36871.
Use --repaired with the corrected matrix work directory. The original complete
stream certifies the exact rank loss caused by its 229 zero rows.
"""
import argparse
from contextlib import ExitStack
import gzip
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import struct
import subprocess

import numpy as np

from check_1229_height_two_norm_pairs import require
from check_1229_seroussi_cubic_fibre_system import PRIME, read_record
from check_1229_seroussi_cubic_fibre_values import PRIMARY
from check_factor_base import DATA
from phase2_minpoly import half_gcd_minpoly

DIMENSION = 262144
LEAVES = 241
LEAF_ROW_BYTES = 2*LEAVES
KERNEL = Path(__file__).with_name('height_two_cofactor')/'cubic_fibre_prime.cu'


def generate(work, prefix, quartic_stream=None):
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
    with ExitStack() as files:
        out=files.enter_context(stream.open('r+b' if stream.exists() else 'w+b'))
        if quartic_stream:
            saved_rows=min(j,DIMENSION)
            projections=cp.empty((1024,LEAVES),'u2')
            extra=files.enter_context(quartic_stream.open('r+b' if quartic_stream.exists() else 'w+b'))
            if quartic_stream.stat().st_size<LEAF_ROW_BYTES*saved_rows:
                extra.seek(0)
                first=(rhs.astype(cp.uint64)*diagonal%PRIME).astype('u4')
                second=cp.empty_like(first)
                for start in range(0,saved_rows,1024):
                    count=min(1024,saved_rows-start)
                    for k in range(count):
                        projections[k]=first[target]
                        multiply((DIMENSION//8,),(256,),(ptr,cols,diagonal,first,second))
                        first,second=second,first
                    extra.write(projections[:count].get().astype('<u2').tobytes())
                if j<=DIMENSION:
                    require(bool(cp.array_equal(x,first)),'quartic backfill disagrees with checkpoint')
            extra.truncate(LEAF_ROW_BYTES*saved_rows)
            extra.seek(0,2)
        out.truncate(8*j)
        out.seek(0,2)
        while j<2*DIMENSION:
            count = min(1024,2*DIMENSION-j)
            take=min(count,max(0,DIMENSION-j))
            for k in range(count):
                if quartic_stream and k<take:
                    projections[k]=x[target]
                step(k,x,y)
                x,y = y,x
            if quartic_stream and take:
                extra.write(projections[:take].get().astype('<u2').tobytes())
                extra.flush()
                os.fsync(extra.fileno())
            out.write(result[:2*count].get().astype('<u4').tobytes())
            out.flush()
            os.fsync(out.fileno())
            j += count
            temp = work/'pilot.state.tmp'
            temp.write_bytes(struct.pack('<I',j)+x.get().astype('<u4').tobytes())
            temp.replace(state)
            print(f'{j}/{2*DIMENSION} moment pairs',flush=True)
    return stream


def verify_quartic_projections(work, stream, coeff, cubic_sum, record):
    n = len(coeff)-1
    require(stream.stat().st_size==n*LEAF_ROW_BYTES,'wrong individual projection length')
    leaves=np.memmap(stream,mode='r',dtype='<u2',shape=(n,LEAVES))
    targets = np.fromfile(work/'target.cols','<u4')
    diag = np.fromfile(work/'sq.diag','<u4').astype('u8')
    v = diag*np.fromfile(work/'sq.rhs','<u4')%PRIME
    ptr = np.fromfile(work/'sq.ptr','<u4')
    cols = np.memmap(work/'sq.col',mode='r',dtype='<u4')
    second = [(int(diag[i])*int(v[cols[ptr[i]:ptr[i+1]]].sum()))%PRIME for i in targets]
    require(np.array_equal(leaves[0],v[targets]) and np.array_equal(leaves[1],second),
            'individual stream fails independent initial matrix product')
    if 'quartic_prime_stream_sha256' in record:
        with stream.open('rb') as source:
            require(file_digest(source,'sha256').hexdigest()==record['quartic_prime_stream_sha256'],
                    'incorrect individual projection digest')
    outputs=np.zeros(LEAVES,'i8')
    for start in range(0,n,1024):
        block=leaves[start:start+1024].astype('i8')
        weights=np.asarray(coeff[start+1:start+1+len(block)],dtype='i8')
        outputs=(outputs+weights@block)%PRIME
    outputs=-outputs*pow(coeff[0],-1,PRIME)%PRIME
    primary=gzip.decompress(PRIMARY.read_bytes())
    masks=np.fromfile(work/'sq.masks','<u8')[np.fromfile(work/'target.cols','<u4')]
    for i,(mask,log) in enumerate(zip(masks,outputs,strict=True)):
        at=8+164*i
        require(int(mask)==int.from_bytes(primary[at:at+6],'little') and
                int(log)==struct.unpack_from('<H',primary,at+160)[0],
                'individual projected norm disagrees with original-field power')
    require(int(outputs.sum())%PRIME==cubic_sum,'individual and summed projections differ')
    print('Recovered all 241 individual logarithms and matched every original-field control.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work-dir',type=Path)
    parser.add_argument('--backend',type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument('--cpu',type=int,metavar='COUNT')
    action.add_argument('--cuda',action='store_true')
    action.add_argument('--sequence',type=Path)
    action.add_argument('--published',action='store_true',help='verify the archived repaired moments on a CPU')
    parser.add_argument('--threads',type=int,default=4)
    parser.add_argument('--quartic-stream',type=Path)
    parser.add_argument('--repaired',action='store_true')
    args = parser.parse_args()
    work = args.work_dir
    if not args.published and work is None:
        parser.error('--work-dir is required for matrix or raw-sequence replay')
    if args.published and args.quartic_stream:
        parser.error('use --sequence and its matrix work directory for individual quartic verification')
    repaired = args.repaired or args.published
    record = read_record(repaired)
    if args.published:
        packed = gzip.decompress((DATA / record['packed_prime_moments']).read_bytes())
        require(len(packed) == 8*DIMENSION, 'incorrect archived moment count')
        moments = np.frombuffer(packed, '<u2').reshape(-1, 2).astype('<u4')
    else:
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
            path = generate(work,record['prefix'],args.quartic_stream)
        else:
            path = args.sequence
        moments = np.fromfile(path,'<u4').reshape(-1,2)
    require(32<=len(moments)<=2*DIMENSION and not len(moments)%2 and moments.max()<PRIME
            and moments[:32].tolist()==record['prefix'],'incorrect length, residue or checked prefix')
    n = len(moments)//2
    if n==DIMENSION and not repaired:
        rank = record['prime_rank']
        nonzero = int(np.count_nonzero(np.diff(np.fromfile(work/'sq.ptr','<u4'))))
        require(nonzero==rank['rank'] and n-nonzero==rank['zero_rows'],'wrong number of nonempty rows')
        coeff = half_gcd_minpoly(moments[1:2*nonzero+1,0].tolist(),PRIME,certify_rank=True)
        require(len(coeff)==nonzero+1 and coeff[0]==rank['constant']
                and sha256(np.asarray(coeff,'<u4').tobytes()).hexdigest()==rank['recurrence_sha256']
                and sha256(moments.astype('<u4').tobytes()).hexdigest()==rank['moments_sha256'],
                'incorrect shifted Hankel rank certificate')
        print(f'Original square has exact rank {nonzero}, with {n-nonzero} zero rows.')
        return
    coeff = half_gcd_minpoly(moments[:,0].tolist(),PRIME,certify_rank=True)
    require(len(coeff)==n+1,'projected minor has insufficient degree')
    print(f'Nonsingular Hankel minor of order {n}, recurrence constant {coeff[0]}.')
    if n==DIMENSION:
        cubic_sum = -int(np.dot(moments[:n,1].astype('i8'),np.asarray(coeff[1:],dtype='i8')))*pow(coeff[0],-1,PRIME)%PRIME
        offset = record['prime_offset'] if args.published else json.loads((work/'target.json').read_text())['offset']
        cubic_log = (2*cubic_sum+offset)*pow(2048,-1,PRIME)%PRIME
        require(cubic_sum==record['sum_36871'] and cubic_log==record['log_36871'],
                'recovered cubic disagrees with direct original-field power')
        print(f'Target functional {cubic_sum}; original cubic logarithm {cubic_log} modulo {PRIME}.')
        proof={'dimension':n,'constant':coeff[0],'sum':cubic_sum,'cubic':cubic_log,
               'moments_sha256':sha256(moments.astype('<u4').tobytes()).hexdigest(),
               'recurrence_sha256':sha256(np.asarray(coeff,'<u4').tobytes()).hexdigest()}
        if 'full_prime_rank' in record:
            require(proof==record['full_prime_rank'],'complete recurrence or moment digest differs from the archived result')
        if args.quartic_stream:
            verify_quartic_projections(work,args.quartic_stream,coeff,cubic_sum,record)
        if not args.published:
            (work/'rank-36871-checked.json').write_text(json.dumps(proof,indent=2)+'\n')


if __name__ == '__main__':
    main()
