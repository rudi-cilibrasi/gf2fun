"""Prepare, run, restart or verify the literal Seroussi cubic cofactor projection.

Use CPython 3.11, NumPy, SymPy and python-flint 0.9.0. To verify the small
outputs on a CPU, supply the SCF2 archive and the cubic JSON:

    python3.11 scripts/check_1229_seroussi_cubic_fibre_cofactor.py --saved quartics-C.bin.gz cubic-log-C.json

Use --repaired for the published repaired-system receipts. With its work directory
and backend, --dual-forward FORWARD consumes the recurrence exported by
check_1229_dual_pade.py and the first N individual target frames.

The saved replay checks the sum, cubic offset equation, and all 242 powers in
the original binary field using the checked-in reference coordinates.
It also checks that the recorded recurrence constant is a unit.
The dual Padé checker reproduces the repaired rank certificate from the first
393216 paired moments.

For matrix recovery, first run
check_1229_seroussi_cubic_fibre_system.py in WORKDIR with
--cofactor data/degree-1229-height-two-cofactor.h2log.
Build the layout/contraction helper with C++17 and NTL:

    c++ -std=c++17 -O3 scripts/seroussi_cubic_fibre_csr.cpp -lntl -o /tmp/fibre-csr

Use each of these commands with --work-dir WORKDIR. The preparation takes
two exact Python integer matrix products. The CUDA stage also needs CuPy and
NVRTC, as in scripts/height_two_cofactor/README.md.

    python3.11 scripts/check_1229_seroussi_cubic_fibre_cofactor.py --prepare --backend /tmp/fibre-csr --work-dir WORKDIR
    python3.11 scripts/check_1229_seroussi_cubic_fibre_cofactor.py --cuda --limit 256 --work-dir WORKDIR
    python3.11 scripts/check_1229_seroussi_cubic_fibre_cofactor.py --cuda --work-dir WORKDIR
    python3.11 scripts/check_1229_seroussi_cubic_fibre_cofactor.py --finish --backend /tmp/fibre-csr --work-dir WORKDIR

Pass --repaired to every stage, including the initial system builder, to use
the 229 corrected rows in a separate work directory.

The complete run takes 524288 matrix products. Allow 12 GiB of disk for
three column layouts, the raw two-projection stream and 241 coordinate
streams; the latter occupy 7.53 GiB. Every 128 steps both stream files are
flushed before replacing the state atomically. Invoke --cuda again to resume.
Only one writer should use a work directory. --finish certifies the complete
recurrence, checks the cubic and all 241 quartic powers in the original
field, and emits the SCF2 receipt. For the repaired system, --dual-forward
also accepts the published data/degree-1229-seroussi-cofactor-recurrence.bin.gz.
A verified chronological prefix at WORKDIR/krylov-C.pade accelerates the
CPU recovery. A proper gcd discovered during recovery is written to
WORKDIR/cofactor-factor.json with its pivot and complementary factor.
"""
import argparse
import gzip
import hashlib
import json
import os
from math import gcd
from pathlib import Path
import struct
import subprocess
import time
from tempfile import NamedTemporaryFile

import numpy as np

from check_1229_height_two_norm_pairs import require
from check_1229_seroussi_cubic_fibre_system import read_record
from check_1229_seroussi_cubic_fibre_values import PRIMARY
from check_1229_seroussi_sextic_descent import RECEIPT
from check_degree_1229 import COFACTOR as C, GROUP
from check_factor_base import DATA, polynomial
from height_two_cofactor.prefix import ProperFactor, resume
from phase2_minpoly import half_gcd_minpoly

N, LEAVES, LIMBS, WIDTH, BATCH = 262144,241,32,120,128
KERNEL = Path(__file__).with_name('height_two_cofactor')/'cubic_fibre_cofactor.cu'
DUAL_RECEIPT = DATA/'degree-1229-seroussi-dual-pade.json'
PUBLISHED_FORWARD = DATA/'degree-1229-seroussi-cofactor-recurrence.bin.gz'


def file_digest(path):
    with path.open('rb') as source:
        return hashlib.file_digest(source,'sha256').hexdigest()


def controls_digest(controls):
    h = hashlib.sha256()
    for key in ['index','vector','moments']:
        h.update(controls[key].tobytes())
    return h.hexdigest()


def digits(value):
    return [(value>>(30*i))&((1<<30)-1) for i in range(LIMBS)]


def combine(row):
    return sum(int(x)<<(30*i) for i,x in enumerate(row))


def matrix_values(values):
    data = b''.join(struct.pack('<32I',*digits(int(x))) for x in values)
    return np.frombuffer(data,'<u4').reshape(-1,LIMBS)


def inputs(work, record):
    for suffix in ['ptr','col']:
        require(file_digest(work/f'sq.{suffix}')==record['square_sha256'][suffix],'wrong sparse matrix')
    require(file_digest(work/'sq.rhs-C')==record['cofactor_rhs_sha256']
            and file_digest(work/'target.cols')==record['target_columns_sha256'],'wrong initial projection')
    raw = (work/'sq.rhs-C').read_bytes()
    require(len(raw)==N*WIDTH, 'wrong cofactor RHS length')
    rhs = [int.from_bytes(raw[i:i+WIDTH],'little') for i in range(0,len(raw),WIDTH)]
    require(max(rhs)<C,'noncanonical RHS')
    rng = np.random.default_rng(12292061)
    diagonal = rng.integers(1,36871,N,dtype=np.uint32)
    probe = rng.integers(0,36871,N,dtype=np.uint32)
    v = [r*int(d)%C for r,d in zip(rhs,diagonal)]
    ptr,columns,target = [np.fromfile(work/s,'<u4') for s in ['sq.ptr','sq.col','target.cols']]
    return v,ptr,columns,diagonal,probe,target


def cpu_controls(work, record):
    v,ptr,columns,diagonal,probe,target = inputs(work,record)
    idx = np.unique(np.r_[np.arange(16),np.random.default_rng(8381).integers(0,N,120)]).astype('<u4')
    vectors,moments = [],[]
    for step in range(3):
        vectors.append(matrix_values(v[i] for i in idx))
        sums = [sum(v[int(i)] for i in target)%C,sum(x*int(a) for a,x in zip(probe,v))%C]
        moments.append([x.to_bytes(WIDTH,'little') for x in sums])
        if step < 2:
            v = [sum(v[int(k)] for k in columns[ptr[i]:ptr[i+1]])*int(diagonal[i])%C for i in range(N)]
            print(f'Completed exact Python matrix product {step+1}/2.',flush=True)
    controls = dict(index=idx, vector=np.asarray(vectors,dtype='<u4'), moments=np.asarray(moments,dtype='V120'))
    require(controls_digest(controls)==record['cofactor_cpu_controls_sha256'],'incorrect CPU projection')
    np.savez(work/'controls-C.npz',**controls)


def cofactor_module(cp):
    md = digits(C)
    top = sum(md[-1-i]*2**(-30*i) for i in range(3))
    source = KERNEL.read_text().replace('MODULUS_WORDS',','.join(map(str,md))).replace('DIVISOR',repr(top))
    return cp.RawModule(code=source)


def blocked_product(cp, work, kernel, diagonal, count):
    row,col = (cp.asarray(np.fromfile(work/f'b{count}.{ext}','<u4')) for ext in ['ptr','col'])
    tmp = cp.empty((count,N,LIMBS),'u4')
    gather,reduce = kernel('sumblock'),kernel('combine')

    def multiply(value,out):
        gather((N//8,count),(256,),(row,col,value,tmp))
        reduce((N//8,),(256,),(tmp,diagonal,out,np.int32(count)))
    return multiply


def cuda(work,record,limit):
    from check_low_tap_frobenius import cuda_packages

    cp,_ = cuda_packages()
    v,ptr,columns,diagonal,probe,target = inputs(work,record)
    start = matrix_values(v)
    del v
    module = cofactor_module(cp)
    kernel = module.get_function
    mat,project,finish,select = [kernel(k) for k in ['multiply','project','finish','targets']]
    r,c,d,u,ids = (cp.asarray(z) for z in (ptr,columns,diagonal,probe,target))
    x=cp.asarray(start)
    y=cp.empty_like(x)
    pieces=cp.empty((2048,LIMBS),'u8')
    results=cp.empty((BATCH,2,LIMBS),'u8')
    leaves=cp.empty((BATCH,LEAVES,LIMBS),'u4')

    def direct(value, out):
        mat((N//8,),(256,),(r,c,d,value,out))

    def timing(operation):
        cp.cuda.Stream.null.synchronize()
        began=time.monotonic()
        for _ in range(3):
            operation(x,y)
        cp.cuda.Stream.null.synchronize()
        return (time.monotonic()-began)/3

    direct(x,y)
    baseline = y.copy()
    timings = {0:timing(direct)}
    for count in [8,16,32]:
        operation=blocked_product(cp,work,kernel,d,count)
        operation(x,y)
        require(bool(cp.array_equal(y,baseline)),'blocked and direct cofactor products differ')
        timings[count]=timing(operation)
        del operation
        cp.get_default_memory_pool().free_all_blocks()
    fastest=min(timings,key=timings.get)
    multiply=blocked_product(cp,work,kernel,d,fastest) if fastest else direct
    print(f'Matrix seconds per multiplication by number of column blocks, 0 for direct: {timings}',flush=True)

    def step(j,value,nxt):
        project((256,),(256,),(value,u,pieces))
        finish((1,),(256,),(value,ids,pieces,results,np.int32(j)))
        multiply(value,nxt)

    with np.load(work/'controls-C.npz',allow_pickle=False) as controls:
        require(controls_digest(controls)==record['cofactor_cpu_controls_sha256'],'wrong CPU control file')
        for j in range(3):
            require(np.array_equal(x[controls['index']].get(),controls['vector'][j]),'GPU limb control differs')
            step(j,x,y)
            x,y=y,x
        for j,row in enumerate(results[:3].get()):
            expected = [int.from_bytes(controls['moments'][j,i].tobytes(),'little') for i in [1,0]]
            require([combine(z)%C for z in row]==expected,'GPU moments disagree with exact Python arithmetic')
    print('Verified both CPU products and all three independent pairs of scalar projections.',flush=True)

    state=work/'krylov-C.state'
    stream,target_stream=work/'krylov-C.stream',work/'krylov-C.targets'
    if state.exists():
        with state.open('rb') as data:
            j,=struct.unpack('<I',data.read(4))
            vector=np.frombuffer(data.read(),'<u4').reshape(N,LIMBS)
        require(j<=2*N and vector.max()<1<<30 and stream.stat().st_size>=2*WIDTH*j,
                'invalid cofactor checkpoint')
        x.set(vector)
    else:
        j=0
        x.set(start)
    initial=j
    began=time.monotonic()
    def open_output(path):
        return path.open('r+b' if path.exists() else 'w+b')
    with open_output(stream) as out,open_output(target_stream) as picked:
        size=min(j,N)*LEAVES*LIMBS*4
        require(target_stream.stat().st_size>=size,'incomplete quartic checkpoint')
        picked.truncate(size)
        picked.seek(0,2)
        out.truncate(2*WIDTH*j)
        out.seek(0,2)
        while j<limit:
            count=min(BATCH,limit-j)
            take=min(count,max(0,N-j))
            for k in range(count):
                if k<take:
                    select((31,),(256,),(x,ids,leaves,np.int32(k)))
                step(k,x,y)
                x,y=y,x
            if take:
                picked.write(leaves[:take].get().astype('<u4').tobytes())
                picked.flush()
                os.fsync(picked.fileno())
            out.write(b''.join((combine(z)%C).to_bytes(WIDTH,'little') for row in results[:count].get() for z in row))
            out.flush()
            os.fsync(out.fileno())
            j+=count
            temp=work/'krylov-C.tmp'
            with temp.open('wb') as checkpoint:
                checkpoint.write(struct.pack('<I',j))
                checkpoint.write(x.get().astype('<u4').tobytes())
                checkpoint.flush()
                os.fsync(checkpoint.fileno())
            temp.replace(state)
            if os.name == 'posix':
                directory = os.open(work,os.O_RDONLY)
                try:
                    os.fsync(directory)
                finally:
                    os.close(directory)
            print(f'{j}/{2*N} cofactor steps, {(time.monotonic()-began)/(j-initial):.5f}s/step',flush=True)


def write_factor_receipt(work, failure):
    factor, pivot = failure.factor, failure.pivot
    require(failure.modulus == C and 0 <= pivot < C and 1 < factor < C and
            gcd(pivot, C) == factor and factor*(C//factor) == C, 'invalid proper factor witness')
    proof = dict(modulus=str(C), pivot=str(pivot), factor=str(factor),
                 complementary_factor=str(C//factor), stage=failure.stage)
    path = work/'cofactor-factor.json'
    with NamedTemporaryFile(mode='w',dir=work,prefix=path.name+'.',delete=False) as out:
        tmp = Path(out.name)
        try:
            json.dump(proof,out,indent=2)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
            out.close()
            os.replace(tmp,path)
        finally:
            tmp.unlink(missing_ok=True)
    print(f'Verified proper factor {factor} of C; witness at {path}.',flush=True)


def recover_recurrence(work, ordinary, raw):
    path = work/'krylov-C.pade'
    if path.exists():
        # The chronological checkpoint binds only the ordinary projection.
        columns = np.frombuffer(raw,dtype=f'V{WIDTH}').reshape(-1,2)
        scalar_raw = struct.pack('<II',N,2*N) + columns[:,0].tobytes()
        try:
            coeff = resume(ordinary,scalar_raw,path,WIDTH,C)
            print(f'Verified the full recurrence using {path}.',flush=True)
            return coeff
        except ProperFactor:
            raise
        except (ArithmeticError, OSError, ValueError) as error:
            print(f'Could not use {path} ({error}). Recomputing from all ordinary moments.',flush=True)
    return half_gcd_minpoly(ordinary,C,certify_rank=True)


def verify_logarithms(values,target_sum,cubic,record):
    require(0<=target_sum<C and 0<=cubic<C and len(values)==LEAVES and all(0<=e<C for e in values),
            'noncanonical cofactor exponent or incorrect quartic count')
    require(sum(values)%C==target_sum,'individual quartic projections disagree')
    require((2048*cubic-2*target_sum)%C==int(record['cofactor_offset']),
            'cubic logarithm disagrees with the quartic sum and prescribed offset')
    field=polynomial(int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'],16))
    anchor,=[r for r in json.loads((DATA/'degree-1229-height-two-gauss-bridge.json').read_text())['elements']
             if r['name']=='W0']
    base=polynomial(int(anchor['power_basis_hex'],16)).pow_mod(GROUP//C,field)
    root=json.loads(RECEIPT.read_text())['cubic']
    require(base.pow_mod(cubic,field)==polynomial(int(root['target_coordinate'],16)).pow_mod(GROUP//C,field),
            'cubic power disagrees in the original field')
    primary=gzip.decompress(PRIMARY.read_bytes())
    require(primary[:8]==struct.pack('<4sI',b'SCF1',LEAVES) and len(primary)==8+164*LEAVES,'bad primary bank')
    for j,e in enumerate(values):
        at=8+164*j+6
        coord=polynomial(int.from_bytes(primary[at:at+154],'little'))
        require(base.pow_mod(e,field)==coord.pow_mod(GROUP//C,field),f'quartic {j} power failed')
    print('Verified the quartic sum, cubic target equation and all 242 original-field cofactor powers.')


def verify_saved(quartics_path,cubic_path,record):
    with gzip.open(quartics_path,'rb') as source:
        size = 8+118*LEAVES
        raw = source.read(size+1)
    require(len(raw)==size and raw[:8]==struct.pack('<4sI',b'SCF2',LEAVES),
            'wrong SCF2 header or length')
    values = [int.from_bytes(raw[i:i+118],'little') for i in range(8,len(raw),118)]
    data = json.loads(cubic_path.read_text())

    def integer(name):
        value = data[name]
        require(isinstance(value,str) and value.isascii() and value.isdecimal() and
                (value=='0' or not value.startswith('0')),f'invalid decimal {name} in cubic receipt')
        return int(value)
    require(integer('modulus')==C,'wrong cubic receipt modulus')
    constant = integer('recurrence_constant')
    require(0<constant<C and gcd(constant,C)==1,'recurrence constant is not a canonical unit')
    verify_logarithms(values,integer('sum'),integer('cubic'),record)


def recover(work,backend,record):
    raw=(work/'krylov-C.stream').read_bytes()
    require(len(raw)==4*N*WIDTH, 'need a complete two-projection stream')
    ordinary=[int.from_bytes(raw[i:i+WIDTH],'little') for i in range(0,len(raw),2*WIDTH)]
    functional=[int.from_bytes(raw[i:i+WIDTH],'little') for i in range(WIDTH,2*N*WIDTH,2*WIDTH)]
    require(max(ordinary+functional)<C,'noncanonical projected value')
    try:
        coeff=recover_recurrence(work,ordinary,raw)
    except ProperFactor as failure:
        write_factor_receipt(work,failure)
        return
    contract_verified(work,backend,record,coeff,functional)


def inverse_weights(coeff):
    require(len(coeff)==N+1 and coeff[-1]==1 and gcd(coeff[0],C)==1,
            'expected a monic full-degree recurrence with unit constant')
    scale=-pow(coeff[0],-1,C)
    return [scale*a%C for a in coeff[1:]]


def contract_verified(work,backend,record,coeff,functional):
    inverse=inverse_weights(coeff)
    require(len(functional)==N and min(functional)>=0 and max(functional)<C,
            'need the first N canonical target moments')
    target_sum=sum(a*b for a,b in zip(inverse,functional))%C
    cubic=(2*target_sum+int(record['cofactor_offset']))*pow(2048,-1,C)%C
    weights=work/'functional-inverse.txt'
    with weights.open('w') as out:
        print(C,N,file=out)
        for weight in inverse:
            print(weight,file=out)
    result=subprocess.run([backend.resolve(),'finish',weights,work/'krylov-C.targets'],
                          text=True,capture_output=True,check=True)
    values=list(map(int,result.stdout.split()))
    verify_logarithms(values,target_sum,cubic,record)
    raw=struct.pack('<4sI',b'SCF2',LEAVES)+b''.join(e.to_bytes(118,'little') for e in values)
    (work/'quartics-C.bin.gz').write_bytes(gzip.compress(raw,mtime=0))
    (work/'cubic-log-C.json').write_text(json.dumps(dict(modulus=str(C),sum=str(target_sum),cubic=str(cubic),
                                                      recurrence_constant=str(coeff[0])),indent=2)+'\n')
    for j, exponent in enumerate([cubic,*values]):
        if 1 < gcd(exponent,C) < C:
            label = 'cubic' if j == 0 else f'quartic {j-1}'
            write_factor_receipt(work,ProperFactor(C,exponent,f'verified {label} logarithm'))
            break


def read_published_forward(path=PUBLISHED_FORWARD):
    """Read the authenticated forward recurrence from a raw or gzip file."""
    size=4+WIDTH*(N+1)
    with path.open('rb') as source:
        compressed=source.read(2)==b'\x1f\x8b'
        source.seek(0)
        if compressed:
            with gzip.GzipFile(fileobj=source,mode='rb') as decoded:
                data=decoded.read(size+1)
        else:
            data=source.read(size+1)
    proof=json.loads(DUAL_RECEIPT.read_text())
    require(len(data)==size and data[:4]==struct.pack('<I',N+1) and
            hashlib.sha256(data).hexdigest()==proof['forward_sha256'],
            'wrong certified monic recurrence')
    return [int.from_bytes(data[j:j+WIDTH],'little') for j in range(4,len(data),WIDTH)]


def recover_published_dual(work,backend,forward):
    proof=json.loads(DUAL_RECEIPT.read_text())
    with (work/'krylov-C.stream').open('rb') as stream:
        raw=stream.read(2*WIDTH*proof['paired_moments'])
    require(hashlib.sha256(raw).hexdigest()==proof['moment_prefix_sha256'],'wrong paired moment prefix')
    coeff=read_published_forward(forward)
    functional=[int.from_bytes(raw[j:j+WIDTH],'little') for j in range(WIDTH,2*N*WIDTH,2*WIDTH)]
    contract_verified(work,backend,read_record(True),coeff,functional)


def main():
    parser=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    action=parser.add_mutually_exclusive_group(required=True)
    for mode in ['prepare','cuda','finish']:
        action.add_argument('--'+mode,action='store_true')
    action.add_argument('--dual-forward',type=Path,metavar='FORWARD',
                        help='contract the certified two-projection recurrence using the repaired target snapshots')
    action.add_argument('--saved',nargs=2,metavar=('SCF2','CUBIC_JSON'),type=Path,
                        help='verify two saved receipts using the published original-field coordinates')
    parser.add_argument('--work-dir',type=Path)
    parser.add_argument('--backend',type=Path)
    parser.add_argument('--limit',type=int,default=2*N)
    parser.add_argument('--repaired',action='store_true')
    args=parser.parse_args()
    work=args.work_dir
    if args.saved:
        verify_saved(*args.saved,read_record(args.repaired))
        return
    if work is None:
        parser.error('matrix preparation, generation and recovery require --work-dir')
    if args.dual_forward:
        if not args.repaired or not args.backend:
            parser.error('--dual-forward requires the repaired system and the contraction backend')
        recover_published_dual(work,args.backend,args.dual_forward)
        return
    if (args.prepare or args.finish) and not args.backend:
        parser.error('preparation and recovery require the C++ layout/contraction backend')
    require(0<=args.limit<=2*N,'invalid stopping step')
    record=read_record(args.repaired)
    if args.prepare:
        cpu_controls(work,record)
        for n in [8,16,32]:
            subprocess.run([args.backend.resolve(),'blocks',work,str(n)],check=True)
    elif args.cuda:
        cuda(work,record,args.limit)
    else:
        recover(work,args.backend,record)


if __name__=='__main__':
    main()
