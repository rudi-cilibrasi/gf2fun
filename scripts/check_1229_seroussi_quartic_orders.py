"""Compute all 262144 quartic norms and their four known prime-index tests.

Build the adjacent C++ backend with -O3 -march=native -fopenmp -lntl -lgmp.
The work directory should contain sq.masks from the Seroussi cubic fibre system.
--cofactor-logs SCFA additionally verifies every logarithm by direct field
powering and gives the exact index of every norm, without factoring C.
--published uses the archived ordered masks and complete logarithms in a
temporary directory. Only the NTL backend and the checked-in data are needed.
"""
import argparse
from collections import Counter
from hashlib import sha256
import gzip
import json
from math import gcd, prod
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from check_1229_height_two_norm_pairs import load_json, model_parameters, require
from check_1229_seroussi_cubic_fibre_system import read_record
from check_1229_seroussi_cubic_fibre_values import PRIMARY
from check_degree_1229 import COFACTOR, PRIMES
from check_factor_base import DATA
from recover_1229_seroussi_quartic_logs import N, decode_archive


def run(args):
    work = args.work_dir
    masks = (work/'sq.masks').read_bytes()
    record = read_record(True)
    require(len(masks)==8*N and sha256(masks).hexdigest()==record['square_sha256']['masks'],
            'incorrect pencil quartic masks')
    field, = [r for r in load_json('degree-1229-frobenius-models.json') if r['q']==1024]
    anchor, = [r for r in load_json('degree-1229-height-two-gauss-bridge.json')['elements'] if r['name']=='W0']
    header = [*model_parameters(field,(6,246)),int(anchor['power_basis_hex'],16),*PRIMES]
    with TemporaryDirectory(dir=work) as scratch:
        d = Path(scratch)
        coords,flags = d/'coordinates.bin',d/'flags.bin'
        command = [args.backend.resolve(),work/'sq.masks',coords,flags]
        if args.cofactor_logs:
            logs = decode_archive(args.cofactor_logs,b'SCFA',N)
            exponents = d/'cofactor.bin'
            exponents.write_bytes((1).to_bytes(118,'little')+b''.join(v.to_bytes(118,'little') for v in logs))
            command.append(exponents)
        subprocess.run(command,input=' '.join(map(str,header))+'\n',text=True,check=True)
        raw = coords.read_bytes()
        missing = flags.read_bytes()
    require(len(raw)==N*160 and len(missing)==1+N and missing[0]==0 and max(missing)<16,
            'incorrect original-field outputs')
    indices = {m:i for i,(m,) in enumerate(struct.iter_unpack('<Q',masks))}
    primary = gzip.decompress(PRIMARY.read_bytes())
    require(primary[:8]==struct.pack('<4sI',b'SCF1',241) and len(primary)==8+164*241,'invalid primary coordinates')
    for i in range(241):
        start = 8+164*i
        j = indices[int.from_bytes(primary[start:start+6],'little')]
        require(raw[j*160:(j+1)*160] == primary[start+6:start+160]+bytes(6) and missing[1+j]==0,
                'quartic differs from independently archived field coordinate or primary tests')
    require(sha256(raw).hexdigest()=='61c03737e2f888bf8ac897e5d4a5c876f1fb147fcce74df8bd19ed720eefeabe'
            and sha256(missing[1:]).hexdigest()=='11738726752cd12d439075e4c50f3f2d3856d9e8f3f96193bfdb0b30426a0333',
            'regenerated coordinates or order tests differ from the published census')
    counts = Counter(missing[1:])
    print('Known-prime failure masks and counts', sorted(counts.items()))
    if args.cofactor_logs:
        prime_indices = [prod(p for j,p in enumerate(PRIMES) if mask>>j&1)
                         for mask in range(16)]
        full_indices = [prime_indices[m]*gcd(e,COFACTOR) for m,e in zip(missing[1:],logs,strict=True)]
        indices = Counter(full_indices)
        print('Exact group indices and counts', sorted(indices.items()))
        exceptional = [(hex(m),i) for (m,),i in zip(struct.iter_unpack('<Q',masks),full_indices,strict=True) if i!=1]
        print('Exceptional quartic masks and indices',exceptional)
        if args.published:
            receipt = json.loads((DATA/'degree-1229-seroussi-all-quartic-orders.json').read_text())
            require(dict(exceptional)==receipt['exceptional_indices'] and
                    {str(i):n for i,n in indices.items()}==receipt['index_counts'],
                    'published group indices differ from the original-field powers')
    if args.coordinates:
        args.coordinates.write_bytes(raw)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend',type=Path)
    parser.add_argument('work_dir',type=Path,nargs='?')
    parser.add_argument('--published',action='store_true',help='use the archived masks and complete cofactor logs')
    parser.add_argument('--cofactor-logs',type=Path)
    parser.add_argument('--coordinates',type=Path,help='export the 160-byte original-field coordinate rows')
    args = parser.parse_args()
    if args.published:
        if args.cofactor_logs is None:
            args.cofactor_logs = DATA/'degree-1229-seroussi-all-quartic-cofactor-logs.bin.gz'
        if args.work_dir is None:
            with TemporaryDirectory() as scratch:
                args.work_dir = Path(scratch)
                raw = gzip.decompress((DATA/'degree-1229-seroussi-all-quartic-masks.bin.gz').read_bytes())
                (args.work_dir/'sq.masks').write_bytes(raw)
                run(args)
        else:
            run(args)
    elif args.work_dir:
        run(args)
    else:
        parser.error('supply the square directory or --published')
