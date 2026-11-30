"""Recover every quartic cofactor logarithm in the repaired Seroussi pencil.

Run with the same CPython 3.11/CUDA environment and work directory as
check_1229_seroussi_cubic_fibre_cofactor.py --repaired. After 256 committed
moments, --pilot checks a dense polynomial of the actual matrix against the
ordinary projection and all 241 independently recorded coordinate streams.
The default command evaluates the inverse polynomial using functional-inverse.txt
when present or the published forward recurrence. An interrupted full pass
resumes from its checkpoint.
--check ARCHIVE checks the complete unscaled square and the prescribed logs
on a CPU. --steps limits the number of additional Horner steps in this run.
The pilot keeps a separate checkpoint until it passes. The SCFA bank stores 118 little-endian bytes per exponent in sq.masks
order after its eight-byte header.
"""
import argparse
import fcntl
import gzip
import hashlib
from pathlib import Path
import os
import struct
from tempfile import NamedTemporaryFile

import numpy as np

from check_1229_height_two_norm_pairs import require
from check_1229_seroussi_cubic_fibre_cofactor import (
    C, LEAVES, LIMBS, N, WIDTH, blocked_product, cofactor_module, combine,
    file_digest, inputs, inverse_weights, matrix_values, read_published_forward, verify_saved,
)
from check_1229_seroussi_cubic_fibre_system import read_record
from check_factor_base import DATA

WORDS = 40
PILOT = 256


def atomic_write(path, writer):
    with NamedTemporaryFile(dir=path.parent, prefix=path.name+'.', delete=False) as stream:
        tmp = Path(stream.name)
        try:
            writer(stream)
            stream.flush()
            os.fsync(stream.fileno())
            stream.close()
            os.replace(tmp, path)
        finally:
            tmp.unlink(missing_ok=True)


def decode_archive(path, tag, count):
    with gzip.open(path, 'rb') as source:
        raw = source.read(9+118*count)
    require(len(raw) == 8+118*count and raw[:8] == struct.pack('<4sI', tag, count),
            'incorrect quartic archive header or length')
    values = [int.from_bytes(raw[i:i+118], 'little') for i in range(8, len(raw), 118)]
    require(max(values) < C, 'noncanonical quartic exponent')
    return values


def check_solution(work, values, record, system):
    rhs, ptr, columns, diagonal, _, target = system
    require(file_digest(work/'sq.masks') == record['square_sha256']['masks'],
            'incorrect ordered quartic masks')
    primary, cubic = work/'quartics-C.bin.gz', work/'cubic-log-C.json'
    if not os.path.lexists(primary) and not os.path.lexists(cubic):
        published = record['cofactor_full_rank']
        primary = DATA/published['quartics_file']
        cubic = DATA/published['scalar_file']
    verify_saved(primary, cubic, record)
    prescribed = decode_archive(primary, b'SCF2', LEAVES)
    require([values[i] for i in target] == prescribed, 'prescribed logarithms differ')
    for i in range(N):
        actual = sum(values[j] for j in columns[ptr[i]:ptr[i+1]]) % C
        require((actual*int(diagonal[i]) - rhs[i]) % C == 0, f'incorrect quartic equation {i}')
    print(f'All {N} integer row sums and the {LEAVES} prescribed logarithms agree.', flush=True)


def coefficients(work, pilot):
    if pilot:
        # Include boundary residues for the modular multiply-add.
        seq = [int.from_bytes(hashlib.shake_256(struct.pack('<I', i)).digest(WIDTH), 'little') % C
               for i in range(PILOT)]
        seq[:4] = [C-1, 0, 1, (1 << 936)-1]
        return seq
    local = work/'functional-inverse.txt'
    if not os.path.lexists(local):
        return inverse_weights(read_published_forward())
    with local.open() as src:
        require(src.readline().split() == [str(C),str(N)], 'incorrect inverse coefficient header')
        seq = [int(line) for line in src]
    require(len(seq) == N and min(seq) >= 0 and max(seq) < C, 'invalid inverse coefficients')
    return seq


def checkpoint(path, identity, remaining, array):
    def write(stream):
        stream.write(identity)
        header = struct.pack('<I', remaining)
        checksum = hashlib.sha256(header)
        checksum.update(array)
        stream.write(header)
        stream.write(checksum.digest())
        array.tofile(stream)
    atomic_write(path, write)


def verify_pilot(work, system, seq, values):
    probe, target = system[-2:]
    with (work/'krylov-C.state').open('rb') as state:
        committed, = struct.unpack('<I', state.read(4))
    require(committed >= len(seq), 'insufficient committed pilot terms')
    with (work/'krylov-C.stream').open('rb') as src:
        raw = src.read(2*WIDTH*len(seq))
    require(len(raw) == 2*WIDTH*len(seq), 'short pilot moment stream')
    moments = [int.from_bytes(raw[i:i+WIDTH], 'little') for i in range(0,len(raw),2*WIDTH)]
    require(sum(a*b for a,b in zip(seq,moments)) % C == sum(int(a)*b for a,b in zip(probe,values)) % C,
            'pilot ordinary projection disagrees')
    captured = np.fromfile(work/'krylov-C.targets', '<u4', count=len(seq)*LEAVES*LIMBS)
    captured = captured.reshape(len(seq), LEAVES, LIMBS)
    for i,j in enumerate(target):
        expected = sum(a*combine(s) for a,s in zip(seq,captured[:,i])) % C
        require(values[j] == expected, f'pilot coordinate {i} disagrees')
    print(f'Passed the {len(seq)}-term pilot at all {LEAVES} coordinates and the ordinary probe.')


def horner(work, system, seq, pilot, steps):
    from check_low_tap_frobenius import cuda_packages

    cp, _ = cuda_packages()
    rhs, ptr, columns, diagonal, _, _ = system
    module = cofactor_module(cp)
    kernel = module.get_function
    table = cp.empty((WORDS,N,LIMBS), dtype='<u4')
    table[0].set(matrix_values(rhs))
    grid = (N*LIMBS//256,)
    shift = kernel('shift24')
    for j in range(1,WORDS):
        shift(grid,(256,),(table[j-1],table[j]))
    packed = np.array([[(a>>(24*k)) & 0xffffff for k in range(WORDS)] for a in seq], dtype='<u4')
    weights = cp.asarray(packed)
    inject = kernel('add_scaled_rhs')
    d = cp.asarray(diagonal)
    multiply = blocked_product(cp,work,kernel,d,16)
    x = cp.zeros_like(table[0])
    y = cp.empty_like(x)
    # The CPU pilot checks the same input against independent scalar data.
    # Also check the generated block layout against the pinned CSR operator.
    kernel('multiply')((N//8,), (256,), (cp.asarray(ptr),cp.asarray(columns),d,table[0],x))
    multiply(table[0],y)
    require(bool(cp.array_equal(x,y)), 'blocked matrix differs from the original square')
    x.fill(0)
    remaining = len(seq)
    identity = hashlib.sha256(packed.tobytes()).digest()
    saved = work/('quartic-horner-pilot.state' if pilot else 'quartic-horner.state')
    if saved.exists():
        with saved.open('rb') as src:
            require(src.read(32) == identity, 'checkpoint belongs to different inverse coefficients')
            header = src.read(4)
            remaining, = struct.unpack('<I', header)
            expected = src.read(32)
            array = np.fromfile(src,'<u4').reshape(N,LIMBS)
        checksum = hashlib.sha256(header)
        checksum.update(array)
        require(checksum.digest() == expected and remaining < len(seq) and array.max() < (1<<30),
                'invalid Horner checkpoint')
        x.set(array)
    limit = max(0, remaining-steps) if steps is not None else 0
    while remaining > limit:
        stop = max(limit, remaining-256)
        while remaining > stop:
            remaining -= 1
            if remaining+1 < len(seq):
                multiply(x,y)
                x,y = y,x
            inject(grid,(256,), (x,table,weights,np.int32(remaining)))
        checkpoint(saved,identity,remaining,x.get())
        print(f'{remaining}/{len(seq)} quartic Horner steps remain.',flush=True)
    if remaining:
        return None
    values = [combine(row) for row in x.get()]
    require(max(values) < C, 'noncanonical GPU result')
    return values


def run(args):
    work = args.work_dir
    record = read_record(True)
    system = inputs(work, record)
    if args.check:
        check_solution(work,decode_archive(args.check,b'SCFA',N),record,system)
        return
    with (work/('quartic-pilot.lock' if args.pilot else 'quartic-horner.lock')).open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        seq = coefficients(work,args.pilot)
        values = horner(work,system,seq,args.pilot,args.steps)
        if values is None:
            return
        if args.pilot:
            verify_pilot(work,system,seq,values)
            (work/'quartic-horner-pilot.state').unlink()
            return
        check_solution(work,values,record,system)
        raw = struct.pack('<4sI', b'SCFA', N) + b''.join(a.to_bytes(118,'little') for a in values)
        archive = work/'all-quartics-C.bin.gz'
        atomic_write(archive, lambda stream: stream.write(gzip.compress(raw,mtime=0)))
        require(decode_archive(archive,b'SCFA',N) == values, 'published archive changed')
        print(f'Wrote {archive}.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work_dir',type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--pilot',action='store_true')
    mode.add_argument('--check',type=Path,metavar='SCFA')
    parser.add_argument('--steps',type=int,help='stop after this many additional steps')
    args = parser.parse_args()
    if args.steps is not None and (args.steps < 1 or args.check):
        parser.error('--steps requires a positive count in a Horner run')
    run(args)
