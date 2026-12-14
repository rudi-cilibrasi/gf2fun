"""Verify degree-32 coverage and the final 43,138 isolated equations.

Supply the compiled paired, paired_ntl and coverage executables followed
by the output directories of the bulk (--forest), quartic and paired
replays. Pass --search with the target executable to regenerate the small
certificate. --output retains all generated streams.
"""
import argparse
import struct
import subprocess
import tempfile
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from pathlib import Path

from check_1229_q256_biquadratic import B, T, RING, H, L
from check_1229_q256_bulk import check_digest
from check_1229_q256_paired import sample
from check_1229_q256_quartic import CORRECTION, MODULUS, binary_norm, polynomial, DATA

CERT = DATA/'degree-1229-q256-cover.bin'


def mult(a, b):
    x = 0
    for i in range(8):
        if b >> i & 1:
            x ^= a << i
    for i in range(14, 7, -1):
        if x >> i & 1:
            x ^= 0x11b << (i-8)
    return x


MUL = [bytes(mult(i, j) for j in range(256)) for i in range(256)]


def initialize(rows):
    global masks, targets
    masks = {h+2**32 for h, _ in rows}
    targets = set()
    for _, p in rows:
        for _ in range(8):
            targets.add(p)
            p = sum(MUL[a][a] << (8*j) for j, a in enumerate(p.to_bytes(4, 'little')))
    if len(masks) != 43138 or len(targets) != 345104:
        raise ArithmeticError('conjugate count')


def check(row):
    h, p, n = row
    if not 0 <= n < 65536:
        raise ArithmeticError('quadratic search exhausted')
    # No other fibre U+kV may be a conjugate of a missing quartic.
    for k in range(1, 256):
        other = p ^ (k << 16) ^ (MUL[k][n >> 8] << 8) ^ MUL[k][n & 255]
        if other in targets:
            return False
    u = [B[x] for x in p.to_bytes(4, 'little')]+[B[1]]
    v = [B[n & 255], B[n >> 8], B[1], B[0], B[0]]
    if binary_norm(RING(u), RING) != polynomial(h+2**32):
        raise ArithmeticError('target norm')
    coeffs = [[B[0] for _ in range(4)] for _ in range(4)]
    for i, j in combinations(range(5), 2):
        for k in range(i, j):
            coeffs[k][i+j-1-k] += u[i]*v[j]+u[j]*v[i]
    packed = binary_norm(RING([coeffs[i//25][i%25] if i%25 < 4 else B[0]
                               for i in range(79)]), RING)
    source = polynomial(sum(int(x) << (256*(j//25)+j%25) for j, x in enumerate(packed)))
    compact = sum((T**j*H**i*L**(3-i)*coeffs[i][j] for i in range(4) for j in range(4)),
                  RING.zero())
    norm = binary_norm(compact, RING)
    if norm.pow_mod(256, MODULUS) != CORRECTION*source % MODULUS:
        raise ArithmeticError('original-field identity')
    for f, _ in norm.factor()[1]:
        if 32 % f.degree() and 24 % f.degree():
            raise ArithmeticError('unsupported compact factor')
        if f.degree() == 32 and sum(int(x) << i for i, x in enumerate(f)) in masks:
            return False
    return True


def verify_targets(args, path, missing):
    rows = [tuple(map(int, line.split())) for line in missing.read_text().splitlines()]
    check_digest(CERT, 'c92bacb66eabf0b81a609910080c10c2a52e5bb1bb8e5b0cd33880ae07fa3dbf')
    expected = struct.unpack('<43138H', CERT.read_bytes())
    codes = [0]*len(rows) if args.search else list(expected)
    todo = list(range(len(rows)))
    with ProcessPoolExecutor(args.workers, initializer=initialize, initargs=(rows,)) as pool:
        while todo:
            trials = [(*rows[i], codes[i]) for i in todo]
            if args.search:
                request = path/'request'
                request.write_text(''.join(f'{h} {p} {n}\n' for h, p, n in trials))
                result = subprocess.check_output([args.search.resolve(), request], text=True)
                trials = [tuple(map(int, line.split())) for line in result.splitlines()]
                if [r[:2] for r in trials] != [rows[i] for i in todo]:
                    raise ArithmeticError('search order')
            retry = []
            for i, trial, ok in zip(todo, trials, pool.map(check, trials, chunksize=64), strict=True):
                codes[i] = trial[2]
                if not ok:
                    if not args.search:
                        raise ArithmeticError('another missing factor occurs')
                    retry.append(i)
                    codes[i] += 1
            print('Candidates', len(todo), 'collisions', len(retry), flush=True)
            todo = retry
    if tuple(codes) != expected:
        raise ArithmeticError('certificate mismatch')


def sample_extra(extra):
    cases = {}
    for row in struct.iter_unpack('<4I', extra.read_bytes()):
        code = row[0]
        cases.setdefault((code >> 24 == 255, code & 255 == 0), row)
    if len(cases) != 4:
        raise ArithmeticError('missing pole or norm case')
    for row in cases.values():
        sample(row)


def run(args, path):
    paired = args.paired/'equations'
    cubic = args.bulk/'equations'
    joint = args.quartic/'joint'
    check_digest(paired, '04b7dd1d73d73ac6a79c06e94673f909182c96f79d086e0b808d2e9708eb1374')
    check_digest(cubic, '59178cf65359ee28615553ad60681aade640355878ba1078202b3a78338757c2')
    check_digest(joint, 'b201bece2822db3c16651da1e56258b77cc947549de80ea0caecaeb429555c35')
    extra, missing, projected, pivots = (path/name for name in ('extra', 'missing', 'projected', 'pivots'))
    subprocess.run([args.scan.resolve(), extra, '--extra'], check=True)
    check_digest(extra, '29f5c23f7c2cbc44299b44e18211a434c85910d0f638c678676d17cde643e73e')
    subprocess.run([args.ntl.resolve(), extra, '--extra'], check=True)
    sample_extra(extra)
    subprocess.run([args.coverage.resolve(), paired, extra, cubic, joint, missing, projected, pivots],
                   check=True)
    check_digest(missing, '83eb7461f202bceb7c08c2cefe263c7264ae9e97e741765aa0a620a749d659fa')
    check_digest(projected, '7a88c4a789c28b8b4bea4506bdb293058c9afbba702209b89e95a701c50e948f')
    check_digest(pivots, '1e35de311f441f40afb439c8fbb75d1a05fb07ece2c9fa28b1dac6b32d6978cc')
    verify_targets(args, path, missing)
    print('All 134215680 labels covered. Certified pivots', 27816962+937429+43138)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('scan', 'ntl', 'coverage', 'bulk', 'quartic', 'paired', '--search', '--output'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--workers', type=int, default=4)
    args = parser.parse_args()
    if args.output:
        args.output.mkdir()
        run(args, args.output)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args, Path(tmp))
