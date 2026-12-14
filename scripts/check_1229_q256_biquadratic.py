"""Check degree-32 incidences in the quadratic covers for degree 1229.

The default checks all archived hits with FLINT and verifies the retained
equations in the original field. For completeness pass --scan with the
compiled biquadratic scanner. To replay both optimizations pass --bulk
(the --forest directory of check_1229_q256_bulk.py), --components and
--incidence (the two compiled executables). Use --output to keep streams.
"""
import argparse
import gzip
import subprocess
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from check_1229_q256_cubic_cover import field_context, map_polynomials, binary_norm
from check_1229_q256_hermitian import ARCHIVE, DATA, MODULUS, incidence, polynomial
from check_1229_q256_bulk import DIGESTS, check_digest

HITS = DATA / 'degree-1229-q256-biquadratic.txt.gz'
FIELD, RING = field_context(8, 0x11b)
T = RING.gen()
H, L = map_polynomials(T)
B = [FIELD([(v >> i) & 1 for i in range(8)]) for v in range(256)]
U = B[189]
CORRECTION = polynomial(2).pow_mod(8192, MODULUS)


def verify(line):
    p, i, j, *masks = map(int, line.split())
    if not (0 <= p <= 256 and 0 < i < 256 and 0 <= j < 256 and masks):
        raise ValueError('bad parameter')
    a, d = B[i], B[j]
    if not (U**2+U+1).is_zero() or int((a*d*U).trace()):
        raise ArithmeticError('cover does not split')
    if p == 256:
        f = (T**2*a+T+d)*L**2+(H**2*a+L*H)*U
    else:
        y, z = T+B[p], H+L*B[p]
        f = z**2*(y+a)+(L**2*a+L*z)*y**2*U+(z*y)**2*d
    factors = f.factor()[1]
    found = []
    for r, e in factors:
        if r.degree() == 4:
            norm = binary_norm(r, RING)
            found.extend([sum(int(c) << k for k, c in enumerate(norm))]*e)
    if sorted(set(found)) != sorted(set(masks)):
        raise ArithmeticError('quartic incidence mismatch')
    if any(r.degree() > 4 for r, _ in factors):
        return None
    if sorted(found) != masks:
        raise ArithmeticError('incorrect retained multiplicities')
    # Pack the exponents of Y and Z in radix 17 through the coefficient norm.
    y, z = T**17, T
    if p == 256:
        form = y**2*a+y+d+(z**2*a+z)*U
    else:
        y, z = y+B[p], z+B[p]
        form = z**2*(y+a)+y**2*(z+a)*U+(y*z)**2*d
    packed = binary_norm(form, RING)
    source = polynomial(sum(int(c) << (256*(k//17)+k%17) for k,c in enumerate(packed)))
    if binary_norm(f, RING).pow_mod(256, MODULUS) != CORRECTION*source % MODULUS:
        raise ArithmeticError('incorrect original-field identity')
    return line


def run(args, path):
    hits = path/'hits'
    hits.write_bytes(gzip.decompress(HITS.read_bytes()))
    check_digest(hits, 'd564918660405474d1df0d90fe0719275ffd8c1154fc510056886a8628897b12')
    if args.scan and subprocess.check_output([args.scan.resolve()]) != hits.read_bytes():
        raise ArithmeticError('scan mismatch')
    rows = path/'covers'
    with ProcessPoolExecutor(args.workers) as pool, hits.open('rb') as src, rows.open('wb') as dst:
        for row in pool.map(verify, src, chunksize=256):
            if row:
                dst.write(row)
    check_digest(rows, 'f4561be65b121b57ef5c6437507edb4ab765d5ef8c72565b842a08f71e1b44c7')
    masks = {int(m) for line in hits.read_bytes().splitlines() for m in line.split()[3:]}
    if len(masks) != 523234:
        raise ArithmeticError('unexpected mask count')
    print('Verified 464260 hits, 55722 retained equations,', len(masks), 'distinct masks', flush=True)
    if args.bulk:
        optimize(args, path, rows, masks)


def optimize(args, path, rows, masks):
    for name, digest in DIGESTS.items():
        check_digest(args.bulk/name, digest)
    check_digest(args.bulk/'equations', '59178cf65359ee28615553ad60681aade640355878ba1078202b3a78338757c2')
    inputs = [args.bulk/name for name in ('equations', *DIGESTS)]
    circles = path/'hermitian'
    circles.write_bytes(gzip.decompress(ARCHIVE.read_bytes()))
    check_digest(circles, 'b46a3d5716ec5cde1a2fa0d66f161a8fc6176530fdf99518f7e8316a4513d037')
    joint = path/'joint'
    joint.write_bytes(circles.read_bytes()+rows.read_bytes())

    def solve(stream, prefix, digest):
        extra, choices = path/(prefix+'extra'), path/(prefix+'choices')
        report = subprocess.check_output([args.components.resolve(), *inputs, stream, extra, choices],
                                         text=True)
        check_digest(extra, digest)
        return {int(line.split()[0]) for line in extra.read_bytes().splitlines()}, report

    old, _ = solve(circles, 'old-', '01ef21686abe6b514597683e7fd391cbc2c2b531212acde58fe3f67c7495b093')
    new, report = solve(joint, '', '1da43f2ee51bbdaa2bacc0ad0428b1812ba7063722b1c8d582ca0a327c997dba')
    check_digest(path/'choices', '713e731e05c0b9c6ed6e8b9af50513f8b45179d84f568fc6d1abf208e9083bd8')
    print(report, end='', flush=True)
    if not old < new or len(new-old) != 28779 or report.splitlines() != [
            'round 1 32390', 'round 2 3008', 'round 3 166', 'round 4 5', 'round 5 0',
            'additional-individual 4858 4984 9184', 'remaining 17583301 17622292 32779803',
            'components 5903833 cyclic 127 largest 14', 'rows 6790403 rank 6790276 total 13143988',
            'saved 230304 230838 584169', 'minimum 17352997 17391454 32195634']:
        raise ArithmeticError('unexpected elimination results')

    def untouched(files):
        counts = incidence(args.incidence.resolve(), files)
        return [counts[i][0]-counts[3][i] for i in range(3)]

    def subset(labels):
        files = []
        for original in inputs[2:]:
            small = path/('subset-'+original.name)
            with original.open('rb') as src, small.open('wb') as dst:
                for line in src:
                    if int(line.split()[0]) in labels:
                        dst.write(line)
            files.append(small)
        return untouched(files)

    direct, reached = subset(new-old), subset(masks)
    lower = [x-y for x, y in zip(untouched(inputs[2:]), reached)]
    if direct != [1886, 1947, 3576] or reached != [35662, 35718, 66485]:
        raise ArithmeticError('unexpected incidence overlap')
    if lower != [9117878, 9140916, 17000907]:
        raise ArithmeticError('unexpected lower bounds')
    print('New individual reductions outside earlier families', direct)
    print('Newly reachable', reached)
    print('Untouched by all three families', lower)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('scan', 'bulk', 'components', 'incidence', 'output'):
        parser.add_argument('--'+name, type=Path)
    parser.add_argument('--workers', type=int, default=4)
    args = parser.parse_args()
    if sum(v is not None for v in (args.bulk, args.components, args.incidence)) not in (0, 3):
        parser.error('use --bulk, --components and --incidence together')
    if args.output:
        args.output.mkdir()
        run(args, args.output)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args, Path(tmp))
