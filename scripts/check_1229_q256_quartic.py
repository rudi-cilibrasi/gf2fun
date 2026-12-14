"""Verify quartic pencils with no degree-32 source factors.

Default: FLINT refactorization of all archived incidences, plus original
field identities and source splitting for the retained rows. For a full
replay use --scan with the compiled quartic scanner and supply --bulk
(the --forest output directory of check_1229_q256_bulk.py), --components
and --incidence (compiled executables). Pass --previous with the biquadratic
verifier output directory to reuse its checked rows. Use --output to keep streams.
"""
import argparse
import gzip
import subprocess
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from check_1229_q256_biquadratic import B, H, L, RING, T, HITS as PREVIOUS
from check_1229_q256_bulk import DIGESTS, check_digest
from check_1229_q256_cubic_cover import binary_norm
from check_1229_q256_hermitian import ARCHIVE, DATA, MODULUS, incidence, polynomial

HITS = DATA / 'degree-1229-q256-quartic.txt.gz'
X = polynomial(2)
CORRECTION = X.pow_mod(12288, MODULUS)


def verify(line):
    p, i, j, *masks = map(int, line.split())
    if not (0 <= p <= 256 and 0 < i < 256 and 0 <= j < 256 and masks):
        raise ValueError('bad parameter')
    a, d = B[i], B[j]
    if p == 256:
        f = (L+(H+L*T)*a)**3+(T*a+d)*(L*d+H*a)*L**2
    else:
        y, z = T+B[p], H+L*B[p]
        f = (y*z+(z+L*y)*a)**3+(y*d+a)*(z*d+L*a)*(y*z)**2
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

    # Pack the two exponents in radix 25 before taking the coefficient norm.
    y, z = T**25, T
    if p == 256:
        form = ((y+z)*a+1)**3+(y*a+d)*(z*a+d)
    else:
        y, z = y+B[p], z+B[p]
        form = (y*z+(z+y)*a)**3+(y*d+a)*(z*d+a)*(y*z)**2
    packed = binary_norm(form, RING)
    source = polynomial(sum(int(c) << (256*(k//25)+k%25) for k, c in enumerate(packed)))
    if binary_norm(f, RING).pow_mod(256, MODULUS) != CORRECTION*source % MODULUS:
        raise ArithmeticError('incorrect original-field identity')
    # Check all source roots, allowing multiplicities in the binary norm.
    split = (X.pow_mod(1 << 16, source)+X)*(X.pow_mod(1 << 24, source)+X)
    if split.pow_mod(32, source):
        raise ArithmeticError('source root outside the permitted fields')
    return (' '.join(map(str, [p, i, j, *sorted(found)]))+'\n').encode()


def check_archive(args, path):
    hits = path/'hits'
    hits.write_bytes(gzip.decompress(HITS.read_bytes()))
    check_digest(hits, '29ff1fd0750b987c0c8d2e85c87d32138e446d682a5b61590c058169826377c7')
    if args.scan and subprocess.check_output([args.scan.resolve()]) != hits.read_bytes():
        raise ArithmeticError('scan mismatch')
    rows = path/'quartics'
    with ProcessPoolExecutor(args.workers) as pool, hits.open('rb') as src, rows.open('wb') as dst:
        for row in pool.map(verify, src, chunksize=256):
            if row:
                dst.write(row)
    return hits, rows


def labels(path):
    return {int(m) for line in path.read_bytes().splitlines() for m in line.split()[3:]}


def optimize(args, path, hits, rows):
    for name, digest in DIGESTS.items():
        check_digest(args.bulk/name, digest)
    check_digest(args.bulk/'equations', '59178cf65359ee28615553ad60681aade640355878ba1078202b3a78338757c2')
    inputs = [args.bulk/name for name in ('equations', *DIGESTS)]
    earlier = path/'earlier'
    earlier.write_bytes(gzip.decompress(PREVIOUS.read_bytes()))
    check_digest(earlier, 'd564918660405474d1df0d90fe0719275ffd8c1154fc510056886a8628897b12')
    previous_masks = labels(earlier)
    retained = path/'retained'
    # The earlier replay certifies these two exact streams. Reconstruct
    # its retained rows from the published list of all previous incidences.
    # Load the verified output if supplied, otherwise refactor the old rows.
    if args.previous:
        retained.write_bytes((args.previous/'joint').read_bytes())
    else:
        from check_1229_q256_biquadratic import verify as verify_previous
        with retained.open('wb') as dst, earlier.open('rb') as src, ProcessPoolExecutor(args.workers) as pool:
            dst.write(gzip.decompress(ARCHIVE.read_bytes()))
            for row in pool.map(verify_previous, src, chunksize=256):
                if row:
                    dst.write(row)
    check_digest(retained, '2fbdde9cbd6a36921a8a5aa9893eeb18fcf78bf7165718dcfbba3d1188001e4f')
    joint = path/'joint'
    joint.write_bytes(retained.read_bytes()+rows.read_bytes())

    def solve(stream, prefix, digest):
        extra, choices = path/(prefix+'extra'), path/(prefix+'choices')
        report = subprocess.check_output([args.components.resolve(), *inputs, stream, extra, choices],
                                         text=True)
        check_digest(extra, digest)
        return {int(line.split()[0]) for line in extra.read_bytes().splitlines()}, report

    old, _ = solve(retained, 'old-', '1da43f2ee51bbdaa2bacc0ad0428b1812ba7063722b1c8d582ca0a327c997dba')
    check_digest(path/'old-choices', '713e731e05c0b9c6ed6e8b9af50513f8b45179d84f568fc6d1abf208e9083bd8')
    new, report = solve(joint, '', '779dc5a110e508d8993ffe762108b7bcd38d3e676de67b5753e2ab5eb3a0a856')
    check_digest(path/'choices', 'b77a6004afbbba18fa9d70f1521ace6ec48d2f5003be4b0a336d88f617bbf3aa')
    print(report, end='', flush=True)
    if not old < new or len(new-old) != 290 or report.splitlines() != [
            'round 1 32656',
            'round 2 3032',
            'round 3 166',
            'round 4 5',
            'round 5 0',
            'additional-individual 4901 5028 9264',
            'remaining 17583258 17622248 32779723',
            'components 5904590 cyclic 127 largest 14',
            'rows 6791491 rank 6791364 total 13145366',
            'saved 230335 230867 584234',
            'minimum 17352923 17391381 32195489']:
        raise ArithmeticError('unexpected elimination results')

    def subset(values):
        files = []
        for original in inputs[2:]:
            small = path/('subset-'+original.name)
            with original.open('rb') as src, small.open('wb') as dst:
                for line in src:
                    if int(line.split()[0]) in values:
                        dst.write(line)
            files.append(small)
        counts = incidence(args.incidence.resolve(), files)
        return [counts[i][0]-counts[3][i] for i in range(3)]

    direct = subset(new-old-previous_masks)
    reached = subset(labels(hits)-previous_masks)
    lower = [x-y for x, y in zip([9117878, 9140916, 17000907], reached)]
    if direct != [10, 23, 30] or reached != [35488, 35545, 66234]:
        raise ArithmeticError('unexpected incidence overlap')
    print('New individual reductions outside earlier families', direct)
    print('Newly reachable', reached)
    print('Untouched by all families', lower)


def run(args, path):
    hits, rows = check_archive(args, path)
    check_digest(rows, '253023251875670dc60fdcd72b58173588bf5289ed499835b85a8afb19c5593e')
    if len(labels(hits)) != 523366:
        raise ArithmeticError('unexpected mask count')
    print('Verified 463907 quartic incidences and', len(rows.read_bytes().splitlines()),
          'original-field equations', flush=True)
    if args.bulk:
        optimize(args, path, hits, rows)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('scan', 'bulk', 'previous', 'components', 'incidence', 'output'):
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
