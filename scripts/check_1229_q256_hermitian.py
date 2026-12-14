"""Verify the Hermitian degree-32 reductions for degree 1229.

By default check each original field identity with FLINT. Pass --scan with
the compiled Hermitian scanner to regenerate all rows. To check the support
minima, pass --bulk with the retained --output directory from
check_1229_q256_bulk.py --forest and pass the compiled --components and
--incidence executables. The latter must support --hermitian.
"""
import argparse
import gzip
import json
import subprocess
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from check_1229_cubic_constant_descent import coefficient_norm, field_context, map_polynomials
from check_1229_q256_bulk import DIGESTS, check_digest
from check_factor_base import DATA, polynomial

ARCHIVE = DATA / 'degree-1229-q256-hermitian.txt.gz'
FIELD, RING = field_context(16, 0x1002d)
T = RING.gen()
H0, H1 = map_polynomials(T)
MODEL, = (v for v in json.loads((DATA/'degree-1229-frobenius-models.json').read_text())
          if v['q'] == 256)
MODULUS = polynomial(int(MODEL['modulus_hex'], 16))
CORRECTION = polynomial(2).pow_mod(8192, MODULUS)


def verify(line):
    a, s, e, *masks = map(int, line.split())
    if a not in (0, 1) or not (0 <= s < 65536 and 0 <= e < 65536 and 1 <= len(masks) <= 3):
        raise ArithmeticError('invalid row')
    c, d = [FIELD([(v >> i) & 1 for i in range(16)]) for v in (s, e)]
    b = c.frobenius(8)
    if a*d == c*b or d.frobenius(8) != d:
        raise ArithmeticError('singular form or wrong constant field')
    compact = (a*T+b)*H0 + (c*T+d)*H1
    # Encode the two exponents in radix 17 before taking the norm.
    packed = coefficient_norm(a*T**18+c*T**17+b*T+d, 16)
    source = polynomial(sum(int(z) << (256*(j//17)+j%17) for j, z in enumerate(packed)))
    norm = coefficient_norm(compact, 16)
    extra = norm
    for mask in masks:
        p = polynomial(mask)
        extra, rem = divmod(extra, p)
        if rem or p.degree() != 32 or p.factor()[1] != [(p, 1)]:
            raise ArithmeticError('incorrect compact target')
    if any(16 % f.degree() for f, _ in extra.factor()[1]):
        raise ArithmeticError('unsupported residual')
    if norm.pow_mod(256, MODULUS) != CORRECTION*source % MODULUS:
        raise ArithmeticError('incorrect identity in the degree-1229 field')
    return len(masks)


def incidence(executable, files):
    output = subprocess.check_output([executable, *files, '--hermitian'], text=True)
    return [list(map(int, line.split())) for line in output.splitlines()]


def optimize(args, path, rows):
    for name, digest in DIGESTS.items():
        check_digest(args.bulk/name, digest)
    check_digest(args.bulk/'equations', '59178cf65359ee28615553ad60681aade640355878ba1078202b3a78338757c2')
    inputs = [args.bulk/name for name in ('equations', *DIGESTS)]
    extra, changes = path/'extra', path/'choices'
    output = subprocess.check_output([args.components.resolve(), *inputs, rows, extra, changes],
                                     text=True)
    print(output, end='', flush=True)
    if output.splitlines() != [
            'round 1 6201', 'round 2 552', 'round 3 37', 'round 4 0',
            'additional-individual 899 925 1702', 'remaining 17587260 17626351 32787285',
            'components 5884271 cyclic 127 largest 14', 'rows 6764698 rank 6764571 total 13089504',
            'saved 229357 229982 581885', 'minimum 17357903 17396369 32205400']:
        raise ArithmeticError('component counts')
    check_digest(extra, '01ef21686abe6b514597683e7fd391cbc2c2b531212acde58fe3f67c7495b093')
    check_digest(changes, 'b672662054f05a2d4d2aade64e85937aa2c94899ef54e4075da1028fb54f1fbb')
    new = {int(line.split()[0]) for line in extra.read_text().splitlines()}
    if len(new) != 6790:
        raise ArithmeticError('duplicate reductions')
    files = []
    for original in inputs[2:]:
        small = path/('new-'+original.name)
        with original.open() as stream, small.open('w') as dst:
            for line in stream:
                if int(line.split()[0]) in new:
                    dst.write(line)
        files.append(small)
    binary = args.incidence.resolve()
    matched = incidence(binary, files)
    if [row[0] for row in matched[:3]] != [423, 453, 824] or matched[3] != [423, 453, 824]:
        raise ArithmeticError('unexpected cubic obstruction overlap')
    full = incidence(binary, inputs[2:])
    if full[3:] != [[35924, 36123, 67023], [36348, 36265, 67644]]:
        raise ArithmeticError('unexpected Hermitian incidence')
    bounds = [full[i][0]-full[3][i] for i in range(3)]
    if bounds != [9153540, 9176634, 17067392]:
        raise ArithmeticError('incorrect untouched counts')
    print('New reductions outside the cubic family', matched[3])
    print('Untouched by both families', bounds)


def run(args, path):
    rows = path/'hermitian'
    data = gzip.decompress(ARCHIVE.read_bytes())
    rows.write_bytes(data)
    check_digest(rows, 'b46a3d5716ec5cde1a2fa0d66f161a8fc6176530fdf99518f7e8316a4513d037')
    if args.scan and subprocess.check_output([args.scan.resolve()]) != data:
        raise ArithmeticError('scan mismatch')
    with ProcessPoolExecutor(args.workers) as pool:
        counts = list(pool.map(verify, data.splitlines(), chunksize=64))
    if [counts.count(i) for i in (1, 2, 3)] != [4400, 23213, 21640]:
        raise ArithmeticError('row counts')
    print('Verified', len(counts), 'Hermitian identities', flush=True)
    if args.bulk:
        optimize(args, path, rows)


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
