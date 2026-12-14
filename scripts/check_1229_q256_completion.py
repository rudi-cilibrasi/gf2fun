"""Replay all remaining smooth cubic pencils in the binary q=256 model.

Pass the completion scanner, bulk_ntl, components, peel and coverage
executables in that order. Then give the replay directories from bulk
(--forest), quartic, paired and coverage. --table reuses the optional
last output of the coverage executable. --output retains the new streams.
"""
import argparse
import struct
import subprocess
import tempfile
from itertools import combinations
from pathlib import Path

from check_1229_q256_biquadratic import B, RING, T, H, L, MODULUS, polynomial
from check_1229_q256_bulk import DIGESTS, binary_norm, check_digest, verify_cubic_identity


def sample(chart, code, labels):
    a, b, c, d = (B[i] for i in code.to_bytes(4, 'big'))
    z, o = B[:2]
    minors = ((a*d+b*c, a, b, c, d, o),
              (d, b*c, b, c, o, z),
              (d, c, o, z, z, z),
              (d, c, z, o, z, z),
              (d, o, z, z, z, z))[chart]
    coeffs = [[z for _ in range(3)] for _ in range(3)]
    for (j, i), v in zip(combinations(range(4), 2), minors, strict=True):
        for s in range(i-j):
            coeffs[i-1-s][j+s] += v
    compact = sum((RING([coeffs[i][j]])*H**i*L**(2-i)*T**j
                   for i in range(3) for j in range(3)), RING.zero())
    target = polynomial(1)
    for mask in labels:
        target *= polynomial(mask)
    residual, rem = divmod(binary_norm(compact, RING), target)
    if rem:
        raise ArithmeticError('missing target')
    verify_cubic_identity(target, residual, coeffs, RING, MODULUS)


def extend(table, joint, add, full, safe):
    check_digest(table, 'd82671b8991ebfd78609efc8f272b745872b38592f7a56c564f6dd4dbc03ca89')
    with table.open() as f:
        block = {int(line.split()[0]) for line in f}
    counts, skipped = [0]*5, [0]*5
    with full.open('wb') as all_rows, safe.open('wb') as disjoint:
        for f in (all_rows, disjoint):
            f.write(joint.read_bytes())
        for chart, code, *low in struct.iter_unpack('<5I', add.read_bytes()):
            labels = [2**32+h for h in low if h]
            if counts[chart] < 8:
                sample(chart, code, labels)
            counts[chart] += 1
            row = (' '.join(map(str, (9, chart, code, *labels)))+'\n').encode()
            all_rows.write(row)
            if block.isdisjoint(low):
                disjoint.write(row)
            else:
                skipped[chart] += 1
    if counts != [910588, 87342, 530, 2072, 10] or skipped != [67857, 6138, 40, 0, 0]:
        raise ArithmeticError('incorrect chart counts')
    print('Verified 40 original-field identities. Supplementary rows', counts, 'excluded', skipped)


def run(args, path):
    cubic = args.bulk/'equations'
    paired = args.paired/'equations'
    joint = args.quartic/'joint'
    for name, digest in DIGESTS.items():
        check_digest(args.bulk/name, digest)
    check_digest(cubic, '59178cf65359ee28615553ad60681aade640355878ba1078202b3a78338757c2')
    check_digest(paired, '04b7dd1d73d73ac6a79c06e94673f909182c96f79d086e0b808d2e9708eb1374')
    check_digest(joint, 'b201bece2822db3c16651da1e56258b77cc947549de80ea0caecaeb429555c35')
    table = args.table
    if not table:
        table = path/'block'
        extra = args.coverage/'extra'
        check_digest(extra, '29f5c23f7c2cbc44299b44e18211a434c85910d0f638c678676d17cde643e73e')
        subprocess.run([args.cover.resolve(), paired, extra, cubic, joint, path/'missing',
                        path/'projected', path/'previous-pivots', table], check=True)
    add, full, safe = (path/k for k in ('add', 'full', 'safe'))
    subprocess.run([args.scan.resolve(), add], check=True)
    check_digest(add, '0a966b6c6d95d11914248b86efe85d6189bbaefb31d8f9baf5d62da005f7d7ad')
    subprocess.run([args.ntl.resolve(), '--completion', add], check=True)
    extend(table, joint, add, full, safe)
    for stream, rank, minima in [(full, 14090206, (17266690, 17305646, 32024690)),
                                 (safe, 14016212, (17271762, 17310613, 32035131))]:
        cmd = [args.components.resolve(), cubic, *(args.bulk/k for k in DIGESTS), stream,
               path/(stream.name+'-extra'), path/(stream.name+'-choices')]
        report = subprocess.check_output(cmd, text=True)
        print(report, end='', flush=True)
        lines = report.splitlines()
        if int(lines[-3].split()[-1]) != rank or tuple(map(int, lines[-1].split()[1:])) != minima:
            raise ArithmeticError('incorrect reduction')
    pivots = path/'paired-pivots'
    subprocess.run([args.peel.resolve(), paired, cubic, safe, args.bulk/'product.txt',
                    args.bulk/'seroussi.txt', pivots], check=True)
    check_digest(pivots, '09d419a26a6ffe6cc34816415b907382a665e83ef37762a3e51281a5b7f9abfa')
    total = 14016212+pivots.stat().st_size//8+6461648
    print('Combined pivots', total, 'remaining', 134215680-total)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('scan', 'ntl', 'components', 'peel', 'cover', 'bulk', 'quartic', 'paired',
                 'coverage', '--table', '--output'):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    if args.output:
        args.output.mkdir()
        run(args, args.output)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args, Path(tmp))
