"""Replay the cubic pencil search, verify every reduction and intersect both actual numerators.

Compile check_1229_q256_bulk.cpp (AVX2 and GFNI), check_1229_q256_bulk_ntl.cpp
and check_1229_q256_numerator.cpp. Pass their executables in that order.
The three large text streams are regenerated locally, about 630 MiB total.
Pass --forest with the fourth executable to optimize both products, using
about 220 MiB more for equations and row adjustments. Pass --incidence with
check_1229_q256_incidence.cpp to test the entire cubic family.
"""
import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from itertools import combinations
from pathlib import Path

from check_1229_q256_cubic_cover import (
    DATA, binary_norm, field_context, map_polynomials, polynomial, verify_cubic_identity,
)

DIGESTS = {
    'solutions': 'd43045251387224e8ee5fb6bb803492067a203e7c002dd1077002d469ff9ac2f',
    'product.txt': '8c3776f9ac872728069dd9be5f0988374d2316ed957e0e42de58cd6e07e94f3d',
    'seroussi.txt': '0e2f8e2551d0a46b779b52d6f19247b56eeb80ff840df2fdf42c8af772a6a30b',
}
ROUNDS = [5760688, 506429, 46284, 4281, 421, 37, 2, 1, 0]
COUNTS = [[17588159, 793011, 70286, 6404, 604, 58, 3, 2, 0],
          [17627276, 792200, 69515, 6421, 586, 56, 7, 1, 0]]


def sample(path):
    """Use FLINT to check one field identity per nonempty round."""
    field, ring = field_context(8, 0x11b)
    t = ring.gen()
    h, l = map_polynomials(t)
    model, = (row for row in json.loads((DATA/'degree-1229-frobenius-models.json').read_text())
              if row['q'] == 256)
    modulus = polynomial(int(model['modulus_hex'], 16))
    seen = set()
    with path.open() as stream:
        for line in stream:
            mask, code, level = map(int, line.split())
            if level in seen:
                continue
            a, b, c, d = [field([(v >> i) & 1 for i in range(8)])
                          for v in code.to_bytes(4, 'big')]
            minors = [a*d+b*c, a, b, c, d, field.one()]
            coeffs = [[field.zero() for _ in range(3)] for _ in range(3)]
            for (j, i), v in zip(combinations(range(4), 2), minors, strict=True):
                for s in range(i-j):
                    coeffs[i-1-s][j+s] += v
            compact = sum((ring([coeffs[i][j]])*h**i*l**(2-i)*t**j
                           for i in range(3) for j in range(3)), ring.zero())
            target = polynomial(mask)
            residual, rem = divmod(binary_norm(compact, ring), target)
            if rem:
                raise ArithmeticError('missing binary target')
            verify_cubic_identity(target, residual, coeffs, ring, modulus)
            seen.add(level)
            if len(seen) == 8:
                break
    if seen != set(range(1, 9)):
        raise ArithmeticError('missing sample')


def check_digest(path, expected):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024*1024), b''):
            digest.update(chunk)
    if digest.hexdigest() != expected:
        raise ArithmeticError(f'unexpected stream {path}')


def run(args, directory):
    solutions, product, seroussi = (directory/name for name in DIGESTS)
    extra = [directory/'equations'] if args.forest else []
    report = subprocess.check_output([args.search.resolve(), solutions, *extra], text=True)
    print(report, end='', flush=True)
    expected = ['13550405 equations on 20023451 labels']
    expected += [f'round {i} new {count}' for i, count in enumerate(ROUNDS, 1)]
    if report.splitlines() != expected:
        raise ArithmeticError('unexpected scan counts')
    sample(solutions)
    subprocess.run([sys.executable, Path(__file__).with_name('check_1229_q256_numerator.py'),
                    args.numerator.resolve(), '--labels', directory], check=True)
    for name, expected in DIGESTS.items():
        check_digest(directory/name, expected)
    report = subprocess.check_output([args.audit.resolve(), solutions, product, seroussi, *extra],
                                     text=True)
    first, *rest = report.splitlines()
    if args.forest:
        check_digest(extra[0], '59178cf65359ee28615553ad60681aade640355878ba1078202b3a78338757c2')
        if rest.pop(0) != 'Verified 13550405 equations':
            raise ArithmeticError('missing equation verification')
    if (first != 'Verified 6318143 reductions' or
            [list(map(int, row.split())) for row in rest] != COUNTS):
        raise ArithmeticError('unexpected overlap')
    print(first)
    for path, row in zip((product, seroussi), COUNTS, strict=True):
        print(path.stem, 'reduced', sum(row[1:]), 'remaining', row[0])

    if args.forest:
        changes = directory/'changes'
        report = subprocess.check_output([args.forest.resolve(), *extra, solutions,
                                          product, seroussi, changes], text=True)
        sizes = [4341403, 1167011, 248144, 70335, 19018, 5836, 1840, 540, 175, 51, 26, 1, 3]
        expected = ['original 18458527 18496062 34408207',
                    'after-singletons 17588159 17627276 32788987',
                    'rows 5596869 1127028 labels 12835794 869514']
        expected += [f'size {i} {n}' for i, n in enumerate(sizes, 2)]
        expected += ['saved 227918 228446 578466', 'minimum 17360241 17398830 32210521']
        if report.splitlines() != expected:
            raise ArithmeticError('forest counts')
        check_digest(changes, '500d433dc9e05c6e792924a582d181fb7e71f607833743a6b32cf9098d81abe3')
        print(report, end='')

    if args.incidence:
        report = subprocess.check_output([args.incidence.resolve(), product, seroussi], text=True)
        if [list(map(int, row.split())) for row in report.splitlines()] != [
                [9189464, 72573, 9196206, 284], [9212757, 72545, 9210478, 282],
                [17134415, 135042, 17138220, 530]]:
            raise ArithmeticError('cubic incidence counts')
        print('Cubic pencil incidence (none, one, two, degenerate):')
        print(report, end='')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('search', 'audit', 'numerator'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--incidence', type=Path, help='compiled check_1229_q256_incidence.cpp')
    parser.add_argument('--forest', type=Path, help='compiled check_1229_q256_forest.cpp')
    parser.add_argument('--output', type=Path, help='keep all streams in a new directory')
    args = parser.parse_args()
    if args.output:
        args.output.mkdir()
        run(args, args.output)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args, Path(tmp))
