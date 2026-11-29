"""Classify separable Frobenius maps through height 205 on all sparse degree-1229 fields.

Build check_1229_frobenius_height.cpp with NTL, GMP and OpenMP. The native
calculation takes the support list on stdin and returns its reconstructed maps.
"""
import argparse
import csv
import gzip
import hashlib
import io
import subprocess
from pathlib import Path

from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST


def verify(output, taps):
    expected = [(i, 10, 205) for i, row in enumerate(taps)
                if all(t <= 205 or t >= 1024 for t in row)]
    lines = output.splitlines()
    if lines.pop() != f'TOTAL {len(taps)}':
        raise ArithmeticError('incomplete native census')
    actual = [tuple(map(int, line.split())) for line in lines]
    if actual != expected or len(actual) != 12603:
        raise ArithmeticError('unexpected list of rational Frobenius maps')
    print(f'Checked all {len(taps)} reciprocal pairs. The minimum nonidentity separable height is 205.')
    print(f'Exactly {2*len(expected)} pentanomials attain it, all at shift ten.')


def read_supports():
    raw = gzip.decompress(SUPPORTS.read_bytes())
    if hashlib.sha256(raw).hexdigest() != SUPPORT_DIGEST:
        raise ArithmeticError('incorrect complete sparse-support input')
    rows = csv.DictReader(io.StringIO(raw.decode()))
    taps = [tuple(int(row[k]) for k in ('a', 'b', 'c')) for row in rows]
    if len(taps) != 319583:
        raise ArithmeticError('incomplete support list')
    return taps


def main(backend):
    taps = read_supports()
    payload = ''.join(f'{a} {b} {c}\n' for a, b, c in taps)
    run = subprocess.run([backend.resolve()], input=payload, capture_output=True,
                         text=True, check=True)
    verify(run.stdout, taps)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    main(parser.parse_args().backend)
