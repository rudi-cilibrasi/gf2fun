"""Rebuild and certify all pentanomial root coordinates in one degree-1229 field.

Compile the matching C++17 backend with NTL, GMP and OpenMP. By default the
raw coordinates are temporary. --write-coordinates FILE retains them and
--read-coordinates FILE independently verifies an existing catalogue.
"""
import argparse
import csv
import gzip
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path

from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of, period_polynomial

N = 1229
RECORD_BYTES = 160


def catalog(backend, read, write):
    contents = gzip.decompress(SUPPORTS.read_bytes())
    if hashlib.sha256(contents).hexdigest() != SUPPORT_DIGEST:
        raise ArithmeticError('incorrect irreducible support input')
    with gzip.open(SUPPORTS, 'rt', newline='') as source:
        taps = [tuple(int(r[k]) for k in ('a', 'b', 'c')) for r in csv.DictReader(source)]
    field = next(r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text())
                 if r['q'] == 1024)
    modulus, period = (int(field[k], 16) for k in ('modulus_hex', 'period_hex'))
    reference = json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())
    if (modulus != int(reference['modulus_hex'], 16)
            or period_polynomial(N).compose_mod(polynomial(period), polynomial(modulus)) != 0):
        raise ArithmeticError('incorrect period or certified field')
    payload = [f'{modulus} {period}', *(' '.join(map(str, t)) for t in taps)]
    expected = json.loads((DATA/'degree-1229-common-root-coordinates.json').read_text())
    with tempfile.TemporaryDirectory() as tmp:
        records = read or write or Path(tmp)/'coordinates.bin'
        report = Path(tmp)/'minima.tsv'
        subprocess.run([backend.resolve(), 'read' if read else 'write', records, report],
                       input='\n'.join(payload)+'\n', text=True, check=True)
        checksum = hashlib.sha256()
        minima = {}
        with records.open('rb') as raw, report.open() as stats:
            for i, t in enumerate(taps):
                for k in (0, 1):
                    pair, orientation, d, j, w, h = map(int, stats.readline().split())
                    data = raw.read(RECORD_BYTES)
                    value = int.from_bytes(data, 'little')
                    if (len(data) != RECORD_BYTES or value.bit_length() > N
                            or (i, k) != (pair, orientation)):
                        raise ArithmeticError('invalid coordinate record')
                    checksum.update(data)
                    support = list(t if k == 0 else (N-e for e in reversed(t)))
                    for key, weight, shift in [('degree', d, j), ('weight', w, h),
                                               ('normal', value.bit_count(), None)]:
                        if key not in minima or weight < minima[key]['minimum']:
                            minima[key] = {'minimum': weight, 'witnesses': []}
                        if weight == minima[key]['minimum']:
                            minima[key]['witnesses'].append([i, k, support, shift])
            if raw.read(1) or stats.readline():
                raise ArithmeticError('unexpected extra coordinates')
        basis = []
        f = polynomial(modulus)
        conjugate = polynomial(period)
        for _ in range(N):
            basis.append(mask_of(conjugate))
            conjugate = conjugate*conjugate % f
        with records.open('rb') as raw:
            for key in ('degree', 'weight'):
                (i, k, support, shift), = minima[key]['witnesses']
                raw.seek((2*i+k)*RECORD_BYTES)
                bits = int.from_bytes(raw.read(RECORD_BYTES), 'little')
                packed = 0
                for j, vector in enumerate(basis):
                    if (bits >> j) & 1:
                        packed ^= vector
                element = polynomial(packed)
                ties = []
                for j in range(N):
                    packed = mask_of(element)
                    score = packed.bit_length()-1 if key == 'degree' else packed.bit_count()
                    if score == minima[key]['minimum']:
                        ties.append(j)
                        minima[key]['polynomial_hex'] = hex(packed)
                        sparse = polynomial((1 << N) + 1 + sum(1 << e for e in support))
                        if sparse.compose_mod(element, f) != 0:
                            raise ArithmeticError('incorrect extremal polynomial')
                    element = element*element % f
                if ties != [shift]:
                    raise ArithmeticError('incorrect multiplicity of the minimum')
    actual = {'count': 2*len(taps), 'sha256': checksum.hexdigest(), **minima}
    if actual != expected:
        raise ArithmeticError('incorrect root census or extrema')
    print(f'Checked {actual["count"]} oriented polynomials and {N*actual["count"]} roots.')
    for k, v in minima.items():
        print(k, v['minimum'], v['witnesses'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--read-coordinates', type=Path)
    group.add_argument('--write-coordinates', type=Path)
    args = parser.parse_args()
    catalog(args.backend, args.read_coordinates, args.write_coordinates)
