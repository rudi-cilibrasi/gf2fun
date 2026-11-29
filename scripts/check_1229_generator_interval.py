"""Replay four centered logarithm searches in the degree-1229 common field.

Build check_1229_order_interval_relations.cpp with NTL, GMP, and OpenMP.
Each dense search uses a 4 GiB filter. --controls-only uses a small filter.
"""
import argparse
import json
import subprocess
from pathlib import Path

from check_degree_1229 import COFACTOR, KNOWN, N
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import CANDIDATES, mask_of


def search(backend, field, base, target, baby_bits, giant_bits):
    values = (field, base, target)
    result = subprocess.run([backend.resolve(), str(baby_bits), str(giant_bits), 'log'],
                            input=' '.join(str(mask_of(v)) for v in values),
                            capture_output=True, text=True, check=True)
    solutions = [int(line.split()[-1]) for line in result.stdout.splitlines()
                 if line.startswith('centered logarithm ')]
    if not result.stdout.splitlines()[0].endswith(f'{len(solutions)} field matches.'):
        raise ArithmeticError('inconsistent field-match count')
    return sorted(solutions)


def main(backend, controls_only):
    row = next(r for r in json.loads((DATA/'degree-1229-frobenius-models.json').read_text())
               if r['q'] == 1024)
    certificate = json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())
    assert int(row['modulus_hex'], 16) == int(certificate['modulus_hex'], 16)
    f = polynomial(int(row['modulus_hex'], 16))
    h = polynomial(2).pow_mod(KNOWN, f)
    for exponent in (-(1 << 31), -1234567, 789012, (1 << 31)-1):
        planted = h.pow_mod(exponent % COFACTOR, f)
        assert search(backend, f, h, planted, 16, 16) == [exponent]
    print('Verified both endpoints and both interior signs on a planted interval.', flush=True)
    if controls_only:
        return
    for name, taps in CANDIDATES.items():
        root = polynomial(int(row['sparse_root_hex'][name], 16))
        if modulus(N, taps).compose_mod(root, f) != 0:
            raise ArithmeticError('incorrect common-field sparse root')
        sparse = root.pow_mod(KNOWN, f)
        for base, target in ((h, sparse), (sparse, h)):
            assert search(backend, f, base, target, 29, 30) == []
            assert base.pow_mod(1 << 58, f) != target
        print(f'{name}: both projected equations excluded through absolute exponent 2^58.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    parser.add_argument('--controls-only', action='store_true')
    args = parser.parse_args()
    main(args.backend, args.controls_only)
