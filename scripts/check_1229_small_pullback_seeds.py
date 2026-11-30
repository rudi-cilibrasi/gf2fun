"""Verify the smallest infinite quadratic pullback seed and known order components.

Build check_1229_small_pullback_seeds.cpp with C++17 and NTL. Run this script
with python-flint and --backend pointing to the resulting executable.
"""
import argparse
import gzip
import json
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import CERTIFICATE, binary_polynomial, scalar
from check_1229_height_two_pullback_towers import certify_orbit, height, pullback
from check_degree_1229 import PRIMES


SEEDS = (
    (582, 261, 858, 531, 1),
    (431, 871, 637, 951, 449, 205, 691, 230, 969, 377, 520, 1),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', type=Path, required=True)
    args = parser.parse_args()
    base = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var='z')
    ring = fq_default_poly_ctx(base)
    constants = [scalar(i, base) for i in range(1024)]
    u, v = constants[6], constants[285]
    checks, maximum = certify_orbit(u, v)
    assert maximum is None and len(checks) == 33
    for coefficients in SEEDS:
        seed = ring([constants[c] for c in coefficients])
        assert height(seed, checks) is None
        for i in range(6):
            assert seed.degree() == (len(coefficients)-1) << i
            assert seed.is_irreducible()
            if i != 5:
                seed = pullback(seed, u, v)
        print(f'Degree {len(coefficients)-1}: all 33 trace flags and six direct irreducibilities passed.')

    with gzip.open(CERTIFICATE, 'rt') as stream:
        model, = [row for row in json.load(stream)['models'] if (row['u'], row['v']) == (6, 285)]
    lines = [str(int(model[k], 16)) for k in ('binary_modulus_hex', 'constant_generator_hex')]
    lines.extend(str(int(s, 16)) for s in
                 (model['sparse_root_hex']['seroussi'], model['certified_generator_hex']))
    lines.extend(' '.join(map(str, (len(c)-1, *c))) for c in SEEDS)
    run = subprocess.run([str(args.backend.resolve())], input='\n'.join(lines)+'\n',
                         text=True, check=True, capture_output=True)
    census, *records = run.stdout.splitlines()
    assert census == 'No monic polynomials survive in degrees 1, 2, 3.'
    print(census)
    actual = {}
    for record in records:
        degree, prime, label, *indices = record.split()
        key = degree, int(prime)
        assert label == 'failures' and key not in actual
        actual[key] = tuple(map(int, indices))
    names = [str(len(c)-1) for c in SEEDS]+["seroussi", "generator"]
    expected = {(name, p): () for name in names for p in PRIMES}
    assert actual == expected, actual
    for degree, prime in sorted(actual):
        print(f'Seed {degree}, prime {prime}: all 1,229 norm phases pass.')


if __name__ == '__main__':
    main()
