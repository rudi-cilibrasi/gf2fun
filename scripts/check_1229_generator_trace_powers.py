"""Compare the 230 million generator powers against conjugate products and the sparse roots.

Build check_1229_generator_trace_powers.cpp with NTL and OpenMP. Supply the
image and identity arrays for the chosen projection from
check_1229_conjugate_power_transfers.cpp. The working directory retains 46
40-MB key files and needs another 5 GB of temporary space during the join.
Requires NumPy and python-flint.
"""
import argparse
import csv
import gzip
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
import subprocess
import tempfile

import numpy as np
from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N
from check_factor_base import DATA

COUNT = 5000000
ROOTS = 319583
COLUMNS = 1226
CONTROLS = ((0, 12345), (191, 4323105), (281, 9999999))


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def power(backend, model, exponent):
    process = subprocess.run([backend, 'power'], input=f'{model} {exponent}\n', text=True,
                             check=True, capture_output=True)
    return tuple(map(int, process.stdout.split()))


def multiplier(shift):
    return (1 << shift)+1 if shift else 1


def generate(args, model, projection, shifts, certificate):
    paths = []
    for shift in shifts:
        path = args.directory/f'{args.side}-{shift}.bin'
        if not path.is_file():
            with tempfile.TemporaryDirectory(dir=args.directory) as tmp:
                product = Path(tmp)/'keys'
                subprocess.run([args.backend, str(shift), str(COUNT), product],
                               input=f'{model} {projection}\n', text=True, check=True)
                require(digest(product) == certificate[str(shift)], 'generated keys differ')
                product.replace(path)
        else:
            require(digest(path) == certificate[str(shift)], f'incorrect existing {path.name}')
        require(path.stat().st_size == 8*COUNT, 'incorrect generator key count')
        paths.append(path)
    return paths


def locate(paths, keys):
    result = {key: [] for key in keys}
    for number, path in enumerate(paths):
        array = np.memmap(path, mode='r', dtype='<u8')
        for first in range(0, len(array), 1000000):
            block = array[first:first+1000000]
            for key in keys:
                result[key].extend((number, first+int(i)) for i in np.flatnonzero(block == key))
    return result


def comparison(args, paths, control_keys):
    require(args.images.stat().st_size == 8*ROOTS*COLUMNS and args.identities.stat().st_size == 8*ROOTS,
            'incorrect sparse array dimensions')
    with tempfile.TemporaryDirectory(dir=args.directory) as tmp:
        left, right = Path(tmp)/'generator', Path(tmp)/'sparse'
        a = np.empty(COUNT*len(paths), dtype='<u8')
        for i, path in enumerate(paths):
            a[i*COUNT:(i+1)*COUNT] = np.memmap(path, mode='r', dtype='<u8')
        a.sort()
        a.tofile(left)
        del a
        b = np.empty(ROOTS*(COLUMNS+1)+len(control_keys), dtype='<u8')
        b[:ROOTS*COLUMNS] = np.memmap(args.images, mode='r', dtype='<u8')
        b[ROOTS*COLUMNS:-len(control_keys)] = np.memmap(args.identities, mode='r', dtype='<u8')
        b[-len(control_keys):] = control_keys
        b.sort()
        b.tofile(right)
        del b
        run = subprocess.run([args.backend, 'join', left, right], text=True, check=True, capture_output=True)
    matched = list(map(int, run.stdout.split()))
    require(matched == sorted(set(matched)) and set(control_keys) <= set(matched), 'planted key lost in join')
    return matched


def sparse_models():
    require(hashlib.sha256(gzip.decompress(SUPPORTS.read_bytes())).hexdigest() == SUPPORT_DIGEST,
            'uncertified list of sparse polynomials')
    with gzip.open(SUPPORTS, 'rt') as stream:
        models = [(1 << N) | 1 | sum(1 << int(row[k]) for k in ('a', 'b', 'c'))
                  for row in csv.DictReader(stream)]
    require(len(models) == ROOTS, 'incomplete sparse supports')
    return models


def sparse_controls(args, models, projection):
    images = np.memmap(args.images, mode='r', dtype='<u8')
    identities = np.memmap(args.identities, mode='r', dtype='<u8')
    for row, j, sign in ((0, 2, 1), (0, 614, -1), (ROOTS//2, 191, -1), (ROOTS-1, 614, 1)):
        key, _ = power(args.backend, models[row], projection*((1 << j)+sign))
        column = 2*(j-2)+int(sign == -1)
        require(int(images[row*COLUMNS+column]) == key, 'incorrect sparse conjugate-product key')
    for row in (0, ROOTS-1):
        key, _ = power(args.backend, models[row], projection)
        require(int(identities[row]) == key, 'incorrect sparse identity key')


def exact_matches(args, model, projection, shifts, paths, matched, models):
    sparse = locate((args.images, args.identities), matched)
    real = [key for key in matched if sparse[key]]
    if not real:
        return [], 0
    gen = locate(paths, real)
    exact = []
    for key in real:
        for block, index in gen[key]:
            shift, odd = shifts[block], 2*index+1
            code, left = power(args.backend, model, projection*multiplier(shift)*odd)
            require(code == key, 'generator key disagrees with direct calculation')
            reciprocal = int(f'{left:0{N+1}b}'[::-1], 2)
            for side, index in sparse[key]:
                if side == 0:
                    row, col = divmod(index, COLUMNS)
                    j, sign = 2+col//2, 1-2*(col%2)
                    exponent = (1 << j)+sign
                else:
                    row, j, sign, exponent = index, 0, 0, 1
                check, right = power(args.backend, models[row], projection*exponent)
                require(check == key, 'sparse key disagrees with direct calculation')
                if right in (left, reciprocal):
                    exact.append([shift, odd, row, j, sign])
    return exact, len(real)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    parser.add_argument('--side', choices=('raw', 'projected'), required=True)
    parser.add_argument('--images', required=True, type=Path)
    parser.add_argument('--identities', required=True, type=Path)
    parser.add_argument('--directory', required=True, type=Path)
    args = parser.parse_args()
    args.backend = args.backend.resolve()
    args.directory.mkdir(parents=True, exist_ok=True)
    records = json.loads((DATA/'degree-1229-generator-trace-powers.json').read_text())[args.side]
    model = int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'], 16)
    shifts = sorted(row[0] for row in json.loads((DATA/'degree-1229-primitive-power-weights.json').read_text())['block_minima'])
    require(len(shifts) == 46 and set(shifts) == {0} | {i for i in range(53, 282)
            if all(i % j for j in range(2, isqrt(i)+1))}, 'incorrect power shifts')
    require(all(gcd(multiplier(shift), GROUP) == 1 for shift in shifts), 'nonunit shift multiplier')
    require(all(gcd((1 << j)+sign, GROUP) == 1 for j in range(2, 615) for sign in (-1, 1)),
            'a sparse image changes the order of its root')
    largest = multiplier(max(shifts))*(2*COUNT-1)
    require(((1 << (N//2))+1)*largest < COFACTOR and 2*COUNT-1 < 1 << min(shifts[1:]),
            'the exponent ranges do not separate all reciprocal Frobenius orbits')
    projection = 1 if args.side == 'raw' else KNOWN
    require(digest(args.images) == records['images_sha256'] and digest(args.identities) == records['identities_sha256'],
            'sparse fingerprint array differs')
    models = sparse_models()
    sparse_controls(args, models, projection)
    paths = generate(args, model, projection, shifts, records['block_sha256'])
    controls = []
    for shift, odd in CONTROLS:
        exponent = projection*multiplier(shift)*odd
        key, polynomial = power(args.backend, model, (-exponent*(1 << 613)) % GROUP)
        independent, direct = power(args.backend, model, exponent)
        require(independent == key and int(f'{direct:0{N+1}b}'[::-1], 2) == polynomial,
                'reciprocal-Frobenius control failed')
        source = np.memmap(paths[shifts.index(shift)], mode='r', dtype='<u8')
        require(int(source[(odd-1)//2]) == key, 'incorrect source key for planted comparison')
        controls.append(key)
    require(len(set(controls)) == 3 and controls == records['control_keys'], 'incorrect controls')
    keys = comparison(args, paths, controls)
    exact, real_keys = exact_matches(args, model, projection, shifts, paths, keys, models)
    require(real_keys == records['sparse_key_matches'] and exact == records['exact_matches'],
            f'changed candidate matches: exact={exact}, keys={real_keys}')
    print(f'{args.side}: {COUNT*len(shifts):,} generator powers, {ROOTS*COLUMNS:,} sparse images and '
          f'{ROOTS:,} identities. {real_keys} sparse fingerprint matches; exact matches {exact}. '
          f'All {len(controls)} planted controls recovered.')


if __name__ == '__main__':
    main()
