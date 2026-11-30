"""Check 242 complete multiplicative orders and seven recalibrated Seroussi root equations.

Pass the executable built from check_1229_height_two_norm_bank.cpp with NTL and GMP.
Use CPython 3.11 with python-flint 0.9.0.
"""
import argparse
import gzip
import json
import struct
import subprocess
from itertools import combinations
from math import gcd
from pathlib import Path

from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA, polynomial


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_data(stem):
    path = DATA / ('degree-1229-' + stem)
    return json.loads(gzip.decompress(path.read_bytes()) if path.suffix == '.gz' else path.read_bytes())


def orders(backend, quartics, cubic):
    log = json.loads(cubic.read_text())
    c = int(log['cubic'])
    require(int(log['modulus']) == COFACTOR and 0 < c < COFACTOR, 'incorrect cubic cofactor log')
    primary = gzip.decompress((DATA/'degree-1229-seroussi-cubic-fibre-primary.bin.gz').read_bytes())
    extra = gzip.decompress(quartics.read_bytes())
    for raw, magic, size in [(primary, b'SCF1', 164), (extra, b'SCF2', 118)]:
        require(raw[:8] == struct.pack('<4sI', magic, 241) and len(raw) == 8 + 241*size,
                'incorrect quartic receipt')
    place = read_data('seroussi-sextic-pencils.json')['cubic']
    rows = [(int(place['target_mask'], 16), int(place['target_coordinate'], 16), c)]
    for j in range(241):
        at = 8 + 164*j
        mask = int.from_bytes(primary[at:at+6], 'little')
        coord = int.from_bytes(primary[at+6:at+160], 'little')
        e = int.from_bytes(extra[8+118*j:8+118*(j+1)], 'little')
        rows.append((mask, coord, e))
    require(len({mask for mask, _, _ in rows}) == 242 and len({z for _, z, _ in rows}) == 242
            and all(0 < e < COFACTOR and gcd(e, COFACTOR) == 1 for _, _, e in rows),
            'repeated norm or nonunit cofactor exponent')
    total = sum(e for _, _, e in rows[1:]) % COFACTOR
    offset = int(read_data('seroussi-cubic-fibre-system.json')['cofactor_offset'])
    require(total == int(log['sum']) and (2048*c - 2*total) % COFACTOR == offset,
            'incorrect prescribed cubic equation')
    model, = [z for z in read_data('height-two-models.json.gz')['models'] if (z['u'], z['v']) == (6, 246)]
    anchor, = [z for z in read_data('height-two-gauss-bridge.json')['elements'] if z['name'] == 'W0']
    f = int(read_data('q1024-certificate.json')['modulus_hex'], 16)
    w0 = int(anchor['power_basis_hex'], 16)
    header = [int(model['binary_modulus_hex'], 16), f, int(model['constant_generator_hex'], 16),
              int(model['certified_generator_hex'], 16), w0, COFACTOR, *PRIMES, len(rows)]
    source = '\n'.join(' '.join(map(str, row)) for row in [header, *rows]) + '\n'
    subprocess.run([backend.resolve()], input=source, text=True, check=True)
    return polynomial(f), polynomial(w0), polynomial(rows[0][1]), c


def multipliers(field, w0, u, cubic_log):
    large = read_data('seroussi-large-places.json')
    j = polynomial(int(large['solved_coordinate'], 16))
    j_log = int(large['solved_log'])
    values = [('literal', 1, 0, j, j_log)]
    for row in large['reductions']:
        if row['target'] == 'three':
            k = row['frobenius'] + 10*row['rounds']
            coord = pow(j, 1 << k, field) * polynomial(int(row['binary_coordinate'], 16)) % field
            e = ((1 << k)*j_log + int(row['cofactor_log'])) % COFACTOR
            values.append((f'shift-{k}', 1, k, coord, e))
    ten = read_data('seroussi-degree-ten.json.gz')['septic']
    final = read_data('seroussi-degree-fifteen-quartics.json.gz')['multipliers']['root']
    values.extend([('septic and decic', 1, 560, polynomial(int(ten['whole_coordinate'], 16)), int(ten['whole_exponent'])),
                   ('refined degree fifteen', 1, 560, polynomial(int(final['coordinate'], 16)), int(final['log']))])
    thirteen, = [row for row in read_data('seroussi-power-fractions.json') if row['target'] == 'thirteen']
    previous = polynomial(int(ten['whole_coordinate'], 16))
    fixed = pow(previous, 7 << 879, field) * polynomial(int(thirteen['coordinate'], 16)) % field
    fixed_log = (int(ten['whole_exponent'])*(7 << 879) + int(thirteen['exponent'])) % COFACTOR
    require(fixed_log == int(thirteen['whole_exponent']), 'incorrect degree-59 multiplier')
    values.append(('degree 59', 7, 1439, fixed, fixed_log))
    require(len(values) == 7, 'wrong number of whole-root multipliers')
    known = GROUP // COFACTOR
    base = pow(w0, known, field)
    common, = [m for m in read_data('frobenius-models.json') if m['q'] == 1024]
    require(polynomial(int(common['modulus_hex'], 16)) == field, 'wrong common root field')
    root = polynomial(int(common['sparse_root_hex']['seroussi'], 16))
    lhs = pow(root, 10 << 643, field)
    require(all(pow(lhs, GROUP//p, field) != 1 for p in PRIMES), 'incorrect sparse-root primary powers')
    archived = read_data('seroussi-cubic-orders.json')
    require(set(archived) == {name for name, _, _, _, _ in values}, 'incorrect multiplier archive')
    normalized = []
    for name, odd, k, z, e in values:
        power = odd << k
        require(gcd(power, GROUP) == 1, 'nonunit root exponent')
        product = pow(u, power, field) * z % field
        exponent = (e + power*cubic_log) % COFACTOR
        receipt = archived[name]
        require(receipt['odd'] == odd and receipt['k'] == k and polynomial(int(receipt['coordinate'], 16)) == product
                and int(receipt['cofactor_log']) == exponent, 'wrong archived whole-root multiplier')
        require(gcd(exponent, COFACTOR) == 1 and pow(base, exponent, field) == pow(product, known, field)
                and all(pow(product, GROUP//p, field) != 1 for p in PRIMES), 'nonprimitive root multiplier')
        lifted = pow(product, pow(power, -1, GROUP), field)
        residual = lhs * lifted.xgcd(field)[1] % field
        require(all(pow(residual, GROUP//p, field) != 1 for p in PRIMES), 'failed remaining-product primary power')
        normalized.append((lifted, exponent*pow(power, -1, COFACTOR) % COFACTOR))
        print(f'{name} full-order multiplier, cofactor logarithm {exponent}', flush=True)
    for (a, e), (b, d) in combinations(normalized, 2):
        quotient = a*b.xgcd(field)[1] % field
        require(gcd(e-d, COFACTOR) == 1 and all(pow(quotient, GROUP//p, field) != 1 for p in PRIMES),
                'nonprimitive quotient of normalized multipliers')
    print('All 21 pairs of normalized remaining products have primitive quotients.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    parser.add_argument('--quartics', type=Path, default=DATA/'degree-1229-seroussi-cubic-fibre-cofactor-quartics.bin.gz')
    parser.add_argument('--cubic', type=Path, default=DATA/'degree-1229-seroussi-cubic-fibre-cofactor-log.json')
    args = parser.parse_args()
    multipliers(*orders(args.backend, args.quartics, args.cubic))
