"""Sharp lengths of pairwise covers by Frobenius progressions.

Default: test all 614 steps on the packed table. Pass --tables CENSUS ATLAS
to rebuild the table from the two files of check_1229_projection_classes.cpp
or --generate EXECUTABLE to recompute both with that backend.
"""
import argparse
import gzip
import hashlib
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA
from check_1229_floor_69 import FLOOR
from check_1229_primitive_runs import FIELD, sumset
from check_1229_projection_classes import (
    P, Q, generate, read_records, signed_orbit_table, support_table,
)

FILE = DATA/'degree-1229-conjugate-cover.bin.gz'
DIGEST = 'de36260bef9eb613622ec6e6df169fff766f38e4b8322c003db7dffc41ec4019'
COUNT = 319583
MASK = (1 << N)-1


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def rebuild(census, atlas):
    hashes = json.loads((DATA/'degree-1229-sparse-norm-prime-orbits.json').read_text())[
        'small_prime_inputs_sha256']
    for path, key in ((census, 'sparse_census'), (atlas, 'atlas')):
        with path.open('rb') as source:
            require(hashlib.file_digest(source, 'sha256').hexdigest() == hashes[key],
                    'wrong projection file')
    active = {row[0] for row in read_records(census, COUNT, 4)}
    bits = bytearray((15*(Q-1)+7)//8)
    for i, (key,) in enumerate(read_records(atlas, 15*Q+20, 1)):
        if key not in active:
            continue
        active.remove(key)
        row, col = divmod(i, Q)
        if row < 15 and col:
            bit = row*(Q-1)+col-1
            bits[bit//8] |= 1 << (bit % 8)
    require(not active, 'missing projected class')
    return bytes(bits)


def words(raw):
    columns = []
    seen = set()
    for j in range(1, Q):
        if j in seen:
            continue
        orbit = [j*pow(2, i, Q) % Q for i in range(N)]
        seen.update(orbit)
        columns.append(orbit)
    require(len(columns) == 38 and len(seen) == Q-1, 'wrong orbit sizes')
    for row in range(15):
        def hit(j):
            b = row*(Q-1)+j-1
            return (raw[b//8] >> (b % 8)) & 1
        for orbit in columns:
            yield (sum(hit(j) << i for i, j in enumerate(orbit)),
                   sum(hit(Q-j) << i for i, j in enumerate(orbit)))


def maximum(cells, d, signed):
    # Each surviving bit represents a possible phase of the multiplier.
    # At distance h remove hits in the two rotations by h*d and -h*d.
    best = 0
    for positive, negative in cells:
        forbidden = positive | negative if signed else positive
        valid = MASK ^ negative if signed else MASK
        k = 1
        while valid and k < N:
            a = k*d % N
            b = N-a
            valid &= ~((forbidden << a) | (forbidden >> b)
                       | (forbidden >> a) | (forbidden << b))
            if valid:
                k += 1
        best = max(best, k)
    return best


def scan(raw):
    cells = list(words(raw))
    require(sum(a.bit_count() for a, b in cells) == 256511, 'wrong occupancy')
    for signed, initial, largest, steps in (
            (False, 18, 20, [100, 137, 215, 472, 484]), (True, 8, 11, [231, 277, 544])):
        values = [maximum(cells, d, signed) for d in range(1, N//2+1)]
        require(values[0] == initial and max(values) == largest and
                [i+1 for i, k in enumerate(values) if k == largest] == steps,
                'unexpected progression length')
        print('Signed' if signed else 'Ordinary', 'step 1:', initial,
              'maximum:', largest, 'at steps', steps)


def witnesses(raw):
    reps, _ = signed_orbit_table(P, Q)
    for a, b, d, k, signed in ((21, 8337, 100, 20, False), (67, 8356, 231, 11, True),
                               (93, 35374, 1, 18, False), (67, 20237, 1, 8, True)):
        row = reps.index(a)
        for j in range(1-k, k):
            for sign in ((1, -1) if signed else (1,)):
                if j == 0 and sign == 1:
                    continue
                col = b*sign*pow(2, j*d, Q) % Q
                bit = row*(Q-1)+col-1
                require(not (raw[bit//8] >> (bit % 8)) & 1, 'forbidden pair')


def starts():
    require(GROUP == KNOWN*COFACTOR and (FLOOR+1)**14 > COFACTOR
            and all(GROUP % p == 0 and GROUP % (p*p) for p in PRIMES),
            'wrong known factors')
    h = 2*N*COUNT+1
    length = 1 << 39
    m = KNOWN*FLOOR
    size = sumset(m, 6)
    moment = (Fraction(2*FIELD, m*m)+3*(isqrt(FIELD)+1))/size
    error = Fraction(68, 10**9)
    require(moment < error**4, 'fourth moment')
    bad = Fraction(1, size)+13*(Fraction(h, FLOOR)+(isqrt(h)+1)*error)
    require(bad < Fraction(1, 40), 'inactive primes')
    small = Fraction(2*N, P*Q)
    other = (1-Fraction(h, PRIMES[2]))*(1-Fraction(h, PRIMES[3]))
    keep = 1-Fraction(length*h, FLOOR)
    require(keep > 0 and h == 785535015, 'active primes')
    for active, bound in ((1, m), (13, m*FLOOR)):
        count = sumset(bound, 6)*Fraction(39, 40)*small*other*keep**active
        require(count > 2**690, 'insufficient starts')
    print('More than 2^690 starts for 2^39 steps.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--tables', type=Path, nargs=2)
    modes.add_argument('--generate', type=Path)
    args = parser.parse_args()
    raw = gzip.decompress(FILE.read_bytes())
    require(hashlib.sha256(raw).hexdigest() == DIGEST, 'wrong packed table')
    if args.generate:
        with TemporaryDirectory() as tmp:
            census, atlas = Path(tmp)/'census.bin', Path(tmp)/'atlas.bin'
            supports = support_table()
            model = json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())
            generate(args.generate.resolve(), 'census', f'{len(supports)}\n'+''.join(
                f'{a} {b} {c}\n' for a, b, c, _ in supports), census)
            generate(args.generate.resolve(), 'atlas', str(int(model['modulus_hex'], 16))+'\n', atlas)
            require(rebuild(census, atlas) == raw, 'recomputed table mismatch')
    if args.tables:
        require(rebuild(*args.tables) == raw, 'table mismatch')
    witnesses(raw)
    starts()
    scan(raw)
