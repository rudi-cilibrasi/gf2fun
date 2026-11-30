"""Check the two multiplicative translates covering the degree-1229 pentanomial roots.

Run with uv run --no-project --with python-flint==0.9.0 python
scripts/check_1229_sparse_primitive_cover.py. Add --direct for a second,
term-by-term computation of the full modular product.
"""

import argparse
import csv
import gzip
import hashlib
import io
import json
from collections import Counter
from math import gcd, isqrt

from flint import fmpz, fmpz_mod_poly_ctx

from check_1229_sparse_frobenius import SUPPORT_DIGEST, SUPPORTS
from check_1229_subgroup_traces import minimal_polynomial
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


BLOCK = 2**23
PAIRS = 319583
FLOOR = 306778565127438235945  # Section 1229-prime-pair-front
PRODUCT_SHA = '2718c660f26fb9b59920b9d9dcf38d7f4bf39d1966af95e27a1472ba662c6fca'
# Nonidentity signed Frobenius classes at the first prime. The identity
# class is supplied separately by a support whose first prime test fails.
FIRST_PRIME_WITNESSES = (
    (1, 2, 627), (1, 3, 740), (1, 3, 1184), (1, 4, 1166), (1, 5, 510),
    (1, 5, 882), (1, 6, 1088), (1, 7, 714), (1, 10, 953), (1, 12, 1022),
    (1, 13, 1026), (1, 14, 573), (1, 15, 130), (1, 15, 298), (1, 18, 659),
)
CRT_DIGITS = (
    (0, 1, 3, 5, 7, 13, 15, 19, 21, 25, 31, 35, 37, 67, 93, 95),
    (0, 1, 3, 5, 7, 9, 11, 15, 19, 21, 23, 25, 29, 33, 41, 45),
)


def sequential_product(u, count):
    value = product = 1
    for _ in range(count):
        value = value * u % COFACTOR
        product = product * (value - 1) % COFACTOR
    return product


def block_product(u, count):
    """Evaluate products over full blocks by a single multipoint evaluation."""
    width = isqrt(count)
    blocks, tail = divmod(count, width)
    ring = fmpz_mod_poly_ctx(COFACTOR)
    stride = 1
    factors = []
    for _ in range(width):
        stride = stride * u % COFACTOR
        factors.append(ring([-1, stride]))
    while len(factors) > 1:
        parent = [a * b for a, b in zip(factors[::2], factors[1::2])]
        if len(factors) % 2:
            parent.append(factors[-1])
        factors = parent
    points = []
    value = 1
    for _ in range(blocks):
        points.append(value)
        value = value * stride % COFACTOR
    product = 1
    for evaluation in factors[0].multipoint_evaluate(points):
        product = product * int(evaluation) % COFACTOR
    for _ in range(tail):
        value = value * u % COFACTOR
        product = product * (value - 1) % COFACTOR
    return product


def signed_orbit(field, exponent):
    """Canonical binary minimal polynomial of a projection and its inverse."""
    root = polynomial(2).pow_mod(exponent, polynomial(field))
    mask = minimal_polynomial(mask_of(root), field)
    return min(mask, int(f'{mask:b}'[::-1], 2))


def support_field(taps):
    return 1 + (1 << N) + sum(1 << tap for tap in taps)


def read_exceptions():
    raw = gzip.decompress(SUPPORTS.read_bytes())
    if hashlib.sha256(raw).hexdigest() != SUPPORT_DIGEST:
        raise ValueError('support census digest mismatch')
    flags = Counter()
    witnesses = set(FIRST_PRIME_WITNESSES)
    exceptions = {}
    previous = (0, 0, 0)
    for row in csv.DictReader(io.StringIO(raw.decode('ascii'))):
        a, b, c, mask = (int(row[key]) for key in ('a', 'b', 'c', 'missing_mask'))
        taps = (a, b, c)
        if not (0 < a < b < c < N and previous < taps < (N-c, N-b, N-a)):
            raise ValueError('invalid reciprocal pair in support census')
        previous = taps
        flags[mask] += 1
        witnesses.discard(taps)
        if mask:
            exceptions[taps] = mask
    if witnesses or flags != {0: PAIRS-11, 1: 5, 2: 6}:
        raise ValueError('incorrect support census counts or missing witness')
    return exceptions


def check_projections(exceptions):
    certificate = json.loads((DATA / 'degree-1229-q1024-certificate.json').read_text())
    field = int(certificate['modulus_hex'], 16)
    model = next(m for m in json.loads((DATA / 'degree-1229-frobenius-models.json').read_text())
                 if m['q'] == 1024)
    assert certificate['degree'] == N and model['modulus_hex'] == certificate['modulus_hex']
    x = polynomial(2)
    forbidden = [set(), set()]
    for taps, flags in exceptions.items():
        f = support_field(taps)
        for j, p in enumerate(PRIMES):
            exponent = GROUP // p
            if j < 2:
                orbit = signed_orbit(f, exponent)
                zero_digit = orbit == 3  # minimal polynomial X+1
                if not zero_digit:
                    forbidden[j].add(orbit)
            else:
                zero_digit = x.pow_mod(exponent, polynomial(f)) == 1
            assert zero_digit == bool(flags & (1 << j))
    for p, bad, digit in zip(PRIMES, forbidden, (3, 1)):
        assert len(bad) == 5
        for candidate in range(1, digit+1):
            orbit = signed_orbit(field, (GROUP // p) * candidate)
            assert orbit != 3 and (orbit in bad) == (candidate < digit)
    p, q = PRIMES[:2]
    repair_exponent = sum(digit * (GROUP//prime) * pow(GROUP//prime, -1, prime)
                          for digit, prime in ((3, p), (1, q)))
    assert [repair_exponent % mod for mod in (*PRIMES, COFACTOR)] == [3, 1, 0, 0, 0]
    for prime, digits in zip((p, q), CRT_DIGITS):
        rotations = {sign * pow(2, j, prime) % prime for j in range(N) for sign in (1, -1)}
        assert len(rotations) == 2*N and len(digits) == 16
        tags = {min(digit * rotation % prime for rotation in rotations) for digit in digits}
        assert len(tags) == 16
    orbits = {signed_orbit(support_field(taps), GROUP//p) for taps in FIRST_PRIME_WITNESSES}
    assert 3 not in orbits and 1 + 2*N*len(orbits) == p


def check(direct):
    assert GROUP == KNOWN * COFACTOR and gcd(KNOWN*3, COFACTOR) == 1
    assert fmpz(N).is_prime() and all(fmpz(p).is_prime() for p in PRIMES)
    assert FLOOR > 2**68 and FLOOR**14 > COFACTOR
    u = pow(3, 2*N, COFACTOR)
    for count in (1, 7, 64, 73):
        assert block_product(u, count) == sequential_product(u, count)
    product = block_product(u, BLOCK-1)
    if direct:
        assert sequential_product(u, BLOCK-1) == product
    assert hashlib.sha256(product.to_bytes(118, 'little')).hexdigest() == PRODUCT_SHA
    assert gcd(product, COFACTOR) == 1
    exceptions = read_exceptions()
    check_projections(exceptions)
    total = PAIRS * 2*N
    surviving = (PAIRS-len(exceptions)) * 2*N
    good = BLOCK - 13*PAIRS
    bound = 1 + 13 * 2*N * PAIRS**2
    assert (total, surviving, good) == (785535014, 785507976, 4234029)
    assert bound == 3263567272929107 and bound < FLOOR
    print(f'{good:,} simultaneous good indices per block of {BLOCK:,} for {total:,} roots.')
    print(f'{surviving:,} roots pass all four known tests. The 11 exceptional pairs admit CRT digits (3, 1).')
    print(f'The minimum primitive-translate cover is two. The universal sparse-pair LCM bound is {bound:,}.')
    print('Verified the sixteen explicit multipliers that cover every signed sparse class.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--direct', action='store_true', help='also multiply all 8,388,607 terms sequentially')
    check(parser.parse_args().direct)
