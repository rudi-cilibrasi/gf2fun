"""Replay the uniform 2^344 order bound for degree-1229 pentanomials.

Use check_1229_order_interval_relations.cpp compiled with NTL and OpenMP.
The first scan uses a 2 GiB filter and the shifted scan uses 1 GiB.
"""
import argparse
import csv
import re
import subprocess
from math import gcd, prod
from pathlib import Path

from check_1229_exception_order_relations import model_inputs, require
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, irreducible, modulus, polynomial
from period_coordinate import mask_of

TABLE = DATA / 'degree-1229-uniform-order.csv'
WHEEL = 4*prod([3, 5, 7, 11, 13, 17])
RESIDUES = 2*prod([2, 4, 6, 10, 12, 16])
FIELDS = ('a', 'b', 'c', 'offset', 'baby_bits', 'giant_bits', 'positives', 'equal')


def width(bits):
    return WHEEL*((1 << bits)//RESIDUES)


def parse(line, b, j, matches=0):
    match = re.fullmatch(r"(\d+) baby interval, (\d+) retained baby steps, (\d+) giant steps, "
                         r"(\d+) Bloom positives, (\d+) equal fingerprints, (\d+) field matches\.", line)
    require(match, 'missing interval report')
    size, keep, rows, positives, equal, exact = map(int, match.groups())
    require((size, keep, rows) == (width(b), width(b)//WHEEL*RESIDUES, 1 << j)
            and exact == matches and equal >= exact and positives <= rows, 'bad dimensions or match count')
    return positives, equal


def run(backend, taps, offset, b, j, plant=None):
    require(offset % WHEEL == 0 and width(b) > 0, 'invalid wheel shift')
    mode = 'wheel'
    inputs = (KNOWN, *taps)
    if offset or plant:
        mode = 'wheel-rectangle'
        field = modulus(N, taps)
        s = polynomial(2).pow_mod(KNOWN, field)
        g = s.pow_mod(2*N, field)
        stride = g.pow_mod((-width(b)) % COFACTOR, field)
        target = s.pow_mod((-1-2*N*offset) % COFACTOR, field)
        if plant:
            i, row = plant
            target = g.pow_mod(i+row*width(b), field)
        inputs = tuple(map(mask_of, (field, g, target, stride)))
    raw = subprocess.check_output([backend.resolve(), str(b), str(j), mode],
                                  input=' '.join(map(str, inputs))+'\n', text=True)
    first, *rest = raw.splitlines()
    expected = [f'rectangle match {plant[0]} {plant[1]}'] if plant else []
    require(rest == expected, f'unexpected field matches {rest}')
    return parse(first, b, j, int(bool(plant)))


def controls(backend, taps):
    b, j = 19, 14
    last = next(i for i in reversed(range(width(b)))
                if (1+2*N*i) % 8 in (1, 7) and gcd(1+2*N*i, WHEEL) == 1)
    for point in [(0, 0), (last, (1 << j)-1)]:
        run(backend, taps, WHEEL, b, j, point)


def jobs():
    require(gcd(WHEEL, GROUP) == gcd(KNOWN, COFACTOR) == 1 and KNOWN*COFACTOR == GROUP,
            'incorrect group components')
    require(KNOWN * (1 << 68) > 1 << 344, 'insufficient bound for the full-test survivors')
    for taps, mask in model_inputs('exceptions'):
        field = modulus(N, taps)
        x = polynomial(2)
        require(irreducible(field) and x.pow_mod(KNOWN, field) != 1, 'wrong field or projected order')
        missing = [p for p in PRIMES if x.pow_mod(GROUP//p, field) == 1]
        require(missing == [PRIMES[mask-1]], 'wrong known component')
        offset = 0
        scans = [(28, 31), (27, 30)]
        for b, j in scans:
            yield taps, offset, b, j
            offset += width(b) << j
        require(1+2*N*offset > 1 << 73, "short projected-order coverage")
        require(KNOWN//missing[0]*(1+2*N*offset) > 1 << 344, 'short coverage')


def collision():
    """Recheck the single equal fingerprint independently using Newton sums."""
    field = modulus(N, (339, 481, 560))
    s = polynomial(2).pow_mod(KNOWN, field)
    g = s.pow_mod(2*N, field)
    h = g.pow_mod((-width(28)) % COFACTOR, field)
    i, j = 1411441080, 849153306
    u = i+width(28)*j
    require(i < width(28) and j < 1 << 31 and (1+2*N*u) % 8 in (1, 7)
            and gcd(1+2*N*u, WHEEL) == 1, 'collision outside scanned positions')
    left = g.pow_mod(i, field)
    right = s.pow_mod(COFACTOR-1, field)*h.pow_mod(j, field) % field
    require(left != right, 'actual field collision')

    def tag(value):
        key = 0
        for row in range(8):
            z = value
            for col in range(8):
                # Only 1 and X^669 have nonzero trace among basis monomials.
                key |= int(z[0]+z[669]) << (8*row+col)
                z = z*g % field
            value = value*h % field
        return key

    require(tag(left) == tag(right) == 8964474337668637657, 'incorrect trace fingerprint')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', type=Path, help='recompute every scan as well as auditing the table')
    args = parser.parse_args()
    collision()
    with TABLE.open() as handle:
        records = list(csv.DictReader(handle))
    for index, ((taps, offset, b, j), row) in enumerate(zip(jobs(), records, strict=True)):
        data = tuple(int(row[key]) for key in FIELDS)
        require(data[:-2] == (*taps, offset, b, j), 'incorrect interval')
        require(0 < data[-2] <= 1 << j and data[-1] == int(taps[0] == 339 and offset == 0),
                'unexpected fingerprint census')
        if args.backend:
            if index == 0:
                controls(args.backend, taps)
            result = run(args.backend, taps, offset, b, j)
            require(result == data[-2:], 'different collision counts')
            print(taps, offset, result, flush=True)
    print(f'{len(records)} intervals {"replayed" if args.backend else "audited"} for eleven pairs.')


if __name__ == '__main__':
    main()
