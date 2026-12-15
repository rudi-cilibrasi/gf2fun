"""Check generator counts and degree-1229 indices for the two rational cubics.

Use --backend to replay the two long searches. Build the NTL executable
as in check_1229_order_interval_relations.py. The earlier interval on the
third support is documented in check_1229_weight99_circle.py.
"""

import argparse
from math import gcd, prod
from pathlib import Path
import subprocess

from check_1229_order_358795 import J, require
from check_1229_rational_cubics import CASES, X, census, mask_of, taps, verify
from check_1229_weight99_circle import Q, interval_bounds, read
from check_degree_1229 import GROUP, COFACTOR, KNOWN, N, PRIMES

LIMIT = 614
SEARCH = {400: (697706, 0), 256: (697711, 1)}
LOSSES = {400: (10, 5, 0, 0), 256: (11, 9, 0, 0)}


def keep(a, b):
    return (a > 0 or b > 0) and abs(a+b) <= LIMIT and gcd(a, b) == 1


def lines(p):
    counts = [0]*p
    for b in range(-LIMIT, LIMIT+1):
        if b:
            inv = pow(b, -1, p)
            for a in range(LIMIT+1):
                if keep(a, b):
                    counts[-a*inv % p] += 1
    require(sum(counts)+1 == 344460, "direction count")
    return max(counts)


def losses(field, p):
    x = X.pow_mod(GROUP//p, field)
    y = (X+1).pow_mod(GROUP//p, field)
    table = {}
    h = y.pow_mod(LIMIT, field)
    inverse = y.pow_mod(p-1, field)
    for b in range(-LIMIT, LIMIT+1):
        table.setdefault(mask_of(h), []).append(b)
        h = h*inverse % field
    h = X**0
    bad = set()
    for a in range(LIMIT+1):
        for b in table.get(mask_of(h), []):
            if keep(a, b):
                bad.add((a, b))
        h = h*x % field
    return bad


def replay(backend, v):
    source = ' '.join(map(str, (KNOWN, *taps(CASES[v][0], v))))
    for mode in ('control', 'wheel-control', 'wheel'):
        b, j = (28, 33) if mode == 'wheel' else (20, 21)
        res = subprocess.run([backend.resolve(), str(b), str(j), mode], input=source,
                             text=True, stdout=subprocess.PIPE, check=True)
        if mode == 'wheel':
            positives, matches = SEARCH[v]
            require(res.stdout.strip() == (
                '1486605120 baby interval, 268369920 retained baby steps, '
                f'8589934592 giant steps, {positives} Bloom positives, '
                f'{matches} equal fingerprints, 0 field matches.'), 'interval replay')
        print(res.stdout.strip())


def bounds():
    wheel = (3, 5, 7, 11, 13, 17)
    residues = 2*prod(p-1 for p in wheel)
    width = 4*prod(wheel)*((1 << 28)//residues)
    end = 1 + 2*N*width*2**33
    require(gcd(prod(wheel), GROUP) == 1 and width == 1486605120
            and residues*((1 << 28)//residues) == 268369920, 'wheel')
    require(end == 31388268551043620536321 and gcd(end, COFACTOR) == 1, 'endpoint')
    require(COFACTOR//(J+1)**12 == 30848839080348602408671 < end
            < 251149264161853145088001, 'index bound')
    require((KNOWN*end)**1000 > 2**361210, 'cubic family order')
    interval_bounds()
    base = KNOWN*(J+1)**2
    cubic = base*prod(read('1229-weighted-cubic-fibres')['relative_primes'])*506737421451265
    for order, bits in zip((base, cubic, Q*base, 3*Q*cubic),
                           (431113, 820096, 1660113, 2050681), strict=True):
        require(order**1000 > 2**bits, 'conditional order')


def main(backend):
    require(2*LIMIT < N and 2*LIMIT**2 < min(J, *PRIMES[2:]), 'height')
    require(tuple(map(lines, PRIMES[:2])) == (12, 10), 'maximum losses')
    census()
    for v in CASES:
        field, _ = verify(v)
        bad = [losses(field, p) for p in PRIMES]
        require(tuple(map(len, bad)) == LOSSES[v] and
                len(set.union(*bad)) == sum(LOSSES[v]), 'known losses')
        print('v', v, 'passing directions', 344460-sum(LOSSES[v]), flush=True)
        if backend:
            replay(backend, v)
    bounds()
    print('Verified height counts, index comparisons and conditional bounds.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', type=Path)
    main(parser.parse_args().backend)
