"""Verify cubing periods and spacings for the entire degree-1229 census.

Use --replay with GMP-ECM 7.0.5 to regenerate the new P-1 products.
The linear-group starting residue is from check_1229_semismooth.py.
"""
import argparse
import gzip
import json
from collections import Counter
from hashlib import sha256
from math import comb, gcd, lcm, prod

from flint import fmpz

from check_1229_both_sides import require
from check_1229_optimal_multipliers import ARCHIVE as OCCUPANCY, SHA
from check_1229_projection_classes import support_table
from check_1229_selective_floor import check_full
from check_1229_semismooth import (
    ARCHIVE, COFACTOR, STEP, UNIVERSAL_LIMIT, check_archive, prime_interval, run_window,
)
from check_degree_1229 import GROUP, KNOWN, N, PRIMES

DATA = ARCHIVE.with_name('degree-1229-cube-period.json')
LIMIT = 2**47
END = 156032892854052
STRIDE = 233510
SHIFT = [(743, -23), (886, -742), (880, -454)]


def factorization(n):
    factors = {int(p): int(e) for p, e in fmpz(n).factor()}
    require(prod(p**e for p, e in factors.items()) == n and
            all(fmpz(p).is_prime() and e > 0 for p, e in factors.items()),
            'incomplete factorization')
    return factors


def signed_orders():
    require(STEP == 2*N == 2458 and KNOWN*COFACTOR == GROUP and
            gcd(COFACTOR, KNOWN) == gcd(GROUP, 3) == 1, 'wrong group')
    orders = []
    for p in PRIMES:
        require(fmpz(p).is_prime() and (p-1) % STEP == 0, 'invalid prime')
        value = (p-1)//STEP
        for r, e in factorization(value).items():
            for _ in range(e):
                if pow(3, STEP*(value//r), p) != 1:
                    break
                value //= r
        require(pow(3, STEP*value, p) == 1 and
                all(pow(3, STEP*(value//r), p) != 1 for r in factorization(value)),
                'wrong order')
        orders.append(value)
    require(orders == [5, 19, 2144666249117558202,
                       3879694611600647917004097443108455288160543810428432],
            'order list mismatch')
    a = lcm(*orders)
    for mask, (u, v) in enumerate(SHIFT):
        b = lcm(*(x for j, x in enumerate(orders) if not (1 << j) & mask))
        require(a == b*[1, 5, 19][mask] and u > 0 > v and gcd(u+v, N) == 1,
                'wrong shift comparison')
        for p, shift in zip(PRIMES[2:], (u, v), strict=True):
            require(pow(3, b, p) == (1 if shift > 0 else -1)*pow(2, abs(shift), p) % p,
                    'wrong signed phase')
        require(STEP*b*END > 2**[296, 293, 292][mask], 'short return')
        require(STEP*b*END > orders[2]*2**231, 'short explicit progression')
        require(STEP*b//gcd(STEP*b, STRIDE) == a//95, 'stride cancellation')
    require(STRIDE == 95*STEP and all(pow(3, STRIDE, p) == 1 for p in PRIMES[:2]),
            'stride moves a small projection')
    print('Known signed orders:', orders)
    return a


def window(a, args):
    record = json.loads(ARCHIVE.read_text())
    check_archive(record)
    base = pow(int(record['windows']['linear']['base']), a, COFACTOR)
    row = json.loads(DATA.read_text())
    require(check_full(row, base, UNIVERSAL_LIMIT, LIMIT, UNIVERSAL_LIMIT) == END
            and row['count'] == 25, 'incorrect order test')
    if args.replay:
        got = run_window(args, 'period', UNIVERSAL_LIMIT, LIMIT, base, 1500)
        require(got == row, 'order test replay mismatch')
    print('25 unit products through', END)


def spacings(a):
    masks = Counter(mask for *_, mask in support_table())
    require(masks == {0: 319572, 1: 5, 2: 6}, 'incorrect missing prime counts')
    counts = gzip.decompress(OCCUPANCY.read_bytes())
    hist = Counter(n for n in counts if n)
    require(sha256(counts).hexdigest() == SHA and sum(counts) == 319583
            and hist == {1: 202340, 2: 46265, 3: 7050, 4: 777, 5: 81, 6: 7, 8: 1},
            'joint orbit mismatch')
    pairs = sum(comb(n, 2) for n in counts)
    length = a//95*END
    require(length > 2**278 and length//(2*pairs+1) > 2**261, 'packing count')
    half = length//2
    require(pairs == 73020 and half < 2**(21*14) and 20000000*2**253 <= half,
            'spacing bounds')
    eligible = sum(1 for _ in prime_interval(2**21+1, 20000000))
    require(eligible == 1114996 and eligible-13*pairs == 165736,
            'incorrect prime count')
    print(pairs, 'potential returns, at least', eligible-13*pairs, 'usable prime spacings')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', default='ecm')
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    a = signed_orders()
    spacings(a)
    window(a, args)
