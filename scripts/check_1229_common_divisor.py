"""Check the common divisor criterion for degree 1229.

--replay regenerates the 148 new windows with GMP-ECM 7.0.5.
--multiple S tests a possible common multiple of projected orders.
"""
import argparse
import gzip
import json
from math import gcd, isqrt

import gmpy2
from flint import fmpz_mod_poly_ctx

from check_1229_cubing_103 import R
from check_1229_semismooth import wheel_primes
from check_1229_return_split import (
    ARCHIVE, BOUND, C, CERT, END, FLOOR, H, KNOWN, PRIOR, STEP, U, WIDTH,
    audit, check_full, require, run_window, signed_orders,
)

DATA = CERT.with_name('degree-1229-common-divisor.json.gz')
E = 836*10**12
B = 2**33
L = B**3
NGRID = 2**17


def mixed(y, reverse):
    """Compare powers with exponents 2^i and 3^j, or 2^i 3^j and 1."""
    ring = fmpz_mod_poly_ctx(C)
    modulus = gmpy2.mpz(C)
    x = (y+gmpy2.invert(y, modulus)) % modulus
    cubes = [int(x)]
    for _ in range(NGRID):
        x = x*(x*x-3) % modulus
        cubes.append(int(x))
    x = gmpy2.mpz(cubes[-1 if reverse else 0])
    level = []
    for _ in range(NGRID):
        x = (x*x-2) % modulus
        level.append(ring([-int(x), 1]))
    while len(level) > 1:
        level = [a*b for a, b in zip(level[::2], level[1::2], strict=True)]
    acc = 1
    values = cubes[:-1] if reverse else cubes[1:]
    for term in level[0].multipoint_evaluate(values):
        acc = acc*int(term) % C
    return acc


def verify(args):
    audit(argparse.Namespace(replay=False, bases=False, chains=False, workers=1))
    a = signed_orders()
    z = int(json.loads(ARCHIVE.read_text())['windows']['linear']['base'])
    y = pow(z, a, C)
    bases = json.loads(PRIOR.read_text())['blocks']
    with gzip.open(CERT) as stream:
        bases.extend(json.load(stream)['windows'][27:])
    with gzip.open(DATA) as stream:
        direct, extra, products = json.load(stream)
    require(len(direct) == 4 and len(bases) == len(extra) == 144, 'window counts')
    end = END
    for i, row in enumerate(direct):
        lo = (156+170*i)*10**12
        hi = lo+170*10**12
        end = check_full(row, y, lo, hi, end)
        require(max(wheel_primes(row["wheel"])) <= H, 'wheel')
        if args.replay:
            require(run_window(args, f'y{i}', lo, hi, y, 1250) == row, 'direct replay')
    require(end >= E and E**2 > L, 'order threshold')
    for i, (source, row) in enumerate(zip(bases, extra, strict=True)):
        base = pow(int(source['base']), C-1, C)
        check_full(row, base, H, B, H)
        require(row['count'] == 2, 'auxiliary products')
        if args.replay:
            require(run_window(args, f'w{i}', H, B, base, 100) == row, 'auxiliary replay')
    require(B == isqrt(BOUND) < H**2 and L == B*BOUND == 2**99, 'quotients')
    require(H**5 > L and H*(H+WIDTH)**3 > L, 'four denominators')
    require(STEP*a*E > max(19*2**294, 2**298), 'all periods')
    require(STEP*a*L > 2**348 and STEP*a*U*E > 2**358, 'pair periods')
    f = STEP*R*E
    require(f > 2**105 and KNOWN*f > max(46703*2**376, 2**392), 'short orders')
    require(f**9 > C and f**7*(FLOOR+1)**3 > C and U//E == 868, 'short groups')
    print('Direct products', sum(row['count'] for row in direct), 'through', end)
    print('Verified 288 auxiliary products and period bounds.')
    for reverse, value in zip((False, True), products, strict=True):
        require(0 < value < C and gcd(value, C) == 1, "mixed product")
        if args.mixed or args.replay:
            require(mixed(y, reverse) == value, "mixed product replay")
    print("Mixed exponent pairs", 2*NGRID**2)
    return y


def extract(y, s):
    """Find a proper factor if some b_p divides s, 1 <= s <= L."""
    require(1 <= s <= L, 'multiple out of range')
    g = gcd(pow(y, s, C)-1, C)
    if g == 1:
        print('No projected order divides this integer.')
        return
    t = gcd(s, g-1)
    witness = t//gcd(t, C-1)
    require(1 < g < C and witness > H, 'common divisor criterion failed')
    print('Proper factor', g, 'excess divisor', witness)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', default='ecm')
    parser.add_argument("--mixed", action="store_true")
    parser.add_argument('--multiple', type=int)
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    y = verify(args)
    if args.multiple is not None:
        extract(y, args.multiple)
