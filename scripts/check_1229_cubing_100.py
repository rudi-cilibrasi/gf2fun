"""Verify the 100-bit common divisor test.

Use --bases to regenerate the additional prime products, or --replay
to regenerate those and all new GMP-ECM windows. Earlier computations
have separate replay switches in check_1229_common_divisor.py.
"""
import argparse
import gzip
import json
from math import gcd, isqrt

import gmpy2

from check_1229_common_divisor import (
    B, C, CERT, DATA, E, H, KNOWN, PRIOR, R, STEP, WIDTH, check_full, require,
    run_window, signed_orders, verify, wheel_primes,
)
from check_1229_return_split import BLOCK, LIMIT as EARLIER, balanced_product, prime_interval

CUT = 10_830_000_000
END = 1176 * 10**12
LIMIT = 2**100
RECORD = DATA.with_name('degree-1229-cubing-100.json.gz')


def audit(args):
    y = verify(argparse.Namespace(mixed=False, replay=False))
    with gzip.open(RECORD) as stream:
        windows = json.load(stream)
    total = 0

    def check(label, base, low, high, memory, prior=H):
        nonlocal total
        row = windows.pop(label)
        end = check_full(row, base, low, high, prior)
        require(max(wheel_primes(row['wheel'])) < H, 'wheel prime too large')
        if args.replay:
            require(run_window(args, label, low, high, base, memory) == row, 'window replay')
        total += row['count']
        return end

    end = E
    for i in range(2):
        lo = E+i*170*10**12
        end = check(f'd{i}', y, lo, lo+170*10**12, 1250, end)
    require(end >= END and END**2 > LIMIT, 'direct reach')
    with gzip.open(CERT) as stream:
        previous = json.load(stream)['windows']
    bases = json.loads(PRIOR.read_text())['blocks']
    bases[:27] = previous[:27]
    bases.extend(previous[27:])
    with gzip.open(DATA) as stream:
        auxiliary = json.load(stream)[1]
    require(len(bases) == len(auxiliary) == 144, 'old intervals')
    for i, (row, aux) in enumerate(zip(bases, auxiliary, strict=True)):
        lo = H+1+i*WIDTH if i < 102 else isqrt(EARLIER)+1+(i-102)*WIDTH
        upper = CUT**2//lo
        if row['effective'][1] < upper:
            check(f'o{i}', int(row['base']), H, upper, 240)
        require(aux['effective'][1] >= CUT, 'old auxiliary reach')

    for i, lo in enumerate(range(B+1, CUT+1, WIDTH)):
        hi = min(CUT, lo+WIDTH-1)
        residue = int(windows[f'b{i}']['base'])
        if args.bases or args.replay:
            z = y
            for x in range(lo, hi+1, BLOCK):
                e = balanced_product(prime_interval(x, min(x+BLOCK-1, hi)))
                z = int(gmpy2.powmod(z, e, C))
            require(z == residue, 'prime product')
        check(f'b{i}', residue, H, max(40*10**9, CUT**2//lo), 240)
        check(f'w{i}', pow(residue, C-1, C), H, CUT, 100)
    require(not windows, 'unused windows')
    require(H**3 > CUT**2 and H**2 > CUT and CUT**3 > LIMIT, 'ratio arguments')
    require(H**5 > LIMIT and H*(H+WIDTH)**3 > LIMIT, 'denominator argument')
    a = signed_orders()
    require(STEP*a*LIMIT > 2**349 and STEP*a*END > 2**299, 'period bounds')
    require(KNOWN*STEP*R*END > 46703*2**377, 'short period order')
    require(KNOWN*STEP*R*END > 2**392 and 726014524675958736//END == 617,
            'survivor order and group threshold')
    require(2**(3*377) >= 9*2**1127 and 377+14*1127 >= 15*1077 and
            377+1077+2*1127 > 3*1229, 'short-period additive bound')
    print('Additional unit products', total)
    return y


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ecm', default='ecm')
    parser.add_argument('--bases', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--multiple', type=int)
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    y = audit(args)
    if args.multiple is not None:
        s = args.multiple
        require(1 <= s <= LIMIT, 'multiple out of range')
        g = gcd(pow(y, s, C)-1, C)
        if g == 1:
            print('No projected order divides the proposed integer.')
        else:
            t = gcd(s, g-1)
            require(g < C and t//gcd(t, C-1) > H, 'common divisor')
            print('Proper factor', g)
