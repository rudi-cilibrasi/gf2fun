"""Two successive grids for a degree-1229 cubing return.

The larger grid sees at most 219 bits. Use --large for the planted test,
--replay to regenerate the complete interval with GMP-ECM 7.0.5, or
--return-time T to check a proposed cubing time.
"""
import argparse
import gzip
import json
from math import gcd, isqrt, prod
from pathlib import Path

import gmpy2 as g
from flint import fmpz

from check_1229_order_358840 import (
    CERT as PREVIOUS, FULL, OLD, check_full, run_window,
)
from check_1229_order_358904 import (
    C, DATA, J, STEP, U as PRIOR, V, later_base, require, signed_orders,
)
from check_1229_shared_grid import END, partition, recover
from check_1229_return_grid import classify

CERT = DATA/'degree-1229-staged-return.json.gz'
U = 914514523901146386
MAX_PAIR = C//(J+1)**10
P = isqrt(MAX_PAIR)
R = int(g.iroot(C//(J+1)**9, 3)[0])


def width(bound):
    return isqrt((bound-1)//STEP//(U+1)-1)+1


def window(args):
    with gzip.open(PREVIOUS) as stream:
        previous = json.load(stream)[-1]
    with gzip.open(OLD) as stream:
        partial = json.load(stream)['windows'][10]
    with gzip.open(CERT) as stream:
        row = json.load(stream)
    base = later_base(10**15)
    require(check_full(previous, base, FULL[9], FULL[10], FULL[9]) == PRIOR,
            'previous endpoint')
    lo, hi = FULL[10:12]
    require(check_full(row, base, lo, hi, PRIOR) == U, 'complete window')
    require(row['count'] == 88 and row['effective'] == partial['effective'] and
            len(partial['selected']) == 33 and
            all(row['products'][j-1] == v for j, v in partial['selected']),
            'earlier products')
    if args.replay:
        require(run_window(args, 'full10', lo, hi, base, 12500) == row, 'window replay')
    print('Complete interval', row['effective'])


def bounds():
    require(777*END <= U < 778*END and U < 10830000000**2, 'order argument')
    require(P == 707858024404954295008426082314493 and
            R == 147078941138800110549220598617, 'cutoffs')
    require(MAX_PAIR.bit_length() == 219 and (P+1)**2 > MAX_PAIR and
            (R+1)**3*(J+1)**9 > C, 'remainder size')
    require(width(R) == 8089 and width(P) == 561161, 'widths')
    require((R-1)//STEP//(U+1) == 65430164 and (P-1)//STEP//(U+1) == 314900734761,
            'residual caps')
    require(78*2**128 < STEP**12, 'failure bound')
    x, y, z = (1+STEP*t*U for t in (3, 4, 5))
    require(J < x < y < z and min(y**2*J**11, x**13, z*x**3*J**9) > C,
            'multiplier pattern')
    s = STEP*signed_orders()
    require(s*U**11*V**2 > 2**1027 and s*C < 2**985*J*STEP**12, 'period gap')
    from check_1229_cubing_100 import CUT, H, R as smallest
    from check_1229_cubing_103 import U as old_u
    require(old_u == 726014524675958736 and END == 1176*10**12 and
            H == 10**7 and CUT == 10830000000, 'earlier endpoints')
    limit = old_u*END
    floor = STEP*CUT**2
    require(s*limit > 2**358 and STEP*smallest*END > floor and
            STEP*smallest*END*floor**11 > C, 'exceptional prime')
    require(limit < H**2*CUT**2 and (STEP*H**3)**12 > C and
            H*floor**12 > C and 3**5*floor**12 > C, 'composite orders')
    print('Widths', width(R), width(P), 'maximum remaining bits', MAX_PAIR.bit_length())


def staged(n, time, samples, unused=None):
    first = partition(n, time, samples, width(R))
    _, rest = classify(first)
    if not rest or prod(rest) > MAX_PAIR:
        return first
    # Keep earlier prime powers intact. A second pass can only refine.
    result = [b for b in first if b not in rest]
    for m in rest:
        result.extend(partition(m, time, samples, width(P)))
    require(prod(result) == n, 'staged partition')
    return sorted(result)


def control(large):
    h, k = 314900734721, 65430151
    exponents = (U+173, U+501, U+139)
    orders = (h, h, k)
    primes = [1+STEP*d*t for d, t in zip(exponents, orders, strict=True)]
    p, q, r = primes
    require(all(fmpz(x).is_prime() for x in [*primes, h, k]), 'control primes')
    require(p*q <= MAX_PAIR and r <= R < p < q <= P and
            8088*8089 < k <= 8089**2 < 561159*561161 < h <= 561161**2,
            'control sizes')
    time = prod(exponents)
    require(gcd(time, STEP*h*k) == 1, 'control exponent')
    n = prod(primes)
    sample = 0
    for x, t in zip(primes, orders, strict=True):
        u = pow(3, (x-1)//t, x)
        require(u != 1 and pow(u, t, x) == 1, 'control order')
        sample += (-u if x == q else u)*(n//x)*pow(n//x, -1, x)
    samples = [sample % n]+[1]*11
    require(partition(n, time, samples, width(R)) == [r, p*q], 'first stage')
    print('Separated the 97-bit auxiliary prime, leaving', (p*q).bit_length(), 'bits')
    if large:
        require(staged(n, time, samples) == sorted(primes), 'second stage')
        print('Separated both 110-bit auxiliary primes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--large', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--return-time', type=int)
    parser.add_argument('--taps', type=int, nargs=3, default=(27, 50, 77))
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    window(args)
    bounds()
    control(args.large)
    if args.return_time is not None:
        recover(args.return_time, args.taps, False, staged)
