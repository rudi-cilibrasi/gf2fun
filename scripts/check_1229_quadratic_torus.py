"""Verify the inert-prime p+1 restriction for the degree-1229 cofactor.

Use --replay to rebuild the Lucas trace and its GMP-ECM 7.0.5 products.
Both fast group stages use test_P in pm1fs2.c for the complete interval.
Function pp1fs2_ntt emits the product for each full second-set block.
"""
import argparse
import json
import os
import re
import subprocess
from collections import Counter
from math import gcd, prod
from pathlib import Path

import gmpy2
from flint import fmpz

from check_1229_semismooth import (
    COFACTOR, effective_interval, extract_products, product_digest, stage_parameters, wheel_primes,
)


DATA = Path(__file__).resolve().parents[1] / 'data/degree-1229-quadratic-torus.json'
SMALL = 10**6
SIEVE = 10**8
UPPER = 10**14
EFFECTIVE_UPPER = 159_416_421_930_130
INITIAL = -11 * pow(6, -1, COFACTOR) % COFACTOR


def lucas_trace(initial=INITIAL):
    """Apply each layer of the maximal prime powers dividing the exponent."""
    bound, small_bound = COFACTOR+1, 2**73+1
    # All prime powers <= bound with prime base <= SMALL, and all prime powers
    # <= small_bound with prime base <= SIEVE. The union of each level is a primorial.
    layers = Counter(max(min(SMALL, int(gmpy2.iroot(bound, k)[0])),
                         min(SIEVE, int(gmpy2.iroot(small_bound, k)[0])))
                     for k in range(1, bound.bit_length()))
    trace = initial
    for cutoff, multiplicity in layers.items():
        if cutoff >= 2:
            power = gmpy2.primorial(cutoff)**multiplicity
            trace = gmpy2.lucasv_mod(trace, 1, power, COFACTOR)
    # A surviving r > SMALL has valuation at most 47. Remove all r with ord_r(2) <= 1229.
    odd_group = gmpy2.mpz(prod((1 << j)-1 for j in range(1, 1230)))
    return int(gmpy2.lucasv_mod(trace, 1, odd_group**47, COFACTOR))


def native_window(ecm, modulus, base, low, high, memory=1600):
    return subprocess.run([ecm, '-v', '-v', '-pp1', '-x0', str(base), '-maxmem', str(memory), '1', f'{low}-{high}'],
                          input=f'{modulus}\n', text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          env={**os.environ, 'OMP_NUM_THREADS': '1'})


def from_transcript(raw, base):
    params = stage_parameters(raw)
    lo, hi = effective_interval(*params)
    products = extract_products(raw)
    if (not re.search(r'^GMP-ECM 7\.0\.5 .*\[P\+1\]$', raw, re.MULTILINE) or
            f'\nInput number is {COFACTOR} ' not in raw or
            f'\nUsing B1=1, B2={lo}-{hi}, polynomial x^1, x0={base}\n' not in raw or
            f'\nx={base}\n' not in raw or not re.search(r'^Step 2 took \d+ms', raw, re.MULTILINE)):
        raise ValueError('unexpected native input, trace, or completion record')
    indices = [(int(i), int(n)) for i, n in re.findall(r'^Multi-point evaluation (\d+) of (\d+):$', raw, re.MULTILINE)]
    if indices != [(i, params[3]) for i in range(1, params[3]+1)]:
        raise ValueError('missing evaluation in the native transcript')
    return {'cofactor': str(COFACTOR), 'trace': str(base),
            'parameters': list(params), 'effective': [lo, hi],
            'products': list(map(str, products)), 'sha256': product_digest(products)}


def check(record):
    trace = int(record['trace'])
    if not (SMALL+1)**47 <= COFACTOR+1 < (SMALL+1)**48:
        raise ArithmeticError('incorrect maximum prime valuation')
    if (int(record['cofactor']) != COFACTOR or (36*(INITIAL**2-4)+23) % COFACTOR or
            gmpy2.jacobi(-23, COFACTOR) != -1 or not 0 <= trace < COFACTOR or gcd(trace-2, COFACTOR) != 1):
        raise ArithmeticError('incorrect discriminant, cofactor, or stage-one gcd')
    params = record['parameters']
    low, high = effective_interval(*params)
    if ([low, high] != record['effective'] or high != EFFECTIVE_UPPER or
            not low <= SMALL < UPPER <= high or max(wheel_primes(params[0])) > SMALL):
        raise ArithmeticError('incomplete stage-two interval')
    products = list(map(int, record['products']))
    if (len(products) != params[3] or not products or product_digest(products) != record['sha256'] or
            any(not 0 <= v < COFACTOR or gcd(v, COFACTOR) != 1 for v in products)):
        raise ArithmeticError('incorrect stage-two products or gcds')


def positive_controls(ecm):
    # The two Lucas traces have exact order d at p and order four at r.
    # The second control detects a composite order using a narrow interval.
    r = 1000000007
    controls = [(600000041, 6, 100000007, [100000007], 107, 93),
                (1435613, 138, 10403, [101, 103], 3, 2)]
    for p, k, d, prime_factors, left, right in controls:
        if (any(not fmpz(v).is_prime() for v in [p, r, *prime_factors]) or
                gmpy2.jacobi(-23, p) != -1 or p+1 != k*d):
            raise ArithmeticError('invalid positive-control primes')
        a = -11 * pow(6, -1, p) % p
        v = int(gmpy2.lucasv_mod(a, 1, k, p))
        if gmpy2.lucasv_mod(v, 1, d, p) != 2 or any(
                gmpy2.lucasv_mod(v, 1, d//q, p) == 2 for q in prime_factors):
            raise ArithmeticError('invalid control order')
        crt = r * (v * pow(r, -1, p) % p)
        control = native_window(ecm, p*r, crt, d-left, d+right)
        if f'Factor found in step 2: {p}\n' not in control.stdout or not any(
                gcd(v, p*r) == p for v in extract_products(control.stdout)):
            raise ArithmeticError('a positive control failed to recover its known prime')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--controls', action='store_true', help='run just the two quick native positive controls with the archive audit')
    parser.add_argument('--ecm', default='ecm')
    args = parser.parse_args()
    record = json.loads(DATA.read_text())
    check(record)
    if args.replay:
        trace = lucas_trace()
        if trace != int(record['trace']):
            raise ArithmeticError('the reconstructed Lucas trace differs')
        run = native_window(args.ecm, COFACTOR, trace, SMALL, UPPER)
        run.check_returncode()
        if from_transcript(run.stdout, trace) != record:
            raise ArithmeticError('the recomputed stage-two record differs')
    if args.replay or args.controls:
        positive_controls(args.ecm)
        print('Recovered the prescribed factors of the prime-order and composite-order controls.')
    upper = record['effective'][1]
    print(f'At every cofactor prime p with chi = (-23/p), the part of p-chi on primes r > 10^6 with ord_r(2) > 1229 exceeds {upper}.')
    print('For such p <= 2^73, the same bound holds with cutoff 10^8.')


if __name__ == '__main__':
    main()
