"""Verify sparse reciprocal pentanomials and quadratic lifts at degree 2458.

Build check_1229_reciprocal_lifts.cpp with NTL, GMP and OpenMP and pass
the executable as the sole argument. Requires python-flint. The complete
run also checks selected lifts directly in their degree-2458 quotient rings.
"""
import argparse
import csv
import gzip
import hashlib
import json
import subprocess
from collections import Counter
from math import prod
from pathlib import Path

from flint import fmpz

from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_factor_base import DATA, irreducible, polynomial

N = 1229
Q = (1 << N) + 1


def plus_one_power(exponent):
    """Coefficient mask of (X+1)^exponent."""
    result = 1
    while exponent:
        power = exponent & -exponent
        result ^= result << power
        exponent -= power
    return result


def lifts(taps):
    circle = mixed = 0
    for e in (0, *taps, N):
        # X^n (X+X^-1)^e and its translate by one.
        circle ^= plus_one_power(2 * e) << (N - e)
        mixed ^= plus_one_power(N - e) << (2 * e)
    return circle, mixed


def cubic_trace_lifts(tap_sets):
    """Polynomials for W^2+r^2 W+r, using S=W*r and S^2+S=W^3."""
    x = polynomial(2)
    x3 = x**3
    a, b = 0*x, x**0
    a_terms, b_terms = [], []
    for e in range(N+1):
        a_terms.append(a.left_shift(N-e))
        b_terms.append(b.left_shift(N-e))
        a, b = a+b, x3*a
    for taps in tap_sets:
        if not ((1 in taps) ^ ((1 in taps) and (2 in taps)) ^ (3 in taps)):
            continue
        exponents = (0, *taps, N)
        u = sum((a_terms[e] for e in exponents), 0*x)
        v = sum((b_terms[e] for e in exponents), 0*x)
        norm = v*v + u*v + x3*u*u
        result = norm.right_shift(N)
        if result.degree() != 2*N or norm != result.left_shift(N):
            raise ArithmeticError('incorrect quadratic resultant')
        yield taps, result


def check(backend):
    primes = json.loads((DATA/'degree-2458-projective-orders.json').read_text())['relative_primes']
    if len(set(primes)) != 4 or prod(primes) != Q or not all(fmpz(p).is_prime() for p in primes):
        raise ArithmeticError('incomplete circle factorization')
    if hashlib.sha256(gzip.decompress(SUPPORTS.read_bytes())).hexdigest() != SUPPORT_DIGEST:
        raise ArithmeticError('incorrect irreducible-support census')
    with gzip.open(SUPPORTS, 'rt', newline='') as stream:
        representatives = {tuple(map(int, (r['a'], r['b'], r['c']))): int(r['missing_mask'])
                           for r in csv.DictReader(stream)}
    candidates = [t for t in representatives if t[0] == 1]
    if len(candidates) != len(set(candidates)) or len(candidates) != 1203:
        raise ArithmeticError('incorrect number of low-tap candidates')

    dickson = [0, 2]
    while len(dickson) <= N:
        dickson.append((dickson[-1] << 1) ^ dickson[-2])
    # j=0 represents the sole reciprocal trinomial, whose trace equation is D_n=1.
    traces = [dickson[N] ^ dickson[j] ^ 1 for j in range(N)]
    masks = traces + [(1 << N) + 1 + sum(1 << e for e in taps) for taps in candidates]
    def circle_indices(masks, *options):
        payload = [str(len(primes)), *map(str, primes), *map(str, masks)]
        output = subprocess.run([backend.resolve(), *options], input='\n'.join(payload)+'\n',
                                text=True, capture_output=True, check=True)
        indices = [int(line) for line in output.stdout.splitlines()]
        if len(indices) != len(masks):
            raise ArithmeticError('incomplete native census')
        return indices

    indices = circle_indices(masks)
    axis = {j:i for j,i in enumerate(indices[:N]) if i}
    if axis != {80:1,260:1,440:3,556:1,826:1,1064:1}:
        raise ArithmeticError('incorrect reciprocal-pentanomial orders')
    indices = dict(zip(candidates, indices[N:]))
    if Counter(indices.values()) != {1:814,3:388,7377:1} or indices[1,80,255] != 7377:
        raise ArithmeticError('incorrect candidate circle-order distribution')
    weights = {taps:tuple(v.bit_count() for v in lifts(taps)) for taps in indices}
    circle_weight = min(w[0] for w in weights.values())
    mixed_weight = min(w[1] for w in weights.values())
    circle_min = {t for t,w in weights.items() if w[0] == circle_weight}
    mixed_min = {t for t,w in weights.items() if w[1] == mixed_weight}
    if (circle_min != {(1,94,1101),(1,286,1221)} or weights[1,286,1221][0] != 67
            or mixed_min != {(1,2,627),(1,3,1184)} or weights[1,2,627][1] != 97):
        raise ArithmeticError('incorrect lift weight minima')

    x = polynomial(2)
    def verify_circle(f, index):
        if not irreducible(f) or x.pow_mod(Q//index,f) != 1:
            raise ArithmeticError('failed direct quadratic-field order check')
        if any(x.pow_mod((Q//index)//p,f) == 1 for p in primes if (Q//index) % p == 0):
            raise ArithmeticError('incorrect exact order in the quadratic field')

    for j,index in axis.items():
        verify_circle(polynomial(sum(1 << i for i in (0,N-j,N,N+j,2*N))), index)
    record = json.loads((DATA/'degree-2458-reciprocal-product.json').read_text())
    j, phase, power = (record[k] for k in ('j', 'phase', 'circle_power'))
    if (j, phase, power) != (556, 145, 5) or axis.get(j) != 1:
        raise ArithmeticError('incorrect full-circle product parameters')
    f = polynomial(sum(1 << e for e in (0, N-j, N, N+j, 2*N)))
    generator = polynomial(int(record['certified_generator_hex'], 16))
    reference = json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())
    if polynomial(int(reference['modulus_hex'], 16)).compose_mod(generator, f) != 0:
        raise ArithmeticError('subfield generator failed its certified polynomial')
    product = x.pow_mod(power, f) * generator.pow_mod(1 << phase, f) % f
    product_mask = int(record['minimal_polynomial_hex'], 16)
    if (record['weight'] != 1125 or product_mask.bit_count() != 1125 or product_mask.bit_length() != 2*N+1
            or polynomial(product_mask).compose_mod(product, f) != 0
            or product.pow_mod(Q, f) != generator.pow_mod(1 << (phase+1), f)
            or product.pow_mod(Q-2, f) != x.pow_mod((-2*power) % Q, f)):
        raise ArithmeticError('incorrect primitive quadratic-field product')
    for taps in circle_min | mixed_min | {(1,80,255)}:
        c,m = lifts(taps)
        f = polynomial(c)
        verify_circle(f, indices[taps])
        if polynomial(m)(x+1) != f or x*(x+1).pow_mod(Q, f) % f != x*x+1:
            raise ArithmeticError('incorrect translated polynomial or relative norm')
    both_orientations = (t for taps in representatives
                         for t in (taps, tuple(N-e for e in reversed(taps))))
    cube_weights = {}
    lightest = None
    lightest_polynomial = None
    for taps, poly in cubic_trace_lifts(both_orientations):
        weight = sum(int(c) for c in poly)
        cube_weights[taps] = weight
        if lightest is None or weight < lightest:
            lightest, lightest_polynomial = weight, poly
    masks = [(1 << N) + 1 + sum(1 << e for e in t) for t in cube_weights]
    cube_orders = dict(zip(cube_weights, circle_indices(masks, '--cube')))
    if (len(cube_weights) != 2912 or 0 in cube_orders.values()
            or lightest != 101
            or [t for t, w in cube_weights.items() if w == lightest] != [(3, 1211, 1214)]):
        raise ArithmeticError('incorrect cubic-trace lift census')
    if (Counter(cube_orders.values()) != {1: 1954, 3: 957, 2459: 1}
            or cube_orders[3, 406, 1076] != 2459 or cube_orders[3, 1211, 1214] != 3):
        raise ArithmeticError('incorrect cubic-trace circle indices')
    full_lifts = {t for t, i in indices.items() if i == 1} | {t for t, i in cube_orders.items() if i == 1}
    pairs = {min(t, tuple(N-e for e in reversed(t))) for t in full_lifts}
    if len(full_lifts) != 2220 or len(pairs) != 2217 or any(representatives[t] for t in pairs):
        raise ArithmeticError('incorrect coverage of surviving reciprocal pairs')
    if not irreducible(lightest_polynomial):
        raise ArithmeticError('reducible extremal quadratic lift')
    trace_root = x.pow_mod(Q, lightest_polynomial)
    p = polynomial((1 << N) + 1 + sum(1 << e for e in (3, 1211, 1214)))
    if (p.compose_mod(trace_root, lightest_polynomial) != 0
            or (x*x + trace_root*trace_root*x + trace_root) % lightest_polynomial != 0):
        raise ArithmeticError('incorrect extremal relative norm')
    circle = x.pow_mod(Q-2, lightest_polynomial)  # 2^n-1
    index = cube_orders[3, 1211, 1214]
    if (circle.pow_mod(Q//index, lightest_polynomial) != 1
            or any(circle.pow_mod(Q//(index*p), lightest_polynomial) == 1
                   for p in primes if Q//index % p == 0)):
        raise ArithmeticError('incorrect extremal circle index')
    print('The 2912 cubic-trace lifts have circle indices', dict(sorted(Counter(cube_orders.values()).items())))
    print('The minimum cubic-trace lift has weight 101 and circle index', index)
    print('Five reciprocal pentanomials attain exact order 2^1229+1; the sixth has index three.')
    print('The 1203 sparse traces have circle indices', dict(sorted(Counter(indices.values()).items())))
    print('The minimum circle and translated weights are 67 and 97.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    check(parser.parse_args().backend)
