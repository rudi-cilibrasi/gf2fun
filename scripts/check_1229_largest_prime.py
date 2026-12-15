"""The largest prime of a short multiple detects a common local order divisor.

--multiple takes h directly, or use --normalized for s before cancellation.
--bases recomputes the new prime products. --replay also repeats the new
GMP-ECM windows. Set --workers to parallelize either recomputation.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import partial
import gzip
import json
from math import gcd, isqrt, prod
from pathlib import Path

from flint import fmpz

from check_1229_excess import BOUND, prior
from check_1229_four_classes import Q, T as LOWER, verify as projected
from check_1229_joint_orders import (
    B, C, DATA, H, OLD, P, STEP, WIDTH, check_full, power, require,
    run_window, signed_orders, wheel_primes,
)
from check_1229_removed_orders import read
from check_1229_short_classes import full_part
from check_1229_two_overlaps import L, Z

CERT = DATA/'degree-1229-largest-prime.json.gz'
X = 50000000000
T = X**3
R = 240000000
START = B**4//T


def intervals():
    starts = [lo for lo, _ in prior()]
    starts.extend(range(BOUND+1, OLD+1, WIDTH))
    starts.extend(range(OLD+1, B+1, WIDTH))
    require(len(starts) == 594, 'old intervals')
    starts.extend(range(B+1, X+1, WIDTH))
    starts.append(X+1)
    return [(i, lo, end-1) for i, (lo, end) in enumerate(zip(starts, starts[1:]))
            if end-1 > START]


def bounds():
    require(H == 10**7 and X**3 < min(L**2, H**5), 'one or four')
    require(P < R < Q and R**3*H > T and Q**2*H**2 > T
            and T < H**3*LOWER and T < H*P**2*Q, 'three')
    require(START == 12705840500 and B**2*H**2 > T and L*H**3 > T, 'extra primes')
    s = STEP*signed_orders()
    require(T**1000 > 2**106623 and (s*T)**1000 > 2**355726
            and (s*T*Z)**1000 > 2**410811, 'periods')
    require(T.bit_length() == 107 and H**5 > T, 'size')


def recompute(job, args):
    label, base, lo, hi, top, memory, row = job
    if base is not None:
        require(power(base, lo, hi) == int(row['base']), 'interval power')
    if args.replay:
        require(run_window(args, label, H, top, int(row['base']), memory) == row,
                'window replay')


def verify(args):
    w = int(read('removed-orders')['d38']['base'])
    v = projected(argparse.Namespace(bases=False, replay=False))
    old = read('joint-orders')
    with gzip.open(CERT) as f:
        rows = json.load(f)
    jobs = []
    cube = rows.pop('cube')
    require(check_full(cube, int(cube['base']), H, R, H) >= R
            and max(wheel_primes(cube['wheel'])) < H, 'cube')
    jobs.append(('cube', v, P+1, R, R, 120, cube))
    current = START
    reused = 0
    for i, lo, hi in intervals():
        require(lo <= current+1 <= hi, 'interval gap')
        current = hi
        top = isqrt(T//lo)
        before = old[f'w{i}'] if i < 594 else None
        if before and before['effective'][1] >= top:
            require(check_full(before, int(before['base']), *before['requested'], H) >= top
                    and max(wheel_primes(before['wheel'])) < H, 'earlier window')
            reused += 1
            continue
        row = rows.pop(str(i))
        base = int(row['base'])
        require(check_full(row, base, H, top, H) >= top and
                max(wheel_primes(row['wheel'])) < H, 'interval coverage')
        if before:
            require(base == int(before['base']), 'existing power')
        jobs.append((str(i), None if before else w, lo, hi, top, 240, row))
    require(current == X and not rows and len(jobs) == 537, 'archive')
    require(reused == 87 and sum(job[-1]['count'] for job in jobs) == 1359,
            'window counts')
    print('Reused', reused, 'new products', sum(job[-1]['count'] for job in jobs))
    if args.bases or args.replay:
        with ProcessPoolExecutor(args.workers) as pool:
            list(pool.map(partial(recompute, args=args), jobs))
    return w


def classify(n, w, h, cutoff=H, threshold=X):
    require(0 < h <= T, 'range')
    primes = [(int(p), e) for p, e in fmpz(h).factor() if p > cutoff]
    if not primes:
        require(gcd(n, pow(w, h, n)-1) == 1, 'smooth hit')
        return {}
    require(all(fmpz(p).is_prime() for p, _ in primes), 'support')
    core = prod(p**e for p, e in primes)
    r, e = max(primes)
    candidates = {core}
    if r > threshold and sum(j for p, j in primes) <= 3:
        candidates.add(r**e)
        candidates.update(r**e*p for p, _ in primes if p != r and e == 1)
    rest = full_part(n, pow(w, h, n)-1)
    require(gcd(n, pow(w, h//r, n)-1) == 1, 'incomplete largest power')
    result = {}
    for order in sorted(candidates):
        if rest == 1:
            break
        part = full_part(rest, pow(w, order, rest)-1)
        if part > 1:
            require((part-1) % order == 0, 'order congruence')
            result[order] = part
            rest //= part
    require(rest == 1, 'partition')
    return result


def controls():
    for h, orders, threshold in [(105, [7, 21, 35, 105], 5), (105, [105], 7),
                                 (245, [49, 245], 5), (1155, [1155], 5)]:
        n, w, expected = 1, 0, {}
        for order in orders + [13]:
            p = next(x for x in range(1+2*order, 100000, 2*order)
                     if fmpz(x).is_prime() and n % x)
            v = next(a for a in range(2, p) if all(
                pow(a, (p-1)//int(q), p) != 1 for q, _ in fmpz(order).factor()))
            a = pow(v, (p-1)//order, p)
            if pow(a, order, p*p) == 1:
                a += p
            block = p**3 if n == 1 else p
            w += n*((a-w)*pow(n, -1, block) % block)
            n *= block
            if order != 13:
                expected[order] = block
        require(classify(n, w, 8*h, 2, threshold) == expected, 'planted partition')
    print('Planted partitions verified')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bases', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--multiple', type=int)
    group.add_argument('--normalized', type=int)
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    bounds()
    controls()
    w = verify(args)
    h = args.multiple
    if args.normalized is not None:
        h = args.normalized//gcd(args.normalized, C-1)
    if h is not None:
        print('Local order and factor', classify(C, w, h))
