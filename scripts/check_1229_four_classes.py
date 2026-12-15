"""Classify local orders from a short multiple at degree 1229."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from math import gcd, prod
from pathlib import Path

from flint import fmpz
import gmpy2

from check_1229_hints import (
    C, DATA, LOWER as H, PRIOR_LIMIT, STEP, check_full, require, run_window,
    split, verify_window, wheel_primes,
)
from check_1229_joint_orders import B, P
from check_1229_return_split import BLOCK, balanced_product, prime_interval
from check_1229_short_classes import decode, full_part, read, signed_orders
from check_1229_two_overlaps import L

Q = 2400000000
WIDTH = 10000000
T = 1 << 47
D = L*B**2
CERT = DATA/'degree-1229-four-classes.json'


def transition(job):
    lo, v, expected = job
    for i in range(lo+1, lo+WIDTH+1, BLOCK):
        power = balanced_product(prime_interval(i, min(i+BLOCK-1, lo+WIDTH)))
        v = int(gmpy2.powmod(v, power, C))
    require(v == expected, f'power through {lo+WIDTH}')
    return lo+WIDTH


def verify(args):
    z = verify_window(argparse.Namespace(replay=False))
    data = json.loads(CERT.read_text())
    chain = [z] + list(map(int, data['chain']))
    starts = range(PRIOR_LIMIT, Q, WIDTH)
    require(len(chain) == 174 and starts[-1]+WIDTH == Q, 'length')
    require(all(0 < x < C and gcd(x*(x-1), C) == 1 for x in chain), 'units')
    if args.bases or args.replay:
        jobs = zip(starts, chain[:-1], chain[1:], strict=True)
        with ProcessPoolExecutor(args.workers) as pool:
            for end in pool.map(transition, jobs):
                if end % 100000000 == 0:
                    print('Verified through', end, flush=True)
    v = chain[-1]
    row = data['window']
    require(check_full(row, v, H, T, H) >= T and max(wheel_primes(row['wheel'])) < H,
            'order window')
    if args.replay:
        require(run_window(args, 'final', H, T, v, 2150) == row, 'replay')
    print('Checked unit residues and interval', row['effective'])
    return v


def auxiliary(n, v, support, bits=47):
    require(support > 0, 'positive auxiliary integer')
    x = pow(v, support**40, n)
    g = gcd(x-1, n)
    if g != 1:
        return g if g < n else None
    return split(n, x, [], bits=bits)


def bounds():
    require(H**41 > C and H**2 > Q, 'auxiliary powers')
    for s, k in enumerate([13, 8, 6, 4, 3, 2, 2, 1, 1, 1, 1], 2):
        require((STEP*min(Q**(k+2), T**(k+1)))**s > C, 'auxiliary count')
    require(H == 10**7 and P == 190000000 and L == 22612*10**12 and
            B == 35500000000 and STEP == 2458, 'previous bounds')
    require(L < P**2 and L < H**3 and P < Q and D < H**6, 'multiplicities')
    require(D < min(H**2*Q*T, Q**4, H**2*Q**3, H*Q**2*T) and H*Q > L,
            'four factors')
    require(min(L**2, H*Q**3) > B**3 and D//B**3 == 636957 < H, 'padding')
    require(D.bit_length() == 125 and (STEP*signed_orders()*D)**1000 > 2**373524,
            'period')
    x = STEP*H*Q**2
    require(C < x**8*(STEP*Q**3)*2**64 and 2**73 < x, 'digits')


def partition(n, w, multiple, cutoff=H):
    """Verify divisibility at each prime, then use the classification."""
    require(0 < multiple <= D and gcd(w, n) == 1, 'input')
    require(full_part(n, pow(w, multiple, n)-1) == n, 'not a common multiple')
    primes = [int(p) for p, _ in fmpz(multiple).factor() if p > cutoff]
    m = prod(primes)
    require(2 <= len(primes) <= 4 and all(fmpz(p).is_prime() for p in primes)
            and multiple % m == 0 and multiple//m <= D//B**3, 'support')
    rest, groups = n, {}
    for p in primes:
        order = m//p
        block = full_part(n, pow(w, order, n)-1)
        require(block > 1 and rest % block == 0, 'absent or overlapping class')
        groups[order] = block
        rest //= block
    if rest > 1:
        groups[m] = rest
    require(all(gcd(block, n//block) == 1 for block in groups.values()), 'coprimality')
    return groups


def recover(groups, step=STEP):
    result = []
    for order, block in groups.items():
        factors = decode(block, step*order)
        if factors is None:
            return None
        result.extend(factors)
    require(prod(result) == prod(groups.values()), 'reconstruction')
    return sorted(result)


def controls():
    # Orders 15 and 11. Test complete support, omission and excess support.
    n = 31*23
    v = next(x for x in range(n) if x % 31 == 9 and x % 23 == 2)
    require(auxiliary(n, v, 15, 3) == auxiliary(n, v, 3**4, 3) == 31
            and auxiliary(n, v, 165, 3) is None, 'auxiliary split')
    require(full_part(n, pow(v, 15, n)-1) == 31, 'incomplete coverage')
    for m in [15, 105, 1155]:
        orders = [m//int(p) for p, _ in fmpz(m).factor()]
        for include in [False, True]:
            groups, w, n = {}, 0, 1
            for order in orders + ([m] if include else []):
                p = next(1+i*order for i in range(2, 1000, 2)
                         if fmpz(1+i*order).is_prime() and n % (1+i*order))
                g = next(a for a in range(2, p) if all(
                    pow(a, (p-1)//int(t), p) != 1 for t, _ in fmpz(p-1).factor()))
                a = pow(g, (p-1)//order, p)
                if pow(a, order, p*p) == 1:
                    a += p
                block = p**4 if n == 1 else p
                groups[order] = block
                w += n*((a-w)*pow(n, -1, block) % block)
                n *= block
            require(partition(n, w, 2**19*m, 2) == groups, 'planted classes')
    radix = 2**97
    ps = [1+i*radix for i in range(1, 1000) if fmpz(1+i*radix).is_prime()]
    sample = (ps[:3]*9)[:9]
    require(len(set(sample)) == 3 and recover({1: prod(sample)}, radix) == sorted(sample),
            'degree nine')
    print('Planted partitions and digit recovery passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bases', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', default='ecm')
    parser.add_argument('--multiple', type=int)
    parser.add_argument('--auxiliary', type=int)
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    bounds()
    controls()
    v = verify(args)
    if args.auxiliary is not None:
        print('Proper divisor or None', auxiliary(C, v, args.auxiliary))
    if args.multiple is not None:
        w = int(read('removed-orders')['d38']['base'])
        classes = partition(C, w, args.multiple)
        print('Verified order classes', classes)
        print('Verified prime list or None', recover(classes))
