"""Split degree-1229 cofactor primes using a cubing return, without factoring the time.

Pass --return-time T for a positive verified or proposed return on --taps.
The default checks arithmetic, archive gcds and synthetic tests.
--chains recomputes all four power chains.
--bases recomputes the new prime products. --replay also runs GMP-ECM 7.0.5.
"""
import argparse
import gzip
import json
import secrets
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from math import gcd, isqrt, lcm, prod

import gmpy2
from flint import fmpz, nmod_poly

from check_1229_common_period import DATA as PRIOR, verify
from check_1229_large_orders import (
    ARCHIVE, BLOCK, COFACTOR as C, END, H, LIMIT, STEP, WIDTH, balanced_product,
    check_full, prime_interval, require, run_window, signed_orders,
)
from check_1229_order_358548 import (
    CERT as PREVIOUS, U, V as START, audit as earlier, check_row, later_base, replay,
)
from check_degree_1229 import GROUP, KNOWN, N, PRIMES, check_known_order
from check_factor_base import DATA, irreducible, modulus

CERT = DATA / 'degree-1229-return-split.json.gz'
V = 2093214523362430686
FLOOR = 5145121298424854626189
BOUND = 2**66
CUT = STEP*BOUND+1
CAP = 9109
ROUNDS = 12


def check_block(item, *, args, y):
    i, row, inherited = item
    if i < 102:
        lo = H+1+i*WIDTH
        base = int(inherited['base'])
        upper = BOUND//lo
    else:
        lo = isqrt(LIMIT)+1+(i-102)*WIDTH
        hi = min(lo+WIDTH-1, isqrt(BOUND))
        upper = max(40*10**9, BOUND//lo)
        base = int(row['base'])
        if args.bases or args.replay:
            z = y
            for x in range(lo, hi+1, BLOCK):
                e = balanced_product(prime_interval(x, min(x+BLOCK-1, hi)))
                z = int(gmpy2.powmod(z, e, C))
            require(z == base, 'incorrect starting residue')
    check_full(row, base, H, upper, H)
    if args.replay:
        got = run_window(args, f'block{i}', H, upper, base, 240)
        require(got == row, 'GMP-ECM replay mismatch')
    return row['count']


def audit(args):
    verify(argparse.Namespace(replay=False, workers=1, bases=False, extra=False))
    previous = json.loads(PRIOR.read_text())['blocks']
    z = int(json.loads(ARCHIVE.read_text())['windows']['linear']['base'])
    y = pow(z, signed_orders(), C)
    with gzip.open(CERT) as stream:
        record = json.load(stream)
        rows = record['windows']
    base = later_base(10**15)
    with gzip.open(PREVIOUS) as stream:
        earlier(json.load(stream)['windows'], base)
    archive = dict(enumerate(record['prefixes'], 36))
    require(len(archive) == 2, 'incomplete prefixes')
    end = START
    for i, rec in archive.items():
        lo, hi = check_row(i, rec, base)
        require(lo <= end+1 and end < hi, 'gap in prefix coverage')
        end = hi
        if args.replay:
            replay(i, args=args, base=base, archive=archive)
    require(end == V < 3*U and FLOOR == 1+STEP*V < 2**75, 'prime bound')
    require((KNOWN*FLOOR)**1000 > 2**358601, 'order bound')
    require(C//(FLOOR+1)**12 == 155144559043716726903555 < CUT, 'largest factor')
    for b, k in ((73, 8), (74, 11), (75, 12)):
        require((FLOOR+1)**(k-1)*2**(b*(14-k)) > C, 'multiplicity bound')
    print('Cofactor primes above', FLOOR, 'survivor orders above 2^358.601')
    first = [i for i, row in enumerate(previous)
             if row['effective'][1] < BOUND//(H+1+i*WIDTH)]
    more = (isqrt(BOUND)-isqrt(LIMIT)+WIDTH-1)//WIDTH
    require(first == list(range(27)) and more == 42 and len(previous) == 102,
            'wrong coverage')
    indices = first+list(range(102, 102+more))
    items = [(i, r, previous[i] if i < 102 else None)
             for i, r in zip(indices, rows, strict=True)]
    check = partial(check_block, args=args, y=y)
    if args.workers == 1:
        total = sum(map(check, items))
    else:
        with ProcessPoolExecutor(args.workers) as pool:
            total = sum(pool.map(check, items))
    require(total == 172 and sum(row['count'] for row in rows[:27]) == 88, 'block count')
    print('New window products', total)
    require((FLOOR+1)**14 > C and (1+16*STEP*U)**2*(FLOOR+1)**11 > C,
            'short multiplier bound')
    require(1+16*STEP*U < 2**76 and strip(1, 15) == 45045, 'short exponent')
    require(strip(1).bit_length() == 13108, 'full exponent')
    require(len(record['chains']) == 4, 'missing chain')
    for a, pair in zip((2, 3, 5, 7), record['chains'], strict=True):
        x, product = map(int, pair)
        require(0 < x < C and 0 < product < C and gcd(product, C) == 1, 'chain gcd')
        if args.chains or args.replay:
            require(chain(a, y) == (x, product), 'chain replay mismatch')
        print('Power chain', a, 'unit product verified')
    require(H**3 > BOUND and END > H and STEP == 2*N == 2458, 'range')
    require(BOUND//(END+1) == 472893 <= 2955727, 'first cutoff')
    require(BOUND//405344966936977 == 182035 <= 307395, 'second cutoff')
    require(BOUND//(81*10**14+1) == CAP < 2**14 and CAP < N*N, 'third cutoff')
    require(CUT == 181368387732712311488513 and 78*2**128 < STEP**ROUNDS, 'probability')


def chain(a, y):
    x = y = gmpy2.mpz(y)
    value = gmpy2.mpz(C)
    inv = gmpy2.invert(y, value)
    acc = gmpy2.mpz(1)
    for _ in range(2**25):
        x = gmpy2.powmod(x, a, value)
        acc = acc*(x-y)*(x-inv) % value
    return int(x), int(acc)


def strip(time, cap=CAP):
    require(time > 0, 'expected a positive multiple')
    exponent = time*lcm(*range(1, cap+1))
    for p in (2, N):
        while exponent % p == 0:
            exponent //= p
    return exponent


def signatures(value, base, exponent):
    """Yield tests whose zero sets distinguish the 2 and 1229 parts."""
    z = pow(base, exponent, value)
    binary = pow(z, N*N, value)
    for _ in range(14):
        yield binary-1
        binary = binary*binary % value
    odd = pow(z, 2**14, value)
    for part in (odd, pow(odd, N, value)):
        for i in range(N):
            yield part-(1 << i)


def partition(value, exponent, samples):
    """A test separates entire prime powers, even for nonsquarefree inputs."""
    pieces = [value]
    for a in samples:
        for test in signatures(value, a, exponent):
            d = gcd(test, value)
            if d in (1, value):
                continue
            # Saturate the divisor, retaining every copy of each prime.
            while True:
                larger = gcd(d*d, value)
                if d == larger:
                    break
                d = larger
            new = []
            for m in pieces:
                t = gcd(d, m)
                if t > 1:
                    new.append(t)
                if t < m:
                    new.append(m//t)
            pieces = new
    require(prod(pieces) == value, 'wrong product')
    return sorted(pieces)


def classify(pieces):
    primes = []
    composites = []
    for m in pieces:
        x = fmpz(m)
        if x.is_prime():
            primes.append(m)
        elif x.is_perfect_power():
            for j in range(2, m.bit_length()):
                p = x.root(j)
                if p**j == x and p.is_prime():
                    primes.extend([int(p)]*j)
                    break
            else:
                composites.append(m)
        else:
            composites.append(m)
    require(prod(primes)*prod(composites) == prod(pieces), 'classification')
    return sorted(primes), sorted(composites)


def completions():
    from collections import Counter
    from check_1229_order_358548 import PRIOR as INPUTS, WEIGHTS, cap, graph, single

    with gzip.open(INPUTS) as stream:
        inputs, _, rows, eligible = single(json.load(stream))
    _, _, _, _, counts = graph(inputs, eligible, rows)
    with gzip.open(WEIGHTS) as stream:
        weights = [(t, [0]*i+v+[0]*(160-i-len(v))) for t, i, v in json.load(stream)]
    require(sum(counts.values()) == 9555, 'unexpected core')
    counts.update({13: 294, 26: 293, 52: 293})
    for d, n in enumerate((1, 1, 2, 2, 3, 3), 15):
        index = cap(counts+Counter({d: n}), weights)
        require(index < FLOOR, 'completion failed')
        print('Degree', d, 'count', n, 'index bound', index)


def controls():
    time = lcm(*[p-1 for p in PRIMES])
    test = KNOWN*PRIMES[0]**2
    exponent = strip(time)
    require(gcd(exponent, STEP) == 1, 'stripping failed')
    require(partition(test, exponent, [1]) == [test], 'constant base split')
    pieces = partition(test, exponent, [3, 5, 7])
    require(classify(pieces) == (sorted([*PRIMES, PRIMES[0], PRIMES[0]]), []),
            'planted split failed')
    require(classify([KNOWN**2]) == ([], [KNOWN**2]), 'composite power accepted')
    require(partition(GROUP, exponent, [3, 5, 7]) == [*PRIMES, C], 'group control')
    print('Recovered all four known primes including a planted cube')


def recover(time, taps, rounds, short=False):
    require(len(taps) == 3 and 0 < taps[0] < taps[1] < taps[2] < N, 'invalid taps')
    require(time > 0 and rounds > 0, 'time and rounds must be positive')
    f = modulus(N, taps)
    require(irreducible(f), 'reducible input')
    check_known_order(f)
    x = nmod_poly([0, 1], 2)
    e = pow(3, time, GROUP)
    require(x.pow_mod(e, f) == x, 'not a return for this root')
    g = gcd(C, e-1)
    if g < C:
        require(g > 1, 'missing cofactor projection')
        print('Nonprimitive. Proper cofactor divisor', g)
        return
    exponent = strip(time, 15 if short else CAP)
    samples = [secrets.randbelow(C) for _ in range(rounds)]
    print('Random residues', samples, flush=True)
    pieces = partition(C, exponent, samples)
    primes, rest = classify(pieces)
    print('Proved primes', primes, 'composite blocks', rest)
    for p in sorted(set(primes)):
        if x.pow_mod(GROUP//p, f) == 1:
            print('Nonprimitive. Missing prime test', p)
            return
    print('Inconclusive. Composite remainder.' if rest else 'Primitive by complete prime tests.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--period', action='store_true', help='check all six period completions')
    parser.add_argument('--short', action='store_true', help='use multiplier cap 15')
    parser.add_argument('--chains', action='store_true', help='repeat the four power chains')
    parser.add_argument('--bases', action='store_true')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', default='ecm')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--return-time', type=int)
    parser.add_argument('--rounds', type=int, default=ROUNDS)
    parser.add_argument('--taps', type=int, nargs=3, default=(27, 50, 77))
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    controls()
    audit(args)
    if args.period:
        completions()
    if args.return_time is not None:
        recover(args.return_time, args.taps, args.rounds, args.short)
