"""Recover an exact degree-1229 root order from an unfactored cubing time.

--large exercises the 38-bit search with planted primes.
--time M --taps I J K takes a raw positive cubing time, not divided by S.
The recovery guarantee assumes at most one distinct large prime in the gcd.
All returned factorizations and orders are checked without this assumption.
"""
import argparse
from functools import lru_cache
from math import gcd, isqrt, prod
from random import Random
from secrets import randbelow

import gmpy2
from flint import fmpz, nmod_poly

from check_1229_progression import (
    C, GROUP, KNOWN, N, PRIMES, STEP, U, exact_order, geometric_rows, irreducible,
    modulus, prime, require, saturate, signed_orders,
)

BITS = 38
J = 6743630099247053450365
P = STEP*U*2**BITS
DRAWS = 14


@lru_cache(maxsize=None)
def smooth(bits):
    """Highest powers <= 2^bits of primes through 2^(bits/2), excluding N."""
    bound = 1 << bits
    cut = isqrt(bound)
    result = 1
    for j in range(1, bits+1):
        x = min(cut, int(gmpy2.iroot(bound, j)[0]))
        result *= int(gmpy2.primorial(x))
    return strip(result)


def strip(x):
    while x % N == 0:
        x //= N
    return x


def split_orders(n, z, bits):
    """Saturated blocks indexed by first odd return. None denotes no hit."""
    require(bits >= 3 and gcd(n, z) == 1, 'odd search')
    width = 1 << (bits//2)
    height = 1 << (bits-1-bits//2)
    step = z*z % n
    rows = geometric_rows(n, step, z, width, height)
    blocks = {}
    rest = n
    for j in range(height):
        if gcd(rest, int(rows[width+j])) == 1:
            continue
        start = 1+2*width*j
        power = pow(z, start, rest)
        for i in range(width):
            if gcd(rest, power-1) != 1:
                part = saturate(rest, power-1)
                blocks[start+2*i] = part
                rest //= part
                if rest == 1:
                    return blocks
            power = power*step % rest
    blocks[None] = rest
    return blocks


def combine(n, values):
    """Use the first nonidentity entry at each prime, preserving prime powers."""
    rest, z = n, 0
    for value in values:
        trivial = saturate(rest, value-1)
        part = rest//trivial
        if part > 1:
            other = n//part
            z += other*(pow(other, -1, part)*value % part)
        rest = trivial
        if rest == 1:
            break
    active = n//rest
    return rest, active, z % active


def refine(blocks, part):
    answer = []
    for b in blocks:
        a = gcd(b, part)
        if a > 1:
            answer.append(a)
        if a < b:
            answer.append(b//a)
    return answer


def powers(blocks):
    result = []
    for b in blocks:
        for i in range(1, 13):
            p = int(fmpz(b).root(i))
            if p**i == b and prime(p):
                result.extend([p]*i)
                break
        else:
            return None
    return sorted(result)


def labels(n, root, values, t, depth):
    """Refine by comparisons with roots of unity, including all N-adic levels."""
    blocks = [n]
    if powers(blocks):
        return blocks
    table = [1]
    for _ in range(1, N):
        table.append(table[-1]*root % n)
    for a in values:
        value = pow(a, t, n)
        for _ in range(depth):
            if saturate(n, value-1) == n:
                break
            for label in table:
                if gcd(n, value-label) > 1:
                    part = saturate(n, value-label)
                    if part < n:
                        blocks = refine(blocks, part)
            value = pow(value, N, n)
        if powers(blocks):
            break
    return blocks


def recover(n, m, root=2, bits=BITS, draw=randbelow, trace=None, remaining=None):
    require(n > 0 and m > 0 and 3 <= bits <= BITS, 'input')
    if n == 1:
        return []
    require(gcd(root-1, n) == 1 and saturate(n, pow(root, N, n)-1) == n,
            'primitive root of unity at each prime')
    answer = powers([n])
    if answer:
        return answer
    depth = 1
    while N**depth <= n:
        depth += 1
    exponent = strip(2*m)*smooth(bits)
    values, projected = [], []
    for _ in range(DRAWS):
        x = draw(n)
        while gcd(x, n) != 1:
            x = draw(n)
        a = int(gmpy2.powmod(x, exponent, n))
        values.append(a)
        projected.append(pow(a, N**depth, n))
    quiet, active, z = combine(n, projected)
    groups = split_orders(active, z, bits) if active > 1 else {}
    if quiet > 1:
        groups[1] = quiet
    require(prod(groups.values()) == n, 'partition')
    if trace is not None:
        trace.update(groups)
    blocks = []
    for t, part in groups.items():
        if t is None:
            blocks.append(part)
        else:
            blocks.extend(labels(part, root, values, t, depth))
    require(prod(blocks) == n, 'refined product')
    if remaining is not None:
        remaining.extend(blocks)
    answer = powers(blocks)
    if answer is not None:
        require(prod(answer) == n and all(map(prime, answer)), 'prime factorization')
    return answer


def crt(ps, residues):
    n = prod(ps)
    return sum(v*(n//p)*pow(n//p, -1, p) for p, v in zip(ps, residues, strict=True)) % n


def planted(bits):
    """Shared orders, distinct orders in one row, smooth and oversized cases."""
    bound = 1 << bits
    large = bits == BITS
    t = int(gmpy2.next_prime(bound//2+12345)) if large else 541
    u = int(gmpy2.next_prime(t+1))
    v = next(i for i in range(bound-1, 1, -2) if prime(i))
    outside = int(gmpy2.next_prime(2*bound))
    require(t < u < v < bound and (t-1)//(2*isqrt(bound)) == (u-1)//(2*isqrt(bound)),
            'planted row')
    orders = [t, t, u, v, 1, 1, outside]
    shapes = [t, t, u, v, 2**(bits-1), N**2, outside]
    qs, ps = [], []
    q = U
    for h in shapes:
        while True:
            q = int(gmpy2.next_prime(q))
            p = 1+STEP*h*q
            if prime(p):
                break
        qs.append(q)
        ps.append(p)
    m = prod(qs)*N**3
    require(all(prime(x) for x in [t, u, v, outside, *qs]), 'planted parameters')
    # One root of exact order N at every prime, including the prime with N^3.
    def element(p, order):
        return next(pow(i, (p-1)//order, p) for i in range(2, 500)
                    if pow(i, (p-1)//order, p) != 1)
    roots = [element(p, N) for p in ps]
    root = crt(ps, roots)
    components = [element(p, h) if h > 1 else 1 for p, h in zip(ps, orders)]
    first, second = components[:], components[:]
    first[0], second[1] = 1, 1
    # Force comparisons at distinct N-adic levels in the smooth block.
    first[4] = roots[4]
    first[5] = next(pow(i, (ps[5]-1)//N**3, ps[5]) for i in range(2, 500)
                    if pow(i, (ps[5]-1)//N, ps[5]) != 1)
    second[0] = second[0]*roots[0] % ps[0]
    # The other draws cannot help to separate the two shared-order primes.
    inputs = iter([crt(ps, first), crt(ps, second)]+[1]*(DRAWS-2))
    factors = sorted(ps+[ps[0], ps[4]])
    n = prod(factors)
    groups = {}
    answer = recover(n, m, root, bits, lambda _: next(inputs), groups)
    require(answer == factors, 'planted recovery')
    require(groups == {t: ps[0]**2*ps[1], u: ps[2], v: ps[3],
                       1: ps[4]**2*ps[5], None: ps[6]}, 'planted groups')
    print('Recovered', len(answer), 'factors of a', n.bit_length(), 'bit sample.',
          'Residual orders', sorted(i for i in groups if i is not None))


def field(taps):
    require(0 < taps[0] < taps[1] < taps[2] < N, 'three increasing taps')
    f = modulus(N, taps)
    require(irreducible(f), 'reducible polynomial')
    return nmod_poly([0, 1], 2), f


H = 40_000_000


@lru_cache(maxsize=None)
def extra_smooth():
    """Cover all prime powers up to 2^98 with prime at most H."""
    e = gmpy2.mpz(1)
    for j in range(1, 99):
        cutoff = min(H, int(gmpy2.iroot(2**98, j)[0]))
        e *= gmpy2.primorial(cutoff)
    return strip(e)


def from_multiple(n, multiple, root=2, draw=randbelow, remaining=None):
    require(multiple > 0, 'positive multiple')
    m = extra_smooth()*gmpy2.mpz(strip(multiple))**3
    return recover(n, m, root=root, draw=draw, remaining=remaining)


def show_blocks(blocks):
    for b in sorted(blocks):
        ps = powers([b])
        if ps is not None:
            print('Verified primes', ps)
        else:
            print('Unresolved block', b)


def try_multiple(multiple):
    blocks = []
    factors = from_multiple(C, multiple, remaining=blocks)
    if factors is None:
        show_blocks(blocks)
    else:
        require(prod(factors) == C and all(map(prime, factors)), 'verified factors')
        print('Complete cofactor factorization', factors)


def hint_control():
    q, r = 274877907761, 40002463
    ps = [1+STEP*q**2, 1+STEP*r**3]
    require(all(map(prime, [q, r, *ps])) and q > 2**BITS and H < r, 'hint primes')
    roots = [next(pow(a, (p-1)//N, p) for a in range(2, 100)
                  if pow(a, (p-1)//N, p) != 1) for p in ps]
    root = crt(ps, roots)
    rng = Random(1229)
    answer = from_multiple(prod(ps), q*r*2**81*N, root, rng.randrange)
    require(answer == sorted(ps), 'multiple with square and cube')
    print('Recovered both planted primes from a padded multiple')


def controls():
    require(STEP == 2*N == 2458 and prime(N) and C*KNOWN == GROUP == 2**N-1,
            'field constants')
    require(U == 914514523901146386 and P == 617891642295196347598449904975872,
            'large-prime cutoff')
    require(J**13 > C and P**2*J**10 > C and (P**2)**1000 > 2**217858, 'sizes')
    require(66*2**128 < N**DRAWS and N**92 > C, 'independence and depth')
    require(U*2**BITS < 2**98 < H**4 and H**3 < 2**(2*BITS), 'prime counts')
    require((STEP*H**3)**5*J**7 > C, 'four possible exceptions')
    require(C**11 < (STEP**11*2**741)**12 and (1 << (3*BITS)) > 2**98,
            'product and deletion bounds')
    # Check every possible multiplier at smaller scales.
    for bits in range(3, 14):
        e = smooth(bits)
        require(e % N != 0, 'stripped exponent')
        for t in range(1, 2**bits+1):
            v = strip(t)
            u = v//gcd(v, e)
            require(u == 1 or (prime(u) and u**2 > 2**bits), 'residual prime')
    require(smooth(BITS) % N != 0, 'full smooth exponent')
    # Independent comparison with exact first odd returns, including non-hits.
    rng = Random(1229)
    for bits in range(3, 12):
        for _ in range(5):
            ps = [17, 43, 59, 101, 109, 227]
            pp = [p**rng.randint(1, 4) for p in ps]
            n = prod(pp)
            z = rng.randrange(2, n)
            while gcd(z, n) != 1:
                z += 1
            expect = {}
            for p, b in zip(ps, pp):
                t = next((i for i in range(1, 1 << bits, 2) if pow(z, i, p) == 1), None)
                expect[t] = expect.get(t, 1)*b
            require(split_orders(n, z, bits) == expect, 'odd search')
    planted(10)
    # Unhelpful draws must leave a composite unresolved.
    p, q = PRIMES[:2]
    leftover = []
    require(recover(p*q, 1, bits=10, draw=lambda _: 1, remaining=leftover) is None
            and leftover == [p*q], 'inconclusive draws')
    require(recover(p**3, 1) == [p]*3 and recover(1, 1) == [], 'boundary groups')
    x, f = field([27, 50, 77])
    part = x.pow_mod(C, f)
    m = STEP*signed_orders()
    require(part.pow_mod(pow(3, m, GROUP), f) == part and
            exact_order(part, f, list(PRIMES)) == KNOWN, 'known field projection')
    require(x.pow_mod(pow(3, m, GROUP), f) != x, 'false return')
    print('Bounds, direct searches and degree-1229 field projection verified')


def test(m, taps):
    require(m > 0, 'positive return time')
    exponent = pow(3, m, GROUP)
    g = gcd(C, exponent-1)
    print('Covered divisor', g)
    if taps:
        x, f = field(taps)
        if x.pow_mod(exponent, f) != x:
            print('Not a cubing return for these taps')
            return
        if g < C:
            print('Nonprimitive by the proper divisor test')
    blocks = []
    factors = recover(g, m, remaining=blocks)
    if factors is None:
        show_blocks(blocks)
        return
    require(prod(factors) == g and all(map(prime, factors)), 'verified factors')
    print('Covered primes with multiplicity', factors)
    if taps:
        order = exact_order(x, f, list(PRIMES)+factors)
        print('Exact order', order, 'primitive', order == GROUP)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--time', type=int)
    mode.add_argument('--hint', type=int, help='candidate multiple for the fourteen-prime test')
    parser.add_argument('--taps', type=int, nargs=3)
    parser.add_argument('--large', action='store_true')
    args = parser.parse_args()
    if args.taps and args.time is None:
        parser.error('--taps requires --time')
    controls()
    if args.large:
        planted(BITS)
        hint_control()
    if args.hint is not None:
        try_multiple(args.hint)
    if args.time is not None:
        test(args.time, args.taps)
