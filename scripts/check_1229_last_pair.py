"""Reduce a degree-1229 cubing return to a single pair when Omega(C) >= 11.

--time is the raw positive return time. --hint takes a positive multiple
of the optional auxiliary prime. --factor allows general integer
factorization of the last pair. --large exercises a full-size search block.
"""
import argparse
from math import gcd, prod
from random import Random
from secrets import randbelow

import gmpy2
from flint import fmpz, fmpz_mod_poly_ctx

from check_1229_arbitrary_return import (
    BITS, DRAWS, GROUP, N, PRIMES, combine, crt, exact_order, field,
    labels, powers, prime, recover, require, saturate,
    smooth, strip,
)
from check_1229_bridge import C, J, STEP, U

PAIR = C//J**9
TRIPLE = C//J**8
LIMIT = 50
SIDE = 21


def bounds():
    require((BITS, N, DRAWS) == (38, 1229, 14), 'earlier search')
    require((STEP*U*2**BITS)**3 > PAIR, 'early pair')
    require(PAIR.bit_length() == 290 and TRIPLE.bit_length() == 362, 'caps')
    for k, bits in [(4, BITS), (3, LIMIT), (2, 74)]:
        largest = int(gmpy2.iroot(C//J**(11-k), k)[0])//(STEP*U)
        require(largest < 2**bits, 'local multiplier')
        print('Rank from largest', k, 'bound', largest)
    require(3*25 > 74 and 69*2**128 < N**DRAWS, 'hint and probability')
    require(prod(q-1 for q in (2, 3, 5, 7, 11, 13, 17, 19)) == 1658880, 'width')
    require(WHEEL == 2*3*5*7*11*13*17*19 and BOUND//WHEEL//(1 << SIDE)+1 == 44
            and BOUND == int(gmpy2.iroot(TRIPLE, 3)[0])//(STEP*U)
            and 2**37 < BOUND < 2**LIMIT, 'chunk count')


WHEEL = 9699690
BOUND = 888350078432015


def chunks(n, z, bits, side, *, wheel=None, top=None):
    """Odd return scan omitting nonunits of a wheel removed by smooth(bits)."""
    wheel = wheel or (WHEEL if bits == LIMIT else 2*3*5)
    top = top or (BOUND if bits == LIMIT else 2**bits-1)
    height = 1 << side
    choices = [i for i in range(1, wheel, 2) if gcd(i, wheel) == 1]
    width = len(choices)
    ctx = fmpz_mod_poly_ctx(n)
    values, jumps = [], {}
    power, old = 1, 0
    for r in choices:
        gap = r-old
        if gap not in jumps:
            jumps[gap] = pow(z, gap, n)
        power = power*jumps[gap] % n
        values.append(power)
        old = r

    def block(lo, hi):
        if hi == lo+1:
            return ctx([1, -values[lo]])
        mid = (lo+hi)//2
        return block(lo, mid)*block(mid, hi)

    f = block(0, width)
    step = pow(z, wheel, n)
    inverse = pow(step, -1, n)
    left = []
    factor = ratio = 1
    for i in range(width+1):
        left.append(factor*int(f[i]) % n)
        factor = factor*ratio % n
        ratio = ratio*inverse % n
    a = ctx(left[::-1])
    del f, left

    rest, groups = n, {}
    for start in range(0, top//wheel+1, height):
        count = min(height, top//wheel+1-start)
        term, ratio = pow(step, start*(start-1)//2, n), pow(step, start, n)
        right = []
        for _ in range(width+count):
            right.append(term)
            term = term*ratio % n
            ratio = ratio*step % n
        rows = a*ctx(right)
        del right
        for j in range(count):
            if gcd(rest, int(rows[width+j])) == 1:
                continue
            first = pow(step, start+j, rest)
            for r, value in zip(choices, values, strict=True):
                t = (start+j)*wheel+r
                if t > top:
                    break
                v = first*value % rest
                if gcd(rest, v-1) > 1:
                    part = saturate(rest, v-1)
                    groups[t] = part
                    rest //= part
                    if rest == 1:
                        return groups
        del rows
    groups[None] = rest
    return groups


def supplement(bits):
    """Top up powers on the smooth primes through the 74-bit bound."""
    result = gmpy2.mpz(1)
    for k in range(2, 75):
        lo = min(2**(bits//2), int(gmpy2.iroot(2**bits, k)[0]))
        hi = min(2**(bits//2), int(gmpy2.iroot(2**74, k)[0]))
        if hi > lo:
            result *= gmpy2.primorial(hi)//gmpy2.primorial(lo)
    return strip(int(result))


def second(n, m, hint, root=2, draw=randbelow, bits=LIMIT, side=SIDE, *, wheel=None, top=None):
    depth = 1
    while N**depth <= n:
        depth += 1
    exponent = gmpy2.mpz(strip(2*m*(hint or 1)**2))*smooth(bits)
    if hint is not None:
        exponent *= supplement(bits)
    values = []
    for _ in range(DRAWS):
        a = draw(n)
        while gcd(a, n) != 1:
            a = draw(n)
        values.append(int(gmpy2.powmod(a, exponent, n)))
    quiet, active, z = combine(n, [pow(a, N**depth, n) for a in values])
    groups = chunks(active, z, bits, side, wheel=wheel, top=top) if active > 1 else {}
    if quiet > 1:
        groups[1] = quiet
    blocks = []
    for t, part in groups.items():
        if t is None:
            blocks.append(part)
        else:
            blocks.extend(labels(part, root, values, t, depth))
    require(prod(blocks) == n, 'second partition')
    return blocks


def separate(n, m, hint=None, root=2, draw=randbelow, bits=LIMIT, side=SIDE,
             first_bits=BITS, cap=PAIR):
    require(m > 0 and (hint is None or hint > 0), 'positive inputs')
    if n == 1:
        return [], 1
    blocks = []
    result = recover(n, m, root=root, draw=draw, bits=first_bits, remaining=blocks)
    if result is not None:
        return result, 1
    fixed, pending = [], 1
    for part in blocks:
        factors = powers([part])
        if factors:
            fixed.extend(factors)
        else:
            pending *= part
    if pending > TRIPLE:
        return None, pending
    if pending > cap or hint is not None:
        blocks = second(pending, m, hint, root, draw, bits, side)
        pending = 1
        for part in blocks:
            factors = powers([part])
            if factors:
                fixed.extend(factors)
            else:
                pending *= part
    require(prod(fixed)*pending == n, 'covered product')
    return sorted(fixed), pending


def finish(n):
    factors = [int(p) for p, e in fmpz(n).factor() for _ in range(e)]
    require(prod(factors) == n and all(map(prime, factors)), 'final factorization')
    return sorted(factors)


def test(args):
    m = args.time
    require(m > 0, 'time')
    exponent = pow(3, m, GROUP)
    g = gcd(C, exponent-1)
    if args.taps:
        x, f = field(args.taps)
        require(x.pow_mod(exponent, f) == x, 'not a return')
        if g < C:
            print('Nonprimitive by proper divisor')
    fixed, rest = separate(g, m, args.hint)
    print('Resolved primes', fixed, 'remainder', rest)
    if fixed is None or rest > PAIR or (rest > 1 and not args.factor):
        return
    factors = fixed + finish(rest)
    require(prod(factors) == g and all(map(prime, factors)), 'product')
    print('Covered factors', sorted(factors))
    if args.taps:
        order = exact_order(x, f, list(PRIMES)+factors)
        print('Order', order, 'primitive', order == GROUP)


def plant(orders, start):
    qs, ps = [], []
    q = start
    for t in orders:
        while True:
            q = int(gmpy2.next_prime(q))
            p = 1+STEP*t*q
            if prime(p):
                qs.append(q)
                ps.append(p)
                break

    def element(p, order):
        return next(pow(i, (p-1)//order, p) for i in range(2, p)
                    if pow(i, (p-1)//order, p) != 1)
    root = crt(ps, [element(p, N) for p in ps])
    z = crt(ps, [element(p, t) for p, t in zip(ps, orders)])
    return ps, prod(qs), root, z


def large():
    t = next(i for i in range(WHEEL*(1 << SIDE)-1, 1, -2) if prime(i))
    require(t == 20341724282857 and WHEEL*(1 << SIDE)-t < WHEEL, "last row")
    ps, _, _, z = plant([t, t, t], 2**65)
    n = prod(ps)
    print('Testing last row at', t, 'with', n.bit_length(), 'bits', flush=True)
    groups = chunks(n, z, LIMIT, SIDE)
    require(n.bit_length() == 362 and groups == {t: n}, 'large block')
    print('Full-size block verified', groups, flush=True)


def controls():
    extra = supplement(LIMIT)
    require(extra % N != 0 and extra % 2**24 == 0 and extra % 3**15 == 0,
            'extended powers')
    # The 8-bit pass leaves three primes. Only one is inside the 12-bit pass.
    ts = [251, 4001, 4127, 4211]
    require(all(map(prime, ts)), 'test orders')
    ps, m, root, z = plant(ts, U)
    n = prod(ps)
    require(chunks(n, z, 12, 3) == {251: ps[0], 4001: ps[1], None: ps[2]*ps[3]},
            'several blocks')
    rng = Random(1229)
    def run(hint):
        return separate(n, m, hint, root, rng.randrange, 12, 3, 8, 1)
    require(run(None) == (sorted(ps[:2]), prod(ps[2:])), 'pair remains')
    require(run(4127*7*N) == (sorted(ps), 1), 'multiple of hint')
    require(run(7) == (sorted(ps[:2]), prod(ps[2:])), 'wrong hint')
    # Shared hits in the last block. The label tests must separate the primes.
    ps, m, root, z = plant([4001]*3, U)
    n = prod(ps)*ps[0]
    require(chunks(n, z, 12, 3) == {4001: n}, 'shared late hit with lifting')
    require(run(None) == (sorted(ps+[ps[0]]), 1), 'shared signatures')
    # An auxiliary multiple must retain all the small-prime powers too.
    ps, m, root, _ = plant([2**20, 4001, 4211], U)
    n = prod(ps)
    require(run(4211) == (sorted(ps), 1), 'extra small powers')
    require(finish(1) == [] and finish(17**2*29) == [17, 17, 29], 'final step')
    print('Planted pairs, shared hits, repeats and auxiliary inputs verified')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--time', type=int)
    parser.add_argument('--hint', type=int)
    parser.add_argument('--taps', type=int, nargs=3)
    parser.add_argument('--factor', action='store_true')
    parser.add_argument('--large', action='store_true')
    args = parser.parse_args()
    if args.time is None and (args.hint is not None or args.taps or args.factor):
        parser.error('--hint, --taps and --factor require --time')
    bounds()
    controls()
    if args.large:
        large()
    if args.time is not None:
        test(args)
