"""Isolate factors through 2^109 given a degree-1229 cubing return.

Run with python-flint and gmpy2. The default checks arithmetic and small
controls. Use --large for a full-width control over a planted composite.
Use --return-time T for a proposed return on the selected survivor.
"""
import argparse
from math import gcd, isqrt, lcm, prod
import secrets

import gmpy2 as g
from flint import nmod_poly

from check_1229_order_358801 import C, END, J, STEP, U, require, signed_orders
from check_1229_return_split import classify, strip
from check_degree_1229 import GROUP, KNOWN, N, PRIMES, check_known_order
from check_factor_base import irreducible, modulus

LIMIT = isqrt(C//(J+1)**10)
CAP = (LIMIT-1)//STEP//(U+1)
WIDTH = isqrt(CAP-1)+1
BINARY, ODD = 49, 5
ROUNDS = 12


def saturated(x, n):
    """Take every power in n of each prime dividing x."""
    d = gcd(x, n)
    while d not in (1, n):
        more = gcd(d*d, n)
        if d == more:
            break
        d = more
    return d


def powers(x, n, count):
    x, n = g.mpz(x), g.mpz(n)
    y = g.mpz(1)
    for _ in range(count):
        yield y
        y = y*x % n


def chirp(x, n, count):
    """x^(i choose 2), starting at i = 0."""
    y = g.mpz(1)
    for v in powers(x, n, count):
        yield y
        y = y*v % n


def coefficients(z, n, b):
    # F(X) = product_{0 <= i < b} (X-z^i). The small-order scan
    # guarantees invertibility of every denominator below.
    n = g.mpz(n)
    zp = list(powers(z, n, b+1))
    pref = [g.mpz(1)]
    for x in zp[1:]:
        pref.append(pref[-1]*(1-x) % n)
    inverse = g.invert(pref[-1], n)
    for j in range(b, 0, -1):
        pref[j], inverse = pref[j-1]*inverse % n, inverse*(1-zp[j]) % n
    c = g.mpz(1)
    yield c
    for j in range(1, b+1):
        c = c*zp[j-1]*(zp[b-j+1]-1)*pref[j] % n
        yield c


def packed(values, size):
    buf = bytearray()
    for v in values:
        buf.extend(v.to_bytes(size, 'little'))
    return g.mpz.from_bytes(buf, 'little')


def giant_values(z, n, b):
    """Yield F(w^j) times a unit, j=1,...,b, with w=z^b."""
    n = g.mpz(n)
    w = g.powmod(z, b, n)
    size = ((b+1)*(n-1)**2).bit_length()
    size = (size+7)//8
    inv = list(chirp(g.invert(w, n), n, b+1))
    a = packed((c*inv[b-j] % n for j, c in enumerate(coefficients(z, n, b))), size)
    del inv
    seq = chirp(w, n, 2*b+1)
    next(seq)
    other = packed(seq, size)
    product = a*other
    del a, other
    buf = memoryview(product.to_bytes(3*b*size, 'little'))
    del product
    for k in range(b, 2*b):
        yield g.mpz.from_bytes(buf[k*size:(k+1)*size], 'little') % n


def order_blocks(z, n, b):
    """Group prime powers by ord_p(z) through b^2. Use -1 for p|z and 0 above b^2."""
    d = saturated(z, n)
    if d > 1:
        yield d, -1
        n //= d
    if n == 1:
        return
    seq = powers(z, n, b+1)
    next(seq)
    for j, u in enumerate(seq, 1):
        d = saturated(u-1, n)
        if d > 1:
            yield d, j
            n //= d
            if n == 1:
                return
    for j, u in enumerate(giant_values(z, n, b), 1):
        d = saturated(u, n)
        if d == 1:
            continue
        n //= d
        # Increasing exponents (j-1)b+1,...,jb give the first return.
        base = pow(z, (j-1)*b, d)
        seq = powers(z, d, b+1)
        next(seq)
        for i, x in enumerate(seq, 1):
            f = saturated(x*base-1, d)
            if f > 1:
                yield f, (j-1)*b+i
                d //= f
                if d == 1:
                    break
        require(d == 1, 'giant collision without witness')
        if n == 1:
            return
    yield n, 0


def split_test(pieces, value):
    result = []
    for n in pieces:
        d = saturated(value, n)
        if d > 1:
            result.append(d)
        if d < n:
            result.append(n//d)
    return result


def signatures(v, h, m):
    y = pow(v, h, m)
    pieces = [m]
    x = pow(y, N**ODD, m)
    for _ in range(BINARY):
        pieces = split_test(pieces, x-1)
        x = x*x % m
    x = pow(y, 1 << BINARY, m)
    for _ in range(ODD):
        for i in range(N):
            pieces = split_test(pieces, x-(1 << i))
        x = pow(x, N, m)
    return pieces


def one_round(n, a, exponent, width):
    v = pow(a, exponent, n)
    z = pow(v, (1 << BINARY)*N**ODD, n)
    for m, h in order_blocks(z, n, width):
        if h <= 0 or gcd(h, STEP) != 1:
            yield m
            continue
        yield from signatures(v, h, m)


def partition(n, time, samples, width):
    exponent = strip(time, 1)
    pieces = [n]
    for a in samples:
        groups = list(one_round(n, a, exponent, width))
        require(prod(groups) == n, 'round product')
        pieces = [d for x in pieces for y in groups if (d := gcd(x, y)) > 1]
    require(prod(pieces) == n, 'partition product')
    return sorted(pieces)


def large_control():
    # A prime order at the far end of the grid. Modulo every prime of
    # the actual cofactor, 3 has order above U, outside the grid.
    h = int(g.next_prime(WIDTH*(WIDTH-1)))
    k = 2
    while not g.is_prime(k*h+1):
        k += 2
    from flint import fmpz
    p = k*h+1
    require(fmpz(h).is_prime() and fmpz(p).is_prime() and h <= WIDTH**2, 'control primes')
    u = pow(2, k, p)
    require(u != 1 and pow(u, h, p) == 1 and gcd(p, C) == 1, 'control order')
    z = 3+C*((u-3)*pow(C, -1, p) % p)
    out = list(order_blocks(z, C*p**2, WIDTH))
    require(out == [(p**2, h), (C, 0)], 'full-width control')
    print('Separated the square of', p, 'at order', h, 'in the last giant step.')


def controls():
    require(END*681 <= U < END*682 and U < 10**20, 'smooth multiplier')
    require(LIMIT == 1013771949539741534526281159848143 > 2**109, 'prime cutoff')
    require(CAP == 514637208589 and WIDTH == 717383 and WIDTH**2 >= CAP, 'grid bound')
    require((LIMIT-1)//STEP//(END+1) < min(2**BINARY, N**ODD), 'valuation bounds')
    require((LIMIT+1)**2*(J+1)**10 > C and (J+1)**14 > C, 'multiplicities')
    require(78*2**128 < STEP**ROUNDS and J > STEP, 'failure bound')
    require((7*STEP*U)**2*(J+1)**11 > C and signed_orders() % 15 == 0, 'short test')
    # Include collisions exactly at square endpoints, zero divisors, and
    # several prime powers split at different offsets in the same block.
    tests = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)
    m = prod(p**(1+i % 3) for i, p in enumerate(tests))
    for z in (0, 1, 2, 3, 5, 7, 23, 105, 127, m-1):
        for b in (1, 2, 3, 4, 5, 7, 8):
            out = list(order_blocks(z, m, b))
            require(prod(x for x, _ in out) == m, 'small grid product')
            for p in tests:
                direct = -1 if z % p == 0 else next(
                    (j for j in range(1, b*b+1) if pow(z, j, p) == 1), 0)
                require([h for x, h in out if x % p == 0] == [direct], 'order discrepancy')
    time = lcm(*(p-1 for p in PRIMES))
    require(partition(GROUP, time, [3, 5], 12) == [*PRIMES, C], 'group control')
    planted = KNOWN*PRIMES[0]**2
    require(partition(planted, time, [1], 1) == [planted], 'constant control')
    require(partition(planted, time, [3, 5], 1) ==
            sorted([PRIMES[0]**3, *PRIMES[1:]]), 'repeated prime')
    print('Arithmetic, 70 direct grids and planted return controls passed.')


def recover(time, taps, short, partitioner=partition, width=WIDTH):
    require(time > 0 and len(taps) == 3 and 0 < taps[0] < taps[1] < taps[2] < N,
            'invalid time or support')
    f = modulus(N, taps)
    require(irreducible(f), 'reducible input')
    check_known_order(f)
    x = nmod_poly([0, 1], 2)
    e = pow(3, time, GROUP)
    require(x.pow_mod(e, f) == x, 'not a return for this root')
    factor = gcd(e-1, C)
    require(factor > 1, 'missing cofactor projection')
    if factor < C:
        print('Nonprimitive. Proper divisor', factor)
        return
    samples = [secrets.randbelow(C) for _ in range(ROUNDS)]
    print('Residues', samples, flush=True)
    blocks = partitioner(C, time, samples, 1 if short else width)
    primes, rest = classify(blocks)
    print('Proved primes', primes, 'remaining composite blocks', rest)
    for p in sorted(set(primes)):
        if x.pow_mod(GROUP//p, f) == 1:
            print('Nonprimitive. Failed prime test', p)
            return
    print('Inconclusive. Composite remainder.' if rest else 'Primitive by complete prime tests.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--large', action='store_true')
    parser.add_argument('--short', action='store_true', help='width one for the thirteen-factor case')
    parser.add_argument('--return-time', type=int)
    parser.add_argument('--taps', type=int, nargs=3, default=(27, 50, 77))
    args = parser.parse_args()
    controls()
    if args.large:
        large_control()
    if args.return_time is not None:
        recover(args.return_time, args.taps, args.short)
