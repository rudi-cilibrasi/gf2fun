"""Look for a projected return in a progression, then try full recovery.

Run with --large for the 2^40 search. --multiple M tests one exponent.
--progression A D K tests A + D*j for 0 <= j < 2^K.
--divisor G accepts any known proper factor. Recovery uses fresh random
residues. The default self-tests use reproducible synthetic inputs.
"""
import argparse
import json
import random
from math import gcd, lcm, prod
from secrets import randbelow

from flint import fmpz, fmpz_mod_poly_ctx, nmod_poly

from check_1229_common_divisor import ARCHIVE
from check_1229_one_prime import (
    C, GROUP, KNOWN, N, PRIMES, QMAX, R, STEP, U, exact_order, from_prime,
    irreducible, modulus, prime, require, saturate, signed_orders,
)
from check_1229_return_overlap import E

SMALL = lcm(*range(1, 28))


def geometric_rows(n, z, start, width, height):
    """Return unit multiples of products of 1-start*z^i in successive rows."""
    ctx = fmpz_mod_poly_ctx(n)
    # Build the product on one row by doubling, without dividing coefficients.
    f = ctx([1, -1])
    k, step = 1, z
    while k < width:
        power = 1
        shifted = []
        for i in range(k+1):
            shifted.append(int(f[i])*power % n)
            power = power*step % n
        f *= ctx(shifted)
        step = step*step % n
        k *= 2
    require(k == width, 'width must be a power of two')
    # step = z^width. The two quadratic sequences cancel the mixed exponent.
    inverse = pow(step, -1, n)
    factor, ratio = 1, start
    left = []
    for i in range(width+1):
        left.append(int(f[i])*factor % n)
        factor = factor*ratio % n
        ratio = ratio*inverse % n
    a = ctx(left[::-1])
    del left, f
    right = []
    factor = ratio = 1
    for _ in range(width+height):
        right.append(factor)
        factor = factor*ratio % n
        ratio = ratio*step % n
    b = ctx(right)
    del right
    return a*b


def search(n, y, first, stride, bits):
    require(first > 0 and stride > 0 and bits >= 0 and gcd(y, n) == 1, 'progression')
    z, x = pow(y, stride, n), pow(y, first, n)
    if bits < 2:
        for i in range(1 << bits):
            if gcd(x-1, n) > 1:
                return first+stride*i
            x = x*z % n
        return None
    width, height = 1 << (bits//2), 1 << ((bits+1)//2)
    rows = geometric_rows(n, z, x, width, height)
    for j in range(height):
        if gcd(n, int(rows[width+j])) == 1:
            continue
        v = x*pow(z, width*j, n) % n
        for i in range(width):
            if gcd(v-1, n) > 1:
                return first+stride*(width*j+i)
            v = v*z % n
        raise ArithmeticError('false positive row')
    return None


def extract(n, y, blocks):
    """Try each prime-power block as the source of the least prime."""
    for b in blocks:
        if b == n:
            continue
        for e in range(1, 12):
            p = int(fmpz(b).root(e))
            if p**e != b or (p-1) % STEP or not prime(p):
                continue
            q = (p-1)//STEP
            while (small := gcd(q, SMALL)) > 1:
                q //= small
            if U < q <= QMAX and prime(q):
                ps = from_prime(n, y, q)
                if ps is not None and prod(ps) == n and all(map(prime, ps)):
                    return ps
    return None


def recover(n, y, multiple, root=2, draw=randbelow):
    require(multiple > 0 and saturate(n, pow(root, N, n)-1) == n and
            gcd(root-1, n) == 1, 'positive multiple and projection')
    g = saturate(n, pow(y, multiple, n)-1)
    if g == 1:
        return None
    if g < n:
        multiple = (g-1)*(n//g-1)
    exponent = 2*SMALL*multiple
    while exponent % N == 0:
        exponent //= N
    labels = [0, 1]
    for _ in range(1, N):
        labels.append(labels[-1]*root % n)
    blocks = [n]
    for _ in range(13):
        value = pow(draw(n), exponent, n)
        for label in labels:
            h = saturate(n, value-label)
            if h == 1 or h == n:
                continue
            refined = []
            for b in blocks:
                a = gcd(b, h)
                if a != 1:
                    refined.append(a)
                if a != b:
                    refined.append(b//a)
            blocks = refined
        answer = extract(n, y, blocks)
        if answer:
            return answer
    return None


def divisor_multiple(n, d):
    require(1 < d < n and n % d == 0, 'proper divisor')
    return (d-1)*(n//d-1)


def bits_progression(high, low):
    """Use the 19 leading or 19 trailing unknown bits of the odd 60-bit word."""
    if high is not None:
        require(0 <= high < 2**19, '19 high bits')
        return 1+(high << 41), 2, 40
    require(0 <= low < 2**19, 'bits 1 through 19')
    return 1+2*low, 2**20, 40


def controls():
    require(N == 1229 and STEP == 2*N and prime(N) and pow(2, N, C) == 1, 'projection')
    require(C < STEP*R[0]*E*(28*STEP*U)**11, 'smallest multiplier')
    require(11*2**128 < N**13 and KNOWN < 2**349, 'error and known order')
    rng = random.Random(1229)
    for n, y in [(35, 2), (49, 3), (81*17, 5), (101*103, 7)]:
        for k in range(11):
            for d in [1, 12, 100, 2**145+1]:
                a = rng.randrange(1, 2**150)
                hit = next((a+d*i for i in range(1 << k)
                            if gcd(pow(y, a+d*i, n)-1, n) > 1), None)
                require(search(n, y, a, d, k) == hit, 'direct comparison')
    q = 914514523901155409
    r = E+1
    while not (prime(r) and prime(1+STEP*R[0]*r)):
        r += 1
    require(E < r < U < 2**60, 'bit range')
    for high, low in [(r >> 41, None), (None, (r >> 1) % 2**19)]:
        first, stride, bits = bits_progression(high, low)
        require(0 <= r-first < stride*2**bits and (r-first) % stride == 0,
                'progression contains planted prime')
    a, b, h = 1+3*STEP*q, 1+5*STEP*q, 1+STEP*R[0]*r
    require(all(map(prime, [q, r, a, b, h])), 'planted primes')
    # The synthetic primes need not divide 2^1229-1. Supply a primitive
    # 1229th root at each prime by the Chinese remainder theorem.
    def planted(p, order):
        return next(pow(i, (p-1)//order, p) for i in range(2, 200)
                    if pow(i, (p-1)//order, p) != 1)

    ps = [a]*6+[b]*5+[h]
    n = prod(ps)
    def crt(orders):
        rad = a*b*h
        return sum(planted(p, order)*(rad//p)*pow(rad//p, -1, p)
                   for p, order in zip((a, b, h), orders)) % rad
    y, root = crt((q, q, r)), crt((N, N, N))
    require(search(n, y, r-4095*17, 17, 12) == r, 'last entry')
    require(search(n, y, q-8191, 1, 14) == q, 'interior entry')
    for m in [r, q, q*r*N**3, divisor_multiple(n, a**3*h), divisor_multiple(n, h)]:
        require(recover(n, y, m, root, rng.randrange) == ps, 'planted factorization')
    require(recover(n, y, 1, root, rng.randrange) is None, 'absent')
    require(recover(n, y, q*r, root, lambda _: 1) is None, 'unlucky draws')
    print('Direct searches, planted returns, repeats and inconclusive draws checked')


def run(args):
    controls()
    y = pow(int(json.loads(ARCHIVE.read_text())['windows']['linear']['base']), signed_orders(), C)
    if args.large:
        require(search(C, y, U+1, 1, 40) is None, 'unexpected hit')
        print('Excluded', U+1, 'through', U+2**40)
    m = args.multiple
    if args.high is not None or args.low is not None:
        args.progression = bits_progression(args.high, args.low)
    if args.progression:
        m = search(C, y, *args.progression)
        if m is None:
            print('No projected return in the progression')
            return
        print('First projected return at', m)
    if args.divisor is not None:
        m = divisor_multiple(C, args.divisor)
    if m is None:
        return
    require(m > 0, 'positive input')
    g = gcd(C, pow(y, m, C)-1)
    if g == 1:
        print('No local projected return at this multiple')
        return
    if g < C:
        print('Verified proper divisor', g)
    factors = recover(C, y, m)
    if factors is None:
        print('Inconclusive')
        return
    print('Verified factors', factors)
    if args.taps:
        require(0 < args.taps[0] < args.taps[1] < args.taps[2] < N, 'taps')
        f = modulus(N, args.taps)
        require(irreducible(f), 'reducible polynomial')
        order = exact_order(nmod_poly([0, 1], 2), f, list(PRIMES)+factors)
        print('Exact order', order, 'primitive', order == GROUP)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--multiple', type=int)
    mode.add_argument('--progression', type=int, nargs=3, metavar=('A', 'D', 'K'))
    mode.add_argument('--divisor', type=int)
    mode.add_argument('--high', type=int, help='bits 41 through 59 of r as an integer')
    mode.add_argument('--low', type=int, help='bits 1 through 19 of r as an integer')
    parser.add_argument('--large', action='store_true')
    parser.add_argument('--taps', nargs=3, type=int)
    run(parser.parse_args())
