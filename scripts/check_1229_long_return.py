"""Deterministic degree-1229 order recovery with a partially factored cubing time.

The guarantee assumes at least eleven factors of C with multiplicity.
--time M --primes ... takes distinct prime bases, not prime powers.
"""
import argparse
from functools import lru_cache
from math import gcd, isqrt, prod

import gmpy2

from check_1229_arbitrary_return import GROUP, PRIMES, exact_order, field
from check_1229_arbitrary_return import powers as prime_powers
from check_1229_bridge import C, J, STEP, U
from check_1229_eleven_stripped import D, scan
from check_1229_return_digits import portions, prime, require

BASE = STEP*U
LIMIT = (isqrt(C//J**9)-1)//STEP
TRIAL = 1 << 18


def cap(h):
    return C//J**(11-h)


@lru_cache(maxsize=None)
def blocks(h):
    n = gmpy2.mpz(cap(h))
    top = int(gmpy2.iroot(n, h)[0])//BASE
    cost = gmpy2.mpz(D)**D * 2**(D*(D-1)//2)
    lo = TRIAL
    result = []
    while lo <= top:
        hi = min(top, 17*lo//16)
        scale = gmpy2.mpz(BASE*lo)**D
        m = max(i for i in range(1, D) if n**i <= scale)
        target = (scale**(2*m)-1)//(cost*n**(m*(m+1)))
        x = int(gmpy2.iroot(target, D*(D-1))[0])
        require(x >= 1 and x**(D*(D-1)) <= target < (x+1)**(D*(D-1)), 'radius')
        result.append((lo, hi, m, x))
        lo = hi+1
    return result


def bounds():
    require(D == 24 and (1+STEP*(LIMIT+1))**2*J**9 > C, 'support threshold')
    print('Support through', LIMIT, LIMIT.bit_length(), 'bits')
    require(LIMIT == 14813265026230547727021708762680614615670 and
            LIMIT//2**38 == 53890344229259599986186763135, "prime limits")
    counts = [688, 16717, 24252, 14769, 8993, 4166, 2017, 0, 0, 0]
    sizes = [637, 362, 225, 143, 88, 48, 19, 0, 0, 0]
    for h in range(2, 12):
        data = blocks(h)
        total = sum((hi-lo)//(2*x)+1 for lo, hi, m, x in data)
        require(len(data) == sizes[h-2] and total == counts[h-2], "interval count")
        print(h, len(data), total)


def split(n, base):
    for t in range(1, TRIAL):
        p = 1+base*t
        if p*p > n:
            return None
        if n % p == 0:
            return p
    h = next(i for i in range(2, 12) if n <= cap(i))
    for lo, hi, m, x in blocks(h):
        if (1+base*lo)**h > n:
            break
        p = scan(n, base, m, lo, hi, x)
        if p:
            return p
    return None


def recover(n, powers):
    groups, rest = portions(n, powers)
    result = []
    if rest > 1:
        residual = prime_powers([rest])
        if residual is None:
            return None
        result.extend(residual)
    for d, part in groups.items():
        base = STEP*d
        stack = [part]
        while stack:
            a = stack.pop()
            if prime(a):
                result.append(a)
                continue
            if base <= BASE or gcd(base, a) != 1:
                return None
            p = split(a, base)
            if not p:
                return None
            stack.extend([p, a//p])
    require(prod(result) == n and all(map(prime, result)), 'factorization')
    return sorted(result)


def run(m, primes, taps, grid):
    from check_1229_arbitrary_return import recover as partition
    require(m > 0, 'positive time')
    powers = {}
    for q in primes:
        require(prime(q) and m % q == 0, 'invalid prime of the time')
        w = q
        while m % (q*w) == 0:
            w *= q
        powers[w] = q
    exponent = pow(3, m, GROUP)
    g = gcd(C, exponent-1)
    if taps:
        x, f = field(taps)
        require(x.pow_mod(exponent, f) == x, 'not a return')
        if g != C:
            print('Nonprimitive by the proper divisor test')
    parts = [g]
    if grid:
        parts = []
        answer = partition(g, m, remaining=parts)
        if answer is not None:
            parts = answer
    factors = []
    for n in parts:
        row = recover(n, powers)
        if row is None:
            print('Unresolved block', n)
            return
        factors.extend(row)
    require(prod(factors) == g and all(map(prime, factors)), 'complete product')
    print('Covered factors', sorted(factors))
    if taps:
        order = exact_order(x, f, list(PRIMES)+factors)
        print('Order', order, 'primitive', order == GROUP)


def controls(extended):
    q, r, s = 962327981153534533, 962327981153632369, 962327981153731547
    ps = [1+STEP*d*t for d, t in [(q, 19), (q, 1092), (r, 1), (r, 73), (s, 6)]]
    require(all(map(prime, [q, r, s]+ps)), 'planted primes')
    n = prod(ps)*ps[0]
    powers = {q**2: q, r: r}
    require(recover(n, powers) == sorted(ps+[ps[0]]), 'one omitted prime with a repeat')
    require(recover(ps[4]**2, {}) == [ps[4]]*2, "isolated prime power")
    require(recover(n, {q: q}) is None, 'incomplete list')
    print('Partial list separated five primes including a repeated occurrence')
    if extended:
        for h in range(2, 9):
            lo, hi, m, x = blocks(h)[-1]
            for t in [lo, min(hi, lo+6*x)]:
                p = 1+BASE*t
                a = cap(h)//p
                while gcd(a, BASE) != 1:
                    a -= 1
                factor = scan(p*a, BASE, m, lo, t, x)
                require(factor and (p*a) % factor == 0, 'upper interval')
            print('Upper scale verified for', h, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended', action='store_true')
    parser.add_argument('--time', type=int)
    parser.add_argument('--primes', type=int, nargs='*', default=[])
    parser.add_argument('--grid', action='store_true')
    parser.add_argument('--taps', type=int, nargs=3)
    args = parser.parse_args()
    if args.time is None and (args.primes or args.taps or args.grid):
        parser.error('--primes, --taps and --grid require --time')
    bounds()
    controls(args.extended)
    if args.time is not None:
        run(args.time, args.primes, args.taps, args.grid)
