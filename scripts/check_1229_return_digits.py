"""Deterministic recovery for a normalized cubing multiple and a partial prime list."""
import argparse
import gzip
import json
from itertools import combinations_with_replacement
from math import comb, gcd, isqrt, prod
from pathlib import Path

from flint import fmpz_poly, nmod_poly

from check_1229_order_358966 import BOUND, DATA, QFACTORS, check_full, run_window, wheel_primes
from check_1229_semismooth import prime_interval
from check_1229_short_return import (
    C, E as PREVIOUS, GROUP, H, J, KNOWN, N, PRIMES, STEP, U, audit, exact_order,
    irreducible, modulus, prime, require, signed_orders,
)

CERT = DATA/'degree-1229-return-digits.json.gz'
E = 4204252445508280
P = isqrt(C//J**10)
LIMIT = (P-1)//STEP
TRIALS = 13024


def verify(args):
    y = audit(argparse.Namespace(bases=False, replay=False))
    with gzip.open(CERT) as stream:
        rows = json.load(stream)
    require(len(rows) == 3, 'window count')
    end = PREVIOUS
    for i, row in enumerate(rows):
        lo = (2690+500*i)*10**12
        hi = lo+500*10**12
        end = check_full(row, y, lo, hi, end)
        require(max(wheel_primes(row['wheel'])) < H and row['count'] == 20, 'wheel')
        if args.replay:
            require(run_window(args, f'd{i}', lo, hi, y, 2150) == row, 'replay')
    A = signed_orders()
    require(end == E and U//E == 217 and U < BOUND**2, 'order bound')
    require((STEP*A*U*E)**1000 > 2**360669, 'two-prime period')
    require(J**14 > C and (P+1)**2*J**10 > C, 'second largest')
    require(LIMIT == 232443507963585673514341686381 < 2**98, 'prime list')
    base = STEP*U
    for h in range(2, 14):
        cap = C//(J**max(0, 12-h)*base**h)
        if (TRIALS+1)**h <= cap:
            require(cap < base**2, "leading digit")
            require(h <= 5, 'too many remaining factors')
            for j in range(1, h+1):
                require(comb(h, j)*cap < base*(TRIALS+1)**j, 'digit carry')
    require(E*H > BOUND**2 and H**5 > LIMIT, 'large divisors')
    floors = [0, J, STEP*BOUND**2, STEP*H**3, STEP*H**4]
    for m in (12, 13):
        best = max(sum(v) for v in combinations_with_replacement(range(1, 5), m-1)
                   if prod(floors[i] for i in v)*floors[max(v)] < C)
        require(best == (25 if m == 12 else 12), 'list length')
    print('60 unit products through', end, 'and digit bounds verified')
    return A


def saturate(n, z):
    """Keep every full prime power of n whose prime divides z."""
    g = gcd(n, z)
    while (larger := gcd(n, g*g)) != g:
        g = larger
    return g


def portions(n, powers, *, multiplier=1):
    """Group by the order of 3^(STEP*multiplier) modulo each covered prime."""
    m = prod(powers)
    covered = saturate(n, pow(3, STEP*multiplier*m, n)-1)
    groups = {1: covered} if covered > 1 else {}
    for power in powers:
        q = powers[power]
        new = {}
        for d, part in groups.items():
            k = 1
            while part > 1:
                g = saturate(part, pow(3, STEP*multiplier*(m//power)*k, part)-1)
                if g > 1:
                    new[d*k] = g
                    part //= g
                k *= q
                require(k <= power*q, 'order partition failed')
        groups = new
    require(prod(groups.values()) == covered, 'partition product')
    return groups, n//covered


def digits(n, base):
    """Keep the leading coefficient intact when it spans several digits."""
    coeffs = []
    while n:
        n, digit = divmod(n, base)
        coeffs.append(digit)
    if not 3 <= len(coeffs) <= 7 or coeffs[0] != 1:
        return None
    for h in range(2, min(5, len(coeffs)-1)+1):
        top = sum(c*base**i for i, c in enumerate(coeffs[h:]))
        f = fmpz_poly(coeffs[:h]+[top])
        _, factors = f.factor()
        if all(g.degree() == 1 for g, _ in factors):
            ps = [int(g(base)) for g, e in factors for _ in range(e)]
            if prod(ps) == int(f(base)) and all(map(prime, ps)):
                return ps
    return None


def recover(n, powers):
    groups, leftover = portions(n, powers)
    result = []
    if leftover > 1:
        if not prime(leftover):
            return None
        result.append(leftover)
    for d, part in groups.items():
        base = STEP*d
        for t in range(1, TRIALS+1):
            p = 1+base*t
            if part % p == 0 and prime(p):
                while part % p == 0:
                    result.append(p)
                    part //= p
            if part == 1:
                break
        if part > 1:
            ps = [part] if prime(part) else digits(part, base)
            if ps is None:
                return None
            result.extend(ps)
    require(prod(result) == n and all(map(prime, result)), 'prime list')
    return sorted(result)


def supplied(m, qs):
    """Map maximal allowed prime powers dividing m to their primes."""
    powers = {}
    for q in qs:
        require(H < q <= LIMIT and prime(q), 'invalid supplied prime')
    for seq in (prime_interval(2, H), qs):
        for q in seq:
            if m == 1:
                return powers
            if m % q == 0:
                power = 1
                while m % q == 0 and power*q <= LIMIT:
                    power *= q
                    m //= q
                powers[power] = q
    return powers


def controls():
    q = 3000000000000011677
    l = 3000000000000002183
    p, r, z = 1+STEP*q, 1+3*STEP*q, 1+2*STEP*l
    n = p**2*r*z
    require(all(map(prime, [q, l, p, r, z])), 'planted primes')
    powers = supplied(4*q*l, [q, l])
    require(portions(n, powers) == ({q: p**2*r, 2*l: z}, 1), 'shared orders')
    expected = sorted([p, p, r, z])
    require(recover(n, powers) == recover(n, {q: q}) == expected, 'recovery')
    require(recover(n, {l: l, 2: 2}) is None, 'incomplete list')
    require(sorted(digits(p**2*r, STEP*q)) == sorted([p, p, r]), 'repeated digit')
    large = 1+137438953522*STEP*q
    require(digits(large**2, STEP*q) == [large]*2, "multi-digit leading term")
    for h in range(2, 6):
        for ts in combinations_with_replacement([13105, 13125, 13153, 13212, 13215], h):
            ps = [1+STEP*q*t for t in ts]
            require(sorted(digits(prod(ps), STEP*q)) == ps, "digit factorization")
    print('Shared orders, repeated factors and incomplete lists checked')


def test(s, taps, primes, A):
    require(s >= 1 and 0 < taps[0] < taps[1] < taps[2] < N, 'input')
    f = modulus(N, taps)
    require(irreducible(f), 'reducible pentanomial')
    x = nmod_poly([0, 1], 2)
    e = pow(3, STEP*A*s, GROUP)
    D = gcd(C, e-1)
    returned = x.pow_mod(e, f) == x
    require(returned == (x.pow_mod(KNOWN*D, f) == 1), 'return')
    print('Return at S*s:', returned, 'gcd:', D)
    if D == 1:
        require(not returned, 'known part only')
        return
    known = {int(q) for q in QFACTORS if q <= LIMIT}
    ps = recover(D, supplied(A*s, known.union(primes)))
    if ps is None:
        print('Inconclusive. Check list coverage and the factor-count hypothesis.')
        return
    print('Prime factors of gcd:', ps)
    if returned:
        order = exact_order(x, f, list(PRIMES)+ps)
        print('Exact root order:', order, 'primitive:', order == GROUP)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.set_defaults(maxmem=None, transcripts=None)
    parser.add_argument('--multiple', type=int)
    parser.add_argument('--taps', nargs=3, type=int, default=(27, 50, 77))
    parser.add_argument('--primes', type=int, nargs='*', default=[])
    args = parser.parse_args()
    A = verify(args)
    controls()
    if args.multiple is not None:
        test(args.multiple, args.taps, args.primes, A)
