"""Audit the short-return test. Optionally test a proposed normalized multiple."""
import argparse
import gzip
import json
from math import factorial, gcd, prod
from pathlib import Path

from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly, nmod_poly

from check_1229_order_358966 import (
    BOUND, C, DATA, END, H, J, KNOWN, QFACTORS, STEP, U, audit, check_full,
    require, run_window, signed_orders, wheel_primes,
)
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import irreducible, modulus

CERT = DATA/'degree-1229-short-return.json.gz'
E = 2690252567617780
R = sorted(QFACTORS)
F = STEP*R[0]*E


def verify(args):
    y = audit(argparse.Namespace(bases=False, replay=False))
    with gzip.open(CERT) as stream:
        rows = json.load(stream)
    require(len(rows) == 3, 'window count')
    end = END
    for i, row in enumerate(rows):
        lo = (1176+500*i)*10**12
        hi = lo+500*10**12
        end = check_full(row, y, lo, hi, end)
        require(max(wheel_primes(row['wheel'])) < H and row['count'] == 20, 'wheel')
        if args.replay:
            require(run_window(args, f'd{i}', lo, hi, y, 2150) == row, 'replay')
    require(end == E and U//E == 339 and U < BOUND**2, 'endpoint')
    require(gcd(pow(y, C-1, C)-1, C) == 1, 'common order')
    A = signed_orders()
    require(A == prod(R)*16*3*5*7*19*227*1987, 'large primes')
    S = STEP*A
    require(KNOWN == prod(PRIMES) and GROUP == KNOWN*C and gcd(KNOWN, C) == 1
            and pow(3, S, KNOWN) == 1, 'known component')
    require(S*E > 2**300 and S*U*E > 2**360, 'period bounds')
    require(KNOWN*F > max(2**394, 46703*2**378), 'root bounds')
    require(J**14 > C and F > J and F**5*J**6 > C and F**3*J**9 > C, 'counts')
    caps = [C//(F**h*J**(11-h)) for h in (2, 3, 4)]
    require(caps == [37751694276411527520616, 1045176507778, 28], 'caps')
    require(16*caps[0] < F and caps[0] < R[0]*R[1] and caps[1] < R[0]
            and caps[1]*R[0] < R[2] and caps[2]*R[0] < R[1], 'recovery')
    print('60 unit products through', end, 'and multiplier bounds verified')
    cap = C//(F**2*J**8)
    require(2*cap < F*2**41 and cap < R[0]*R[1]*2**46
            and C < F**3*J**7*2**114, 'extended recovery')
    return S


def prime(n):
    return bool(fmpz(n).is_prime())


def batch(n, start, step, count):
    """Find a proper gcd in an arithmetic progression via monic products."""
    width = min(1 << 18, 1 << ((count.bit_length()-1)//2))
    ctx = fmpz_mod_poly_ctx(n)

    def block(lo, hi):
        if hi-lo == 1:
            return ctx([(start+lo*step) % n, 1])
        mid = (lo+hi)//2
        return block(lo, mid)*block(mid, hi)

    poly = block(0, width)
    for low in range(0, count, width**2):
        offsets = range(low, min(count, low+width**2), width)
        values = poly.multipoint_evaluate([i*step % n for i in offsets])
        for i, value in zip(offsets, values):
            d = gcd(n, int(value))
            if 1 < d < n:
                return d
            if d == n:
                for k in range(i, i+width):
                    d = gcd(n, start+k*step)
                    if 1 < d < n:
                        return d
    return None


def extended_factor(n, L):
    v = (n-1)//L
    for r in R:
        for other in R:
            if r != other:
                t = v*pow(r, -1, other) % other
                d = batch(n, 1+L*r*t, L*r*other, 2**23)
                if d:
                    return d
    for r in R:
        d = batch(n, 1+L*r, L*r, 2**41)
        if d:
            return d
    return None


def split(n, q, extended=False):
    """Return a proved prime list with multiplicity or None."""
    if n == 1:
        return []
    if prime(n):
        return [n]
    L = STEP*q
    for r in R:
        base = L*r
        if extended and n % base == 1:
            total = n//base % base
            product = n//base**2
            if product:
                poly = fmpz_poly([1, total, product])
                ps = [int(f(base)) for f, e in poly.factor()[1] for _ in range(e)]
                if prod(ps) == n and all(prime(p) for p in ps):
                    return sorted(ps)
        digits = []
        k = n
        while k:
            k, digit = divmod(k, base)
            digits.append(digit)
        if digits[0] != 1 or not 3 <= len(digits) <= 5:
            continue
        _, factors = fmpz_poly(digits).factor()
        ps = [int(f(base)) for f, e in factors for _ in range(e)]
        if prod(ps) == n and all(prime(p) for p in ps):
            return sorted(ps)
    v, rem = divmod(n-1, L)
    require(rem == 0, 'missing common multiplier')
    for r in R:
        for other in R:
            if r == other:
                continue
            t = v*pow(r, -1, other) % other
            p = 1+L*r*t
            if 1 < p < n and n % p == 0 and prime(p):
                rest = split(n//p, q, extended)
                if rest is not None:
                    return sorted([p]+rest)
    if extended:
        d = extended_factor(n, L)
        if d:
            left = split(d, q, True)
            right = split(n//d, q, True)
            if left and right:
                return sorted(left+right)
    return None


def large_prime(s):
    small = factorial(339)
    while (g := gcd(s, small)) > 1:
        s //= g
    require(s > E and prime(s), 'large order prime')
    return s


def exact_order(x, f, factors):
    order = prod(factors)
    require(x.pow_mod(order, f) == 1, 'order multiple')
    for p in set(factors):
        while order % p == 0 and x.pow_mod(order//p, f) == 1:
            order //= p
    require(all(order % p or x.pow_mod(order//p, f) != 1 for p in set(factors)),
            'minimal order')
    return order


def controls():
    q = 2690252567623259
    a, b = [STEP*q*r for r in R[:2]]
    require(339*q <= U and large_prime(339*q) == q, 'stripping')
    for ps in ([1+a]*3+[1+27*a], [1+a]*2+[1+9*b], [1+(R[1]+29)*a, 1+9*b]):
        require(split(prod(ps), q) == sorted(ps), 'synthetic recovery')
    ps = sorted([1+(R[1]+29)*a, 1+(R[0]+29)*b])
    require(split(prod(ps), q) is None and split(prod(ps), q, True) == ps,
            "mixed factors requiring the extended search")
    ps = [1+36028797018964041*a]*2
    require(split(prod(ps), q) is None and split(prod(ps), q, True) == ps,
            "two factors with a carry in the leading coefficient")
    require(batch(77, 7, 4, 4) in (7, 11), 'whole block gcd')
    require(batch(49, 1, 1, 16) == 7 and batch(77, 1, 1, 4) is None, 'batch')
    require(batch((1+a)**2*(1+27*a), 1+2*a, a, 64) == 1+27*a, 'large batch')
    # X has order 3 modulo X^2+X+1.
    require(exact_order(nmod_poly([0, 1], 2), nmod_poly([1, 1, 1], 2),
                        [2, 3, 3, 5]) == 3, 'order control')
    print('Synthetic prime powers, mixed factors and order stripping verified')


def test(s, taps, S, extended):
    require(1 <= s <= U and 0 < taps[0] < taps[1] < taps[2] < N, 'input')
    f = modulus(N, taps)
    require(irreducible(f), 'reducible pentanomial')
    x = nmod_poly([0, 1], 2)
    e = pow(3, S*s, GROUP)
    D = gcd(C, e-1)
    returned = x.pow_mod(e, f) == x
    require(returned == (x.pow_mod(KNOWN*D, f) == 1), 'return equivalence')
    print('Return at S*s:', returned, 'gcd:', D)
    if D == 1:
        require(not returned, 'known part only')
        return
    q = large_prime(s)
    require(D < C and (D-1) % (STEP*q) == 0, 'proper split')
    ps = split(D, q, extended)
    if ps is None:
        print('Recovery failed, so Omega(C) <=', 9 if extended else 10)
        return
    require(prod(ps) == D and all(map(prime, ps)), 'factorization')
    print('Recovered factors:', ps)
    if returned:
        print('Exact root order:', exact_order(x, f, list(PRIMES)+ps))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--multiple', type=int, help='test a return at S times this number')
    parser.add_argument('--taps', type=int, nargs=3, default=(27, 50, 77))
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--transcripts', type=Path)
    parser.add_argument('--maxmem', type=int)
    parser.add_argument('--extended', action='store_true',
                        help='allow the larger batch search for ten cofactor primes')
    options = parser.parse_args()
    S = verify(options)
    controls()
    if options.multiple is not None:
        test(options.multiple, options.taps, S, options.extended)
