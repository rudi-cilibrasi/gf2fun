"""Split C given a short common multiple of the orders of w modulo its primes."""
import argparse
from math import gcd, prod

from flint import fmpz, fmpz_poly

from check_1229_short_return import R

from check_1229_joint_orders import B, P, Q, T, Y
from check_1229_removed_orders import C, H, L, STEP, U, read, require, signed_orders

D = P**4


def bounds():
    require(T == B**3 and T < L**2 < D and D < min(L*B**2, L**3), 'prime case')
    require(D < min(B**2*H**2, H**5, H*Q**3, H**2*Y**2), 'composite case')
    require(D//T == 29 and D.bit_length() == 111, 'residual size')
    A = signed_orders()
    S = STEP*A
    require(A == prod(R)*16*3*5*7*19*227*1987, 'known period')
    require(D//L**2 == 3 and 3*D < U*L and len(R) == 3 and R[0] < L and R[1]*L > D, 'single orders')
    for floor, count, bits in [(STEP*B**2, 11, 48), (STEP*min(R)*L, 8, 60)]:
        require(C < floor**count*2**bits and 2**(bits+count) < floor, 'digits')
    require((S*L**2)**1000 > 2**357348 and (S*D)**1000 > 2**359108, 'periods')


def full_part(n, value):
    block = gcd(n, value)
    while gcd(block, n//block) > 1:
        block = gcd(n, block*block)
    return block


def decode(n, base):
    digits = []
    k = n
    while k:
        k, digit = divmod(k, base)
        digits.append(digit)
    if digits[0] != 1:
        return None
    factors = [int(f(base)) for f, e in fmpz_poly(digits).factor()[1] for _ in range(e)]
    if prod(factors) == n and all(fmpz(p).is_prime() for p in factors):
        return sorted(factors)
    return None


def refine(n, base, exponent, primes, generator=3):
    for r in primes:
        time = exponent
        while time % r == 0:
            time //= r
        absent = full_part(n, pow(generator, time, n)-1)
        if absent != n:
            yield n//absent, base*r
        n = absent
        if n == 1:
            break
    if n > 1:
        yield n, base


def recover(groups, exponent):
    result = []
    for order, block in groups.items():
        base = STEP*order
        parts = (refine(block, base, exponent, R) if fmpz(order).is_prime()
                 else [(block, base)])
        for n, radix in parts:
            factors = decode(n, radix)
            if factors is None:
                return None
            result.extend(factors)
    require(prod(result) == C, 'reconstruction')
    return sorted(result)


def split(n, w, multiple, cutoff=H):
    """Input must cover every local order, which must be cutoff-rough."""
    require(0 < multiple <= D and gcd(w, n) == 1, 'range')
    primes = [int(p) for p, _ in fmpz(multiple).factor() if p > cutoff]
    require(len(primes) in (2, 3) and all(fmpz(p).is_prime() for p in primes),
            'expected two or three distinct large primes')
    m = prod(primes)
    require(multiple % m == 0 and multiple//m <= 29, 'padding')
    rest, groups = n, {}
    for p in primes:
        block = full_part(n, pow(w, m//p, n)-1)
        require(block > 1 and rest % block == 0, 'missing or overlapping class')
        groups[m//p] = block
        rest //= block
    if rest > 1:
        groups[m] = rest
    require(prod(groups.values()) == n and
            all(gcd(a, n//a) == 1 for a in groups.values()), 'partition')
    return groups


def controls():
    # Use exact prime orders 3 and 5 or pair products of 3, 5, 7.
    for m, cases in [(15, [(3, 7), (5, 11), (15, 31)]),
                     (105, [(15, 31), (21, 43), (35, 71), (105, 211)])]:
        for length in [len(cases)-1, len(cases)]:
            groups = {d: p for d, p in cases[:length]}
            d, p = cases[0]
            groups[d] *= p**3
            n = prod(groups.values())
            w = 0
            for order, q in cases[:length]:
                u = next(
                    i for i in range(2, q) if all(pow(i, (q-1)//int(t), q) != 1
                                                  for t, _ in fmpz(q-1).factor()))
                a = pow(u, (q-1)//order, q)
                if q == p and pow(a, order, p*p) == 1:
                    a += p
                k = n//groups[order]
                w += a*k*pow(k, -1, groups[order])
            require(gcd(pow(w, d, n)-1, p**4) == p, 'lifting example')
            require(split(n, w, 8*m, 2) == groups, 'planted classes')
    # Separate two known order divisors with a repeated prime.
    require(list(refine(7**3*11, 2, 30, [3, 5])) == [(7**3, 6), (11, 10)], 'refine')
    for count in (8, 11):
        radix = 2**90
        ts = [i for i in range(1, 1000) if fmpz(radix*i+1).is_prime()]
        ps = [radix*i+1 for i in (ts*count)[:count]]
        require(len(set(ps)) > 1 and decode(prod(ps), radix) == sorted(ps), 'digits')
    print('Planted partitions, refinement and digit recovery verified')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--multiple', type=int)
    parser.add_argument('--normalized', type=int, help='m with 3^(Sm) = 1 modulo C')
    args = parser.parse_args()
    bounds()
    controls()
    if args.normalized is not None:
        exponent = STEP*signed_orders()*args.normalized
        require(0 < args.normalized <= D and pow(3, exponent, C) == 1, 'return')
        w = int(read('removed-orders')['d38']['base'])
        print('Prime list or None', recover(split(C, w, args.normalized), exponent))
    if args.multiple is not None:
        w = int(read('removed-orders')['d38']['base'])
        for order, block in split(C, w, args.multiple).items():
            print('Candidate order', order, 'verified divisor', block)
