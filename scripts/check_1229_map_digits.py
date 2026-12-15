"""Deterministic exact orders from a joint time and a partial prime list.

--time M takes a raw signed return for primes through 65536.
--primes takes prime divisors of M above 10^7 and below 2^460.
"""
import argparse
from collections import Counter
from math import comb, gcd, isqrt, prod

from flint import fmpz_poly
from gmpy2 import powmod

from check_1229_arbitrary_return import exact_order, field, prime
from check_1229_ranked import C, GROUP, KNOWN, PRIMES, STEP, U, require
from check_1229_return_digits import saturate
from check_1229_narrow_orders import J


def primes(limit):
    flags = bytearray([1])*(limit+1)
    for p in range(2, limit+1):
        if flags[p]:
            yield p
            for i in range(p*p, limit+1, p):
                flags[i] = 0


def counts(bits, r):
    """Exact counts of coprime pairs with additive costs at most i on both sides."""
    n = 236*r
    bins = Counter((p**r-1).bit_length() for p in primes(2**bits))
    weights = [0]*(n+1)
    for k, num in bins.items():
        for j in range(k, n+1, k):
            weights[j] += num*k
    a, mu = [1], [1]
    for i in range(1, n+1):
        a.append(sum(weights[j]*a[i-j] for j in range(1, i+1))//i)
        mu.append(-sum(weights[j]*mu[i-j] for j in range(1, i+1))//i)
    for i in range(1, n+1):
        a[i] += a[i-1]
    sq = [v*v for v in a]
    return [sum(mu[j]*sq[i-j] for j in range(i+1)) for i in range(n+1)]


BASES = list(primes(2**16))
W = (isqrt(C)-1)//STEP


def bounds():
    require(len(BASES) == 6542 and 2**16 < J and J**13 > C and gcd(C, pow(3, C-1, C)-1) == 1,
            "proper blocks")
    require(1+STEP*U > 2**71 and W < 2**460 and all(C**(s-1) < 10**(7*33*s)*STEP**(s*(s-1))
                                      for s in range(2, 13)),
            "input limits")
    f = counts(16, 8)
    require(f[288] == 87835400326084877617 and f[-1].bit_length() == 346,
            "fraction counts")
    checks = 0
    for i in range(288, 1889):
        h = max(1+STEP*U, f[i]+f[i-8])
        for k in range(2, 12):
            if (1 << i)*(h**(k-1)*J)**4 >= C**4:
                continue
            for j in range(1, k):
                b = comb(k, j)
                require(b*C <= J*h**(k+1) or
                        (i < 1888 and (b**4 << (i+1)*j) <= h**(4*(j+1))),
                        f"digit overflow at {i}, {k}, {j}")
                checks += 1
    print(len(BASES)-1, "odd maps,", checks, "coefficient checks")


def collect(n, exp, bases):
    """All prime powers of n at which the local subgroup order divides exp."""
    if exp % 2:
        return 1  # Include inversion in the subgroup.
    for a in bases:
        if n == 1:
            break
        n = saturate(n, int(powmod(a, exp, n))-1)
    return n


def partition(n, factors, bases):
    full = prod(factors.values())
    block = collect(n, full, bases)
    groups = {1: block} if block > 1 else {}
    for q, power in factors.items():
        new = {}
        for h, part in groups.items():
            k = 1
            while part > 1:
                require(k <= power, "incomplete order partition")
                b = collect(part, (full//power)*k, bases)
                if b > 1:
                    new[h*k] = b
                    part //= b
                k *= q
        groups = new
    require(prod(groups.values()) == block, "partition product")
    return groups, n//block


def digits(n, h):
    if prime(n):
        return [n]
    require(h > 1, "digit base")
    coeffs = []
    top = n
    for k in range(1, 12):
        top, digit = divmod(top, h)
        coeffs.append(digit)
        if not top:
            break
        if k < 2 or coeffs[0] != 1:
            continue
        poly = fmpz_poly(coeffs+[top])
        unit, factors = poly.factor()
        if unit == 1 and all(g.degree() == 1 for g, _ in factors):
            ps = [int(g(h)) for g, e in factors for _ in range(e)]
            if prod(ps) == n and all(map(prime, ps)):
                return ps
    raise ArithmeticError("no verified digit decomposition")


def supplied(time, extra):
    require(time > 0 and all(10**7 < p < 2**460 and prime(p) and time % p == 0
                             for p in extra), "time or prime input")
    factors = {2: 2, 1229: 1229}
    for seq in (primes(10**7), sorted(set(extra))):
        for p in seq:
            if time == 1:
                return factors
            power = 1
            while time % p == 0 and power*p <= W:
                time //= p
                power *= p
            if power > 1:
                factors[p] = factors.get(p, 1)*power
    return factors


def recover(taps, time, extra):
    x, f = field(taps)
    factors = supplied(time, extra)
    g = C
    for a in BASES:
        g = gcd(g, int(powmod(a, STEP*time, g))-1)
        require(g > 1, "empty projection")
    require(x.pow_mod(KNOWN*g, f) == 1, "missing root factor")
    groups, rest = partition(g, factors, BASES)
    require(rest == 1 or prime(rest), "uncovered factors")
    ps = [p for h, block in groups.items() for p in digits(block, h)]
    if rest > 1:
        ps.append(rest)
    require(prod(ps) == g, "wrong multiple")
    return exact_order(x, f, list(PRIMES)+ps)


def controls():
    p, q, r, _ = PRIMES
    x, f = field((27, 50, 77))
    factors = supplied(5*19*12*357444374852926367, [357444374852926367])
    groups, rest = partition(p*p*q*r, factors, BASES[:20])
    require(rest == 1 and groups == {p-1: p*p, q-1: q, r-1: r}, "control groups")
    ps = [z for h, block in groups.items() for z in digits(block, h)]
    w = x.pow_mod(GROUP//(p*q*r), f)
    require(exact_order(w, f, ps) == p*q*r, "field control")
    require(partition(p*q*r, supplied(5*19*12, []), BASES[:20])[1] == r,
            "exceptional factor")
    same, leftover = partition(p*q, {2: 2, 1229: 1229}, [2])
    require(same == {STEP: p*q} and leftover == 1 and sorted(digits(p*q, STEP)) == [p, q],
            "shared local order")
    h = STEP*3000000000000011677
    a, b = h+1, 3*h+1
    require(sorted(digits(a**5*b**6, h)) == [a]*5+[b]*6, "degree eleven")
    print("Field order", p*q*r, "and degree-eleven control passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", type=int)
    parser.add_argument("--primes", type=int, nargs="*", default=[])
    parser.add_argument("--taps", type=int, nargs=3, default=(27, 50, 77))
    args = parser.parse_args()
    bounds()
    controls()
    if args.time is not None:
        print("Verified order", recover(args.taps, args.time, args.primes))
