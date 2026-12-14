"""Compare the near-maximal order formula against exact orders, without ERH."""
from fractions import Fraction
from math import gcd, isqrt

from check_short_interval_artin import factors, primes_up_to


def binary_order(m, primes):
    order = m
    for p in factors(m, primes):
        order -= order//p
    for p in factors(order, primes):
        while order % p == 0 and pow(2, order//p, m) == 1:
            order //= p
    return order


def eligible_degrees(k, d, x, h):
    # n < 7d/3 + 7h. The short-order classification supplies the gcd test.
    for n in range(max(x, 7*k), min(2*x, (7*d+2)//3+7*h)):
        if gcd(k, n) == 1 or n % k == 0:
            yield n


def check(x, h):
    if x < 260 or 63*h >= 2*x or 7*h*h >= x-7*h:
        raise ValueError('band too wide for the elementary reduction')
    limit = (2*x-1)//7
    primes = primes_up_to(isqrt(2*x))
    exact = {}
    for k in range(1, limit+1, 2):
        d = binary_order(7*k, primes)
        if 3*k-d < 3*h:
            exact[k] = d
    reduced = {}
    scale = 1
    while scale <= limit:
        reduced[scale] = 3*scale
        if scale < h:
            for p in primes_up_to(limit//scale):
                if p in (2, 7) or gcd(p-1, 3*scale) != 1:
                    continue
                if all(pow(2, (p-1)//q, p) != 1 for q in factors(p-1, primes)):
                    reduced[scale*p] = 3*scale*(p-1)
        scale *= 7
    # Small k may not meet the band in this dyadic interval.
    def relevant(table):
        return {k:d for k, d in table.items() if 7*d+21*h > 3*x}

    if relevant(exact) != relevant(reduced):
        raise ArithmeticError('order classification mismatch')
    counts = [0]*x
    for k, d in relevant(exact).items():
        for n in eligible_degrees(k, d, x, h):
            counts[n-x] += 1
    groups = [sum(counts[(-x)%7::7]), sum(counts)]
    print(x, h, len(relevant(exact)), groups[0], groups[1]-groups[0], counts.count(0))


if __name__ == '__main__':
    base = Fraction(1, 2)/(1-Fraction(1, 6))
    lifted = Fraction(5, 6)/(1-Fraction(1, 42))
    if (base, lifted, base*(1+lifted/6)) != (Fraction(3, 5), Fraction(35, 41), Fraction(281, 410)):
        raise ArithmeticError('wrong density constants')
    check(10000, 16)
    check(100000, 64)
    check(1000000, 256)
