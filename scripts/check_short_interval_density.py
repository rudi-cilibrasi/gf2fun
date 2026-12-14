"""Exact checks for the ERH short interval density argument and finite examples.

The finite examples take Y=5 for illustration. The proof chooses a sufficiently
large fixed Y depending on epsilon, with no claim of effectiveness here.
"""
from fractions import Fraction
from math import gcd, isqrt

from check_short_interval_artin import factors, primes_up_to


def check_loss():
    theta = Fraction(929, 1000)
    a, b = theta-Fraction(1, 2), 1-theta/2
    ratio = b*(theta-a)/(a*(theta-b))
    z = (ratio-1)/(ratio+1)
    assert 0 < z < 1
    # Bound log(ratio) = 2 atanh(z), summing the tail geometrically.
    partial = sum(z**(2*k+1)/(2*k+1) for k in range(5))
    lo = 4*partial/theta
    hi = lo+4*z**11/(11*(1-z*z)*theta)
    assert Fraction(993, 1000) < lo < hi < Fraction(994, 1000)


SCALE = 10**12
BITS = 16


def round_up(a, b):
    return (a+b-1)//b


def weight_table():
    """Upper bounds in trillionths, indexed by binary order."""
    tests = {}
    primes = primes_up_to(1 << BITS)
    for r in primes:
        if r <= 5:
            continue
        d = r-1
        for q in factors(d, primes):
            while d % q == 0 and pow(2, d//q, r) == 1:
                d //= q
        tests[d] = tests.get(d, 0)+round_up(SCALE, r)
    return tests


def weight_bound(n, divisors, tests):
    orders = [1]
    for q in divisors:
        power = q
        old = orders[:]
        while n % power == 0:
            orders.extend(power*d for d in old)
            power *= q
    total = 0
    for d in orders:
        total += tests.get(d, 0)
        # Large r of order d divide 2^d-1, are distinct and are 1 mod d.
        count = (d-1)//BITS
        total += min(round_up(SCALE*count, 1 << BITS),
                     round_up(SCALE*count.bit_length(), d))
    return total


def census(x):
    width = int(x**0.929)
    assert width**1000 < x**929 < (width+1)**1000
    low = x-width
    primes = primes_up_to(isqrt(x))
    sieve = bytearray([1])*width
    for q in primes:
        j = (-low) % q
        sieve[j::q] = bytes((width-1-j)//q+1)
    tests = weight_table()
    counts = [0]*4
    for i in range((5-low) % 8, width, 8):
        if not sieve[i]:
            continue
        p = low+i
        n = p-1
        if gcd(n, 15) != 1:
            continue
        counts[0] += 1
        divisors = list(factors(n, primes))
        if any(pow(2, n//q, p) == 1 for q in divisors):
            continue
        counts[1] += 1
        if gcd(n, pow(2, n, n)-1) != 1:
            continue
        counts[2] += 1
        if weight_bound(n, divisors, tests) <= SCALE//20:
            counts[3] += 1
    return width, counts


if __name__ == '__main__':
    check_loss()
    for k in range(6, 9):
        print(10**k, census(10**k), flush=True)
