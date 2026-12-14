"""Check the unconditional counts of sparse powers for k = 141, 191."""
import json
from collections import Counter
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path

from flint import fmpz

DATA = Path(__file__).resolve().parents[1]/'data'/'translation-lift-orders.json'
LIMIT = 10**6


def small_primes():
    keep = bytearray([1])*(LIMIT+1)
    for i in range(2, isqrt(LIMIT)+1):
        if keep[i]:
            keep[i*i::i] = bytes((LIMIT-i*i)//i+1)
    return [i for i in range(3, LIMIT+1, 2) if keep[i]]


def check(k, primes):
    n = 2**k+4
    factors = json.loads(DATA.read_text())['torus_prime_minus_one'][str(k)]
    assert prod(factors) == n and all(fmpz(p).is_prime() for p in factors)
    # Full order forces n+1 prime.
    assert pow(2, n, n+1) == 1 and all(pow(2, n//p, n+1) != 1 for p in set(factors))
    A = 1 << ((k-1)//2)
    assert 2*A*A < n and (11*(A+1))**2 < 64*n
    divisors = [1]
    for p, e in Counter(factors).items():
        divisors = [d*p**j for d in divisors for j in range(e+1)]
    bad = [2]+[p for p in primes if pow(2, n % (p-1), p) == 1]
    first = bad[:16]
    density = prod(Q(p-1, p) for p in first) - Q(1 << len(first), A)
    density -= sum(Q(1, p) for p in bad[len(first):])
    tail = sum(min(Q(d//19, LIMIT), Q(1+d.bit_length(), d)) for d in divisors)
    print(k, len(divisors), len(bad)-1, float(density), float(tail), float(density-tail))
    count, small, large = {141: (24, 210980, 13), 191: (7680, 182190, 24533)}[k]
    assert len(divisors) == count and len(bad)-1 == {141: 4, 191: 72}[k]
    assert density > Q(small, LIMIT) and tail < Q(large, LIMIT)
    assert density-tail > Q(3, 20)


if __name__ == '__main__':
    primes = small_primes()
    for k in (141, 191):
        check(k, primes)
