"""Finite examples for the conditional short-interval argument, using exact integer tests."""

from math import gcd, isqrt, log


def primes_up_to(n):
    sieve = bytearray([1]) * (n+1)
    for i in range(2, isqrt(n)+1):
        if sieve[i]:
            sieve[i*i::i] = bytes((n-i*i)//i+1)
    return [i for i in range(2, n+1) if sieve[i]]


def factors(n, primes):
    for q in primes:
        if q*q > n:
            break
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
    if n > 1:
        yield n


def census(X):
    # p in the open interval (X-X^(47/50), X).
    width = int(X**0.94)
    assert width**50 < X**47 < (width+1)**50
    Y = log(X)/log(log(X))
    cutoff = int(Y)
    assert cutoff+0.001 < Y < cutoff+0.999
    primes = primes_up_to(isqrt(X))
    low = X-width
    sieve = bytearray([1]) * width
    for q in primes:
        start = (-low) % q
        sieve[start::q] = bytes((width-1-start)//q+1)
    counts = [0]*5
    for i in range((5-low) % 8, width, 8):
        if not sieve[i]:
            continue
        p = low+i
        counts[0] += 1
        divisors = list(factors(p-1, primes))
        if any(2 < q <= cutoff for q in divisors):
            continue
        counts[1] += 1
        if any(pow(2, (p-1)//q, p) == 1 for q in divisors):
            continue
        counts[2] += 1
        if gcd(p-1, pow(2, p-1, p-1)-1) != 1:
            continue
        counts[3] += 1
        # The factor degree is the exact order of 2 modulo 7p.
        d = 3*(p-1)
        if 7*p < 7*X < 8*p:
            counts[4] += 1
        assert pow(2, d, 7*p) == 1
        assert all(pow(2, d//q, 7*p) != 1 for q in divisors+[3])
    return width, cutoff, counts


if __name__ == "__main__":
    assert 2/0.41 * log(0.53/0.44) < 0.908
    for k in range(6, 9):
        print(10**k, census(10**k))
