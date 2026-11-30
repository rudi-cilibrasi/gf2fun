"""Exact degree-20 factor sieve on the dyadic quadratic/quartic seed charts.

Python standard library. Tables list which dyadic exponents survive local
roots; the generalized Chinese remainder calculation uses small histograms.
"""
from array import array
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, lcm


def prime_divisors(n):
    result = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
    return result + ([n] if n > 1 else [])


def multiply(a, b, modulus):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == modulus.bit_length():
            a ^= modulus
    return value


def power(a, exponent, modulus):
    value = 1
    while exponent:
        if exponent & 1:
            value = multiply(value, a, modulus)
        a = multiply(a, a, modulus)
        exponent >>= 1
    return value


@cache
def field(degree):
    size = (1 << degree) - 1
    primes = prime_divisors(size)
    for modulus in range(size + 2, 2 * size + 2, 2):
        if (power(2, size, modulus) == 1 and
                all(power(2, size // p, modulus) != 1 for p in primes)):
            break
    else:
        raise ArithmeticError('no primitive modulus')
    exps = array('I', [0]) * size
    logs = array('I', [0]) * (size + 1)
    a = 1
    for i in range(size):
        exps[i] = a
        logs[a] = i
        a <<= 1
        if a > size:
            a ^= modulus
    assert a == 1 and 0 not in exps
    return exps, logs


def free_residues(k, degree):
    exps, logs = field(degree)
    size = len(exps)
    step = size // ((1 << k) - 1)
    beta = next(i * step for i in range(1, (1 << k) - 1)
                if exps[i * step] ^ 1 == exps[k * i * step % size])
    free = bytearray([1]) * size
    for i in range(1, size):
        right = beta - logs[exps[i] ^ 1] + i
        g = gcd(i, size)
        if right % g:
            continue
        period = size // g
        first = (right // g) * pow(i // g, -1, period) % period
        free[first::period] = bytes(g)
    if degree <= 8:
        # Direct evaluation without solving any congruences.
        for t in range(size):
            has_root = any((logs[z ^ 1] + (t - 1) * logs[z]) % size == beta
                           for z in range(2, size + 1))
            assert has_root != bool(free[t])
    return free


def shift_masks(k, degree, common):
    free = free_residues(k, degree)
    size = len(free)
    masks = array('H', [0]) * size
    for t, admissible in enumerate(free):
        if not admissible:
            continue
        d = t
        for r in range(degree):
            masks[d] |= 1 << (r % common)
            d = 2 * d % size
    return masks


def histogram(k, degree, shared_exponent, shared_modulus):
    hist = [Counter() for _ in range(shared_modulus)]
    for d, mask in enumerate(shift_masks(k, degree, shared_exponent)):
        hist[d % shared_modulus][mask] += 1
    return hist


def lift(mask, source):
    return sum(1 << i for i in range(12) if mask & (1 << (i % source)))


def census(k):
    by16 = histogram(k, 16, 4, 15)
    by20 = histogram(k, 20, 4, 15)
    common4 = [Counter() for _ in range(15)]
    for d in range(15):
        for a, ca in by16[d].items():
            for b, cb in by20[d].items():
                common4[d][a & b] += ca * cb
    if k == 2:
        by14 = histogram(k, 14, 2, 3)
        by18 = histogram(k, 18, 6, 63)
        degrees = (12, 14, 16, 18, 20)
    else:
        by14 = [{3: 1}] * 3
        by18 = [{63: 1}] * 63
        degrees = (12, 16, 20)
    compatible = [Counter() for _ in range(lcm(15, 63))]
    for d, counts in enumerate(compatible):
        for a, ca in by14[d % 3].items():
            for b, cb in by18[d % 63].items():
                for c, cc in common4[d % 15].items():
                    counts[lift(a, 2) & lift(b, 6) & lift(c, 4)] += ca * cb * cc
    total = passed = 0
    for d, mask in enumerate(shift_masks(k, 12, 12)):
        for other, count in compatible[d % len(compatible)].items():
            total += count
            if mask & other:
                passed += count
    assert total == lcm(*((1 << e) - 1 for e in degrees))
    return passed, total


def main():
    for k, expected in ((2, (5, 11)), (4, (6, 8, 10))):
        free = free_residues(k, 4)
        assert tuple(i for i, value in enumerate(free) if value) == expected
        free_residues(k, 8)
    p2 = census(2)
    p4 = census(4)
    assert p2 == (9370994149731690450, 28419346240485475275)
    assert p4 == (606646184730, 1250674199775)
    density = 1 - Fraction(*p2) / 4 - Fraction(*p4) / 8
    print('Quadratic and quartic surviving classes:', p2, p4)
    print('Excluded degree density:', density, float(density))


if __name__ == '__main__':
    main()
