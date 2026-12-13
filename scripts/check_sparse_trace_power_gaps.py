"""Test the two Frobenius power arguments by exact binary arithmetic."""

from collections import Counter
from fractions import Fraction
from math import gcd, log2

from check_sparse_factor_tail import irreducibles, orbit
from check_sparse_trace_all_degrees import multiply, translate


def exponents():
    # Endpoints for the log-linear inequality in the fraction estimate.
    for k in range(2, 101):
        for x in (Fraction(0), Fraction(1, 3), Fraction(1)):
            lhs = x / (k - 1) + (x - 1) / k
            assert lhs <= max(0, (3*x - 1) / 2)
    sigma3, sigma5 = (log2(w) / (log2(w)-1) for w in (3, 5))
    values = (sigma5, 1 + sigma3, (1+4*sigma5)/3, 5/3 + 4*(sigma5-1)/9)
    assert tuple(round(s, 6) for s in values) == (1.756471, 3.709511, 2.675294, 2.002876)
    assert 2.25/(sigma5-.5) < 1.791
    assert 2.11686 < 1+8*(sigma5-.5)/9 < 2.11687
    return values


def trace_mask(f):
    n = f.bit_length() - 1
    mask = 0
    for i in range(n):
        x = 1 << i
        t = 0
        for _ in range(n):
            t ^= x
            x = multiply(x, x, f)
        assert t in (0, 1)
        mask |= t << i
    return mask


def check(f, support, stats):
    n = support[-1]
    w = len(support)
    powers = orbit(f)
    r = len(powers)
    mask = trace_mask(f)
    inverse_trace = sum(((powers[-j] & mask).bit_count() % 2) << j for j in range(r))
    # The n shifts are a binary basis for all trace words.
    rows = {}
    for i in range(n):
        x = translate(inverse_trace, i, r)
        while x:
            pivot = x.bit_length()
            if pivot not in rows:
                rows[pivot] = x
                break
            x ^= rows[pivot]
    assert len(rows) == n

    # P[k] is f^(2^k - 1).
    products = [1]
    for k in range(r.bit_length()):
        product = 0
        for e in support:
            product ^= products[-1] << (e << k)
        products.append(product)
        assert product.bit_count() <= w**(k+1)

    for a, b in zip(support, support[1:]):
        k = ((r-1)//(b-a)).bit_length()
        word = (products[k] >> (a << k)) & ((1 << r) - 1)
        assert word
        while word:
            word ^= rows[word.bit_length()]
        stats["gap periods"] += 1

    # Compare the entire logarithmic derivative through R with direct traces.
    derivative = 0
    for e in support:
        if e % 2:
            derivative ^= products[-1] << e
    assert ((derivative >> 1) & ((1 << r) - 1)) == translate(inverse_trace, 1, r)

    # For each unchanged (k,l), test the largest prefix in that range.
    a, b = support[1:3]
    endpoints = {r}
    for tap in (a, b):
        while tap <= r:
            if tap > b:
                endpoints.add(tap-1)
            tap *= 2
    for x in endpoints:
        k, ell = (x//a).bit_length(), (x//b).bit_length()
        prefix = 0
        for e in support:
            if e % 2:
                prefix ^= products[k] << e
        assert (prefix ^ derivative) & ((1 << (x+1))-1) == 0
        assert (prefix & ((1 << (x+1))-1)).bit_count() <= w**(ell+1) * 2**(k-ell)
        stats["prefix ranges"] += 1
    stats["polynomials"] += 1


if __name__ == "__main__":
    print(exponents())
    stats = Counter()
    for f in irreducibles(12):
        support = [i for i in range(f.bit_length()) if f & (1 << i)]
        if len(support) >= 3 and gcd(*support) == 1:
            check(f, support, stats)
    assert stats == {"prefix ranges": 9413, "gap periods": 4394, "polynomials": 742}
    print(stats)
