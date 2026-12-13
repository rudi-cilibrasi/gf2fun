"""Certify the large factors with order at most the support span (python-flint)."""

from collections import Counter
from math import gcd

from flint import nmod_poly

X = nmod_poly([0, 1], 2)


def binary_order(m):
    d, v = 1, 2 % m
    while v != 1:
        d += 1
        v = 2*v % m
    return d


def primes(m):
    p = 2
    while p*p <= m:
        if m % p == 0:
            yield p
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        yield m


def support(n, m, h):
    k = m//h
    if gcd(n, k) == 1:
        return (0, n-m, k, 2*k, n) if h == 3 else (0, n-m, 2*k, 6*k, n)
    if n == 3*k:
        return 0, 1, k+1, 2*k+1, n
    if n == 4*k:
        return 0, 1, 2*k, 3*k+1, n
    if n == 5*k:
        return 0, 2, k, 3*k+2, n
    if n == 7*k:
        return 0, 2, 2*k+2, 6*k+2, n
    assert n == 8*k
    a = 1 if (5*k-1) % 7 else 3
    return 0, a, 5*k, m+a, n


def check(n, m, h, d):
    exps = sorted(support(n, m, h))
    assert len(set(exps)) == 5 and gcd(*exps) == 1 and (exps[0], exps[-1]) == (0, n)
    f = sum(X**i for i in exps)
    assert f.gcd(f.derivative()) == 1
    # Isolate roots of exact order m independently of the support construction.
    exact = f.gcd(X**m + 1)
    for p in primes(m):
        exact //= exact.gcd(X**(m//p) + 1)
    assert exact.degree() > 0 and exact.degree() % d == 0
    return tuple(exps[1:-1])


def main():
    orders = [(m, binary_order(m)) for m in range(3, 1230, 2)]
    counts = Counter()
    empty = []
    for n in range(260, 1230):
        rows = []
        for m, d in orders:
            if m > n or 3*d <= n:
                continue
            for h in (3, 7):
                if m % h:
                    continue
                k = m//h
                if gcd(n, k) != 1 and n % k:
                    continue
                taps = check(n, m, h, d)
                counts[(h, n//k if n % k == 0 else 0)] += 1
                rows.append((d, m, taps))
        if not rows:
            empty.append(n)
        if n == 1229:
            print('degree 1229:', sorted(rows, reverse=True))
    print('cases:', counts, 'total:', sum(counts.values()))
    print('degrees without a qualifying order:', len(empty))


if __name__ == '__main__':
    main()
