"""Check the finite ranges in the one-sixth exterior-power theorems."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from math import prod
from pathlib import Path

from flint import fmpz


def primes(limit):
    sieve = bytearray([1])*(limit+1)
    for i in range(2, limit+1):
        if sieve[i]:
            yield i
            for j in range(i+i, limit+1, i):
                sieve[j] = 0


def witness(n, p, j):
    k = (n+1)//6
    m = (1 << n)-1
    r = j
    d = []
    for i in range(n):
        d.append(int(p < 6*r < 2*p)-int(4*p < 6*r < 5*p))
        r = 2*r % p
    w = sum(map(abs, d))
    if p == 2*n+1:
        assert w == 2*k
    b = (j*(m//p)).bit_count()
    if w > 2*k or min(b, n-b) < k:
        return False
    sign = 1 if sum(d) >= 0 else -1
    needed = d.count(sign)-k
    for i in range(n):
        if needed <= 0:
            break
        if d[i] == -sign and not d[(i+1) % n] and d[(i+2) % n] == sign:
            d[i] = 0
            d[(i+1) % n] = d[(i+2) % n] = -sign
            needed -= 1
    if needed > 0:
        return False
    for s in (1, -1):
        while d.count(s) < k:
            i = next(i for i,x in enumerate(d) if x == -s and not d[i-1])
            d[i-1], d[i] = -s, s
    assert d.count(1) == d.count(-1) == k
    assert sum(x << ((n-2-i) % n) for i,x in enumerate(d)) % m == j*(m//p)
    return True


def sharp():
    ps = set(primes(200001))
    ns = [n for n in ps if 5 <= n <= 100000 and 2*n+1 in ps and pow(2, n, 2*n+1) == 1]
    assert len(ns) == 580 and max(ns) == 99839
    assert all(witness(n, 2*n+1, 1) for n in ns)
    print(len(ns), "sharp examples, largest degree", max(ns))


def prime(p):
    return bool(fmpz(p).is_prime())


def table(workers):
    path = Path(__file__).resolve().parents[1]/"data"/"cunningham-components.txt"
    pn = set(primes(1500)) - {2, 3}
    rows = [list(map(int, line.split())) for line in path.read_text().splitlines()]
    orders = {n:f for n,*f in rows if n in pn}
    assert len(orders) == 216 and {n for n in pn if n < 1229} <= set(orders)
    assert all(prod(f) == 2**n-1 for n,f in orders.items())
    with ProcessPoolExecutor(workers) as pool:
        assert all(pool.map(prime, [p for f in orders.values() for p in f]))
    missing = set()
    total = 0
    for n, factors in orders.items():
        for p in factors:
            if p == 2**n-1:
                continue
            total += 1
            if not any(witness(n, p, 1+i*p//257) for i in range(257)):
                missing.add((n,p))
    assert total == 798 and missing == {(37,223), (73,439)}
    for n,p,x,y in [(37,223,637552641,21234464),
                    (73,439,78403739033330013185,56889540933696094216)]:
        m = (1 << n)-1
        assert 0 < x < m and 0 < y < m and not x & y
        assert x.bit_count() == y.bit_count() == (n+1)//6
        assert (x-y) % m == m//p
    print(len(orders), "factored prime degrees,", total, "proper prime factors")


def constants():
    # Trapezoid coefficient sum with a rational lower bound on pi.
    pi = F(31415, 10000)
    l1 = 2*sum(F(1,i) for i in range(1,257))/pi + 2/pi**2
    assert l1 < F(438,100)
    assert F(1,24)-F(2,256)-F(1,3*2**80) > F(1,30)
    assert 3*32*264**4 < 2**39
    assert F(945,1000) < F(999,1000)**3
    assert F(2,1)/F(69,100) < 3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    parser = ArgumentParser()
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    constants()
    table(args.workers)
    sharp()
