"""Check the equal-degree factors, paired order transfer and primitive examples.

Requires python-flint (tested with 0.9.0). The two large examples use the
existing complete Mersenne factor table, with direct primality tests.
"""
from collections import Counter
import json
from math import prod
from pathlib import Path

from flint import fmpz, nmod_poly
from check_product_range import verify_primitive_modulus

X = nmod_poly([0, 1], 2)


def chart(k, d, s):
    h = X**d + X**(d-s)
    return 1 + h + h**k


def small_primes(n):
    fs = fmpz(n).factor()
    assert prod(int(p)**e for p, e in fs) == n and all(p.is_prime() for p, _ in fs)
    return [int(p) for p, _ in fs]


def irreducible(f):
    n = f.degree()
    return (X.pow_mod(1 << n, f) == X and
            all((X.pow_mod(1 << (n // p), f) + X).gcd(f) == 1 for p in small_primes(n)))


def has_order(x, group, primes, modulus):
    return (x.pow_mod(group, modulus) == 1 and
            all(x.pow_mod(group // p, modulus) != 1 for p in primes if group % p == 0))


def check_quadratic(u):
    q = 4**u
    bound = 3*((q**5-1)//(q-1))
    primes = small_primes(bound)
    degree = 10*u
    places = chart(2, q+1, 1).factor()[1]
    assert len(places)*degree == 2*(q+1)
    for f, m in places:
        assert f.degree() == degree and m == 1 and irreducible(f)
        assert has_order(X, bound, primes, f)
    print(f'Quadratic u={u}: {len(places)} degree-{degree} places, all of order {bound}.')


def check_quartic(u, expected):
    q = 16**u
    group = q**15-1
    torus = group//(q-1)
    primes = small_primes(group)
    table = Counter()
    for f, m in chart(4, q, 1).factor()[1]:
        assert m == 1 and irreducible(f)
        delta = X.pow_mod(q-1, f) * (1+X) % f
        z = (delta+X) * (delta+1).pow_mod(14, f) % f
        zq = z.pow_mod(q, f)
        assert zq*(1+z) % f == delta.pow_mod(8, f)
        assert zq*delta.pow_mod(4, f) % f == X.pow_mod(q-1, f)
        assert z.pow_mod(torus, f) == 1
        if f.degree() == 60*u:
            table[(has_order(X, group, primes, f), has_order(z, torus, primes, f))] += 1
    assert table == expected
    print(f'Quartic u={u}: joint order counts {dict(table)}.')


def large_examples():
    path = Path(__file__).resolve().parents[1]/'data/mersenne-4097-5964.json'
    tables = json.loads(path.read_text())
    for k, d, s, key in ((2, 1049, 4, 4196), (4, 1097, 64, 4388)):
        n = k*d
        group = (1 << n) - 1
        assert key % n == 0 and prod(tables[str(key)]) == (1 << key)-1
        primes = sorted(p for p in set(tables[str(key)]) if group % p == 0)
        remaining = group
        for p in primes:
            assert fmpz(p).is_prime()
            while remaining % p == 0:
                remaining //= p
        assert remaining == 1
        f = chart(k, d, s)
        assert f.degree() == n and sum(int(c) for c in f) == 5
        verify_primitive_modulus(f, primes)
        print(f'Primitive degree {n}, inner exponents {d-s} and {d}, {len(primes)} prime tests.')


if __name__ == '__main__':
    for u in (1, 5):
        check_quadratic(u)
    check_quartic(1, {(False, True): 1})
    check_quartic(2, {(False, False): 4, (True, False): 3, (True, True): 1})
    large_examples()
