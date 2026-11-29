"""Verify two primitive Dickson compositions and their order-preserving translations."""

import json
from math import gcd, prod
from pathlib import Path

from flint import fmpz, nmod_poly

from check_factor_base import irreducible
from check_product_range import prime_index_powers

DATA = Path(__file__).resolve().parents[1] / "data"


def prime_divisors(n, table, multiple):
    candidates = json.loads((DATA / table).read_text())[str(multiple)]
    assert multiple % n == 0 and prod(candidates) == (1 << multiple) - 1
    remaining = (1 << n) - 1
    primes = []
    for p in sorted(set(candidates)):
        if remaining % p:
            continue
        assert fmpz(p).is_prime()
        primes.append(p)
        while remaining % p == 0:
            remaining //= p
    assert remaining == 1
    return primes


def key(poly):
    return bytes(map(int, poly.coeffs()))


def check_support_counts():
    # Generate C_j by its ordinary three-term polynomial recurrence.
    supports = [set(), {0}]
    for j in range(1, 256):
        supports.append({i + 1 for i in supports[j]} ^ supports[j - 1])
    expected_same, expected_mixed = 1, 0
    for level in range(9):
        last = 1 << level
        same, mixed = set(), set()
        for j in range(last + 1):
            same.update((a, b) for a in supports[j] for b in supports[j])
            if j:
                for a in supports[j - 1]:
                    for b in supports[j]:
                        mixed.add((a, b))
                        mixed.add((b, a))
        assert same.isdisjoint(mixed)
        assert (len(same), len(mixed)) == (expected_same, expected_mixed)
        expected_same, expected_mixed = (2 * expected_same + expected_mixed,
                                         2 * expected_same + 2 * expected_mixed)


def check(u, k, taps, weight, table, multiple):
    s = 1 << u
    d, q = s - 1, 1 << k
    n = k*d
    order = (1 << n) - 1
    primes = prime_divisors(n, table, multiple)
    x = nmod_poly([0, 1], 2)
    dickson = sum(x**(s + 1 - (1 << i)) for i in range(1, u + 1))
    previous, current = nmod_poly([], 2), x
    for _ in range(1, d):
        previous, current = current, x*current + previous
    assert current == dickson
    outer = x**k + 1 + sum(x**t for t in taps)
    f = outer(dickson)
    assert irreducible(f) and f.degree() == n
    assert sum(map(int, f.coeffs())) == weight
    assert all(value != 1 for _, value in prime_index_powers(x, order, primes, f))

    unit = x.pow_mod(order // d, f)
    scalars = [unit.pow_mod(i, f) for i in range(d)]
    assert len({key(a) for a in scalars}) == d and unit.pow_mod(d, f) == 1
    assert all((order // p) % d == 0 for p in primes)
    shifts = [scalars[i] + scalars[-i] for i in range((d + 1) // 2)]
    assert len({key(b) for b in shifts}) == s // 2
    target_squares = {key((x + b)**2 % f) for b in shifts}

    # Any conjugacy between affine values takes x into this plane.
    all_constants = [nmod_poly([], 2), *scalars]
    plane = {key((a*x + b) % f) for a in scalars for b in all_constants}
    assert len(plane) == s*d
    conjugate = x
    relative_orbit = [x]
    for i in range(1, n):
        conjugate = conjugate**2 % f
        assert key(conjugate) not in plane
        if i % k == 0:
            relative_orbit.append(conjugate)
    assert conjugate**2 % f == x and len(relative_orbit) == d
    q_powers = [pow(q, i, order) for i in range(d)]
    actual_squares = set()
    for i in range((d + 1) // 2):
        assert gcd(q_powers[i] + q_powers[-i], order) == 1
        actual_squares.add(key(relative_orbit[i] * relative_orbit[-i] % f))
    assert target_squares == actual_squares
    print(f"Degree {n}, weight {weight}, {s//2} exact order-preserving shifts, "
          f"{s*d//2} distinct primitive binary orbits.")


if __name__ == "__main__":
    check_support_counts()
    check(4, 20, [17], 31, "mersenne-2293-2416.json", 2400)
    check(6, 30, [2, 7, 20], 131, "mersenne-3457-4096.json", 3780)
    assert pow(2, 614, 1229) == 1228 and pow(2, 4, 1229) == 16
