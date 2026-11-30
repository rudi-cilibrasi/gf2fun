#!/usr/bin/env python3
"""Check whole sparse polynomials on scaled quadratic-seed composed sums.

Requires python-flint.  Coefficient masks use bit i for the coefficient of X^i.
"""
from collections import Counter
from itertools import chain, combinations
from math import comb, gcd

from flint import fmpz_mod_poly_ctx


R = fmpz_mod_poly_ctx(2)
X = R.gen()
ONE = R.one()


def polynomial(mask):
    return R([(mask >> j) & 1 for j in range(mask.bit_length())])


def primes(number):
    result = []
    divisor = 2
    while divisor * divisor <= number:
        if number % divisor == 0:
            result.append(divisor)
            while number % divisor == 0:
                number //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if number > 1:
        result.append(number)
    return result


def order(value, modulus, bound, divisors):
    assert value.pow_mod(bound, modulus) == 1
    for p in divisors:
        while bound % p == 0 and value.pow_mod(bound // p, modulus) == 1:
            bound //= p
    return bound


def linearized(mask):
    return sum((X ** (1 << j) for j in range(mask.bit_length()) if (mask >> j) & 1), R.zero())


def dickson(index, z, modulus):
    a, b = R.zero(), z
    for bit in bin(index)[2:]:
        middle = (a * b + z) % modulus
        if bit == '0':
            a, b = (a * a) % modulus, middle
        else:
            a, b = middle, (b * b) % modulus
    return a


def orbit_data(t):
    m = (1 << t) - 1
    q = 1 << m
    result = {}
    for code in range((1 << t) + 1, 1 << (t + 1), 2):
        feedback = polynomial(code)
        if not feedback.is_irreducible() or order(X, feedback, m, primes(m)) != m:
            continue
        place, rem = divmod(linearized(code), X)
        assert not rem and place.degree() == m and place.is_irreducible()
        z = (X * X + X + 1).inverse_mod(place)
        assert all(z.pow_mod(1 << (m // p), place) != z for p in primes(m))
        circle_order = q + 1
        assert not dickson(circle_order, z, place)
        for p in primes(q + 1):
            while circle_order % p == 0 and not dickson(circle_order // p, z, place):
                circle_order //= p
        index = (q + 1) // circle_order
        assert (index % 3 != 0) == bool(feedback.derivative()(1))
        result[code] = index
    return result


EXPECTED = {
    2: {0x7: {1: 6, 7: 1}},
    3: {0xb: {3: 14}, 0xd: {1: 8}},
    4: {0x13: {1: 2}, 0x19: {}},
    5: {0x25: {}, 0x29: {}, 0x2f: {}, 0x37: {}, 0x3b: {}, 0x3d: {}},
}


def sparse_census(t):
    m = (1 << t) - 1
    q, degree = 1 << m, 2 * m
    indices = orbit_data(t)
    assert set(indices) == set(EXPECTED[t])
    found = {code: Counter() for code in indices}
    prime_factors = primes(q - 1) + primes(q + 1)
    full_order = q * q - 1
    for taps in chain(combinations(range(1, degree), 1), combinations(range(1, degree), 3)):
        if not any(i & 1 for i in taps):
            continue
        f = ONE + X**degree + sum((X**i for i in taps), R.zero())
        if not f.is_irreducible():
            continue
        c = X.pow_mod(q, f) + X
        assert c and c.pow_mod(q, f) == c
        y = (X * c.inverse_mod(f)) % f
        if not (y*y + y + 1) % f:
            continue
        powers = [y]
        for _ in range(t):
            powers.append((powers[-1] * powers[-1]) % f)
        for code, circle_index in indices.items():
            a = sum((v for j, v in enumerate(powers) if (code >> j) & 1), R.zero())
            if (a*a + a + 1) % f:
                continue
            original = order(X, f, full_order, prime_factors)
            norm = X.pow_mod(q + 1, f)
            norm_order = order(norm, f, q - 1, primes(q - 1))
            assert original == norm_order * ((q + 1) // circle_index)
            index = full_order // original
            found[code][index] += 1
            if degree == 30:
                assert taps in ((1, 4, 6), (24, 26, 29)) and index == 1
    assert found == EXPECTED[t]
    for code, counts in found.items():
        print(f'degree={degree} feedback={code:#x} circle-index={indices[code]} sparse-indices={dict(counts)}')


def minpoly(value, modulus):
    coefficients = [ONE]
    current = value
    while True:
        updated = [R.zero() for _ in range(len(coefficients) + 1)]
        for i, c in enumerate(coefficients):
            updated[i] += (current * c) % modulus
            updated[i + 1] += c
        coefficients = updated
        current = (current * current) % modulus
        if current == value:
            break
    assert all(c.degree() <= 0 for c in coefficients)
    return R([int(c[0]) for c in coefficients])


def general_controls():
    for feedback in (0x7, 0xb, 0xd, 0x13):
        L = linearized(feedback)
        m = L.degree() - 1
        for seed in (0x7, 0xb, 0x13, 0x25, 0x83, 0x11d):
            P = polynomial(seed)
            b = P.degree()
            if gcd(m, b) != 1:
                continue
            assert P.is_irreducible()
            translated_seed = minpoly(L % P, P)
            product = translated_seed(L)
            F, remainder = divmod(product, P)
            assert not remainder and F.degree() == b*m and F.is_irreducible()
            gap = (m + 1) if b % 2 == 0 else (m + 1) // 2
            assert all(not product[product.degree()-j] for j in range(1, gap))
            weight = sum(int(v) for v in F.coeffs())
            assert weight >= 1 + (gap + b - 1) // b
            if b == 2 and feedback in (0x7, 0xb, 0xd):
                assert weight == {0x7: 5, 0xb: 11, 0xd: 9}[feedback]
                if feedback == 0x7:
                    assert F == polynomial(0x6d) and order(X, F, 63, [3, 7]) == 63
            if b*m <= 24:
                q = 1 << b
                G = (1 << (b*m))-1
                ordinary = order(X, F, G, primes(G))
                relative = ordinary // gcd(ordinary, q - 1)
                signed = {sign * pow(2, j, relative) % relative
                          for j in range(b*m) for sign in (1, -1)}
                assert len(signed) == 2*b*m
                h = (b - 1) // 2
                assert relative >= comb(m - 1 + h, h)


if __name__ == '__main__':
    general_controls()
    for rank in EXPECTED:
        sparse_census(rank)
    print('PASS')
