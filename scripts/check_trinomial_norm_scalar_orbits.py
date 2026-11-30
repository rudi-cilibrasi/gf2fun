"""Replay scalar orbits and the Sidon and subfield tests for binary trinomial norms."""

from collections import Counter
from functools import cache
from math import comb, gcd, lcm, prod

from flint import fmpz

from check_factor_base import irreducible, polynomial
from check_sparse_factor_norms import coefficient_norm, multiply


X = polynomial(2)
TRIANGLE = [(0, 0), (1, 0), (0, 1)]
QUARTIC_CLASSES = {
    (1, 4): (1, 1, 5, 1),
    (1, 14): (1, 1, 4, 2),
    (3, 5): (1, 3, 5, 1),
    (5, 3): (1, 3, 5, 3),
}


@cache
def group_primes(n):
    group = (1 << n) - 1
    pieces = [group] if n % 2 else [(1 << (n // 2)) - 1, (1 << (n // 2)) + 1]
    primes = set()
    for piece in pieces:
        factors = fmpz(piece).factor()
        assert prod(int(p)**v for p, v in factors) == piece
        assert all(p.is_prime() for p, _ in factors)
        primes.update(int(p) for p, _ in factors)
    return sorted(primes)


@cache
def exact_order(mask):
    f = polynomial(mask)
    if not irreducible(f):
        return 0
    n = f.degree()
    order = (1 << n) - 1
    assert X.pow_mod(order, f) == 1
    for p in group_primes(n):
        while order % p == 0 and X.pow_mod(order // p, f) == 1:
            order //= p
    assert X.pow_mod(order, f) == 1
    return order


def quaternary_masks(a, b):
    diagonal = (1 << (2*b)) | (1 << (2*a)) | 1
    return tuple(diagonal | (1 << u) | (1 << v)
                 for u, v in ((a, b), (b, a+b), (a, a+b)))


def check_quadratic():
    max_b = 127
    supports = primitive_count = 0
    last_taps = []
    for b in range(3, max_b + 1, 2):
        group = (1 << (2*b)) - 1
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            supports += 1
            masks = quaternary_masks(a, b)
            assert all(mask.bit_count() == 5 for mask in masks)
            for mask, coeffs in zip(masks, ((2, 1, 1), (1, 1, 2), (1, 2, 1)), strict=True):
                terms = coefficient_norm(TRIANGLE, coeffs, 7)
                assert mask == sum(1 << (a*i+b*l) for i, l in terms)
            orders = tuple(exact_order(mask) for mask in masks)
            if (a+b) % 3 == 0:
                assert (not any(orders) or
                        orders[0] == orders[1] == 3*orders[2] and gcd(orders[2], 3) == 1)
            else:
                binary_order = exact_order((1 << b) | (1 << a) | 1)
                assert sorted(orders) == [0, 0, 3*binary_order]
            primitive_count += orders.count(group)
            if b == max_b and group in orders:
                last_taps.append((a, orders.count(group)))
    assert (supports, primitive_count) == (3326, 112)
    assert last_taps == [(17, 2), (110, 2)]
    print(f"GF(4): {supports} coprime supports through b={max_b}, "
          f"{primitive_count} primitive binary pentanomials; final taps {last_taps}")


def scalar_norms(a, b):
    powers = [1]
    for _ in range(14):
        powers.append(multiply(powers[-1], 2, 0x13))
    assert len(set(powers)) == 15 and multiply(powers[-1], 2, 0x13) == 1
    for j in range(15):
        yield coefficient_norm(TRIANGLE, [2, powers[a*j % 15], powers[b*j % 15]], 0x13)


def check_quartic():
    covered = set()
    for (a, b), expected in QUARTIC_CLASSES.items():
        for u in range(1, 15):
            if gcd(u, 15) != 1:
                continue
            A, B = u*a % 15, u*b % 15
            assert (A, B) not in covered
            covered.add((A, B))
            histogram = Counter((len(s), gcd(1-B*j, 15)) for j, s in enumerate(scalar_norms(A, B)))
            assert tuple(histogram[w, 1] for w in (5, 7, 9, 11)) == expected
            assert sum(v for (w, i), v in histogram.items() if w == 5) == 1
            assert sum(expected) == sum(v for (w, i), v in histogram.items() if i == 1)
    assert len(covered) == 32
    for a, b in ((7, 13), (11, 19), (5, 21), (21, 25)):
        masks = []
        for j, s in enumerate(scalar_norms(a, b)):
            mask = sum(1 << (a*i + b*l) for i, l in s)
            assert mask.bit_count() == len(s)
            assert exact_order(mask)*gcd(1-b*j, 15) == (1 << (4*b)) - 1
            masks.append(mask)
        assert len(set(masks)) == 15
        print(f"GF(16): (a,b)=({a},{b}), all 15 binary orders and minimal polynomials verified")


def check_smaller_seed():
    checked = 0
    for k in (2, 3, 4, 6):
        modulus = (1 << k) | 3
        base = (1 << k) - 1
        powers = [1]
        for _ in range(1, base):
            powers.append(multiply(powers[-1], 2, modulus))
        assert len(set(powers)) == base
        for b in range(3, 17):
            for a in range(1, b):
                if gcd(a, b) != 1:
                    continue
                delta = powers[(a-b) % base]
                conjugates = []
                while delta not in conjugates:
                    conjugates.append(delta)
                    delta = multiply(delta, delta, modulus)
                coeffs = [1]
                for delta in conjugates:
                    updated = [0] * (1+len(coeffs))
                    for i, c in enumerate(coeffs):
                        updated[i] ^= multiply(c, delta, modulus)
                        updated[i+1] ^= c
                    coeffs = updated
                assert set(coeffs) <= {0, 1}
                tau = len(conjugates)
                seed = polynomial(0)
                for i, c in enumerate(coeffs):
                    if c:
                        seed += X**(b*i)*(X+1)**(a*(tau-i))
                h = X**a + X**b
                assert irreducible(h**k+h+1) == (gcd(b, k//tau) == 1 and irreducible(seed))
                checked += 1
    print(f"{checked} direct checks of the reversible smaller-field irreducibility test")


def check_projective_tests():
    for k, a, b in ((2, 2, 5), (3, 3, 10), (4, 1, 11), (6, 16, 25),
                    (4, 7, 13), (2, 17, 127)):
        h = X**a + X**b
        f = h**k + h + 1
        order = exact_order(sum(int(c) << i for i, c in enumerate(f)))
        assert order
        n = k*b
        base = (1 << k) - 1
        modulus = base // gcd(base, b-a)
        tau = next(t for t in range(1, k+1) if ((1 << t)-1) % modulus == 0)
        z = X.pow_mod(a, f) * h.pow_mod(base-1, f) % f
        z_degree = next(i for i in range(1, n+1) if z.pow_mod(1 << i, f) == z)
        assert z_degree == b*tau
        exponents = [pow(2, i, order) for i in range(n)]
        m = k // tau
        products = Counter((u+v) % order for i, u in enumerate(exponents) for v in exponents[i:])
        rectangles = tau*comb(b, 2)*comb(m, 2)
        assert len(products) == n*(n+1)//2 - rectangles
        assert sum(v == 2 for v in products.values()) == rectangles
        differences = Counter((u-v) % order for u in exponents for v in exponents if u != v)
        assert len(differences) == n*(n-1) - tau*(b-1)*(m-1)*(b+m)
        for i, u in enumerate(exponents):
            # Frobenius transport preserves quotient multiplicities and degrees.
            v = exponents[0]
            if i == 0:
                continue
            delta = (u-v) % order
            degree = next(d for d in range(1, n+1) if pow(2, d, order)*delta % order == delta)
            expected = ((b, k) if i % (b*tau) == 0 else (m, b*tau) if i % k == 0 else (1, n))
            assert (differences[delta], degree) == expected
        divisors = [d for d in range(1, n+1) if n % d == 0]
        for d in divisors:
            for e in divisors:
                actual = lcm((1 << d)-1, (1 << e)-1) % order == 0
                expected = all(d % j == 0 or e % j == 0 for j in (k, b*tau))
                assert actual == expected
        print(f"degree {n}, tau={tau}, distinct pair products {len(products)}, "
              f"all {len(divisors)**2} subfield pairs verified")


if __name__ == "__main__":
    check_quartic()
    check_projective_tests()
    check_smaller_seed()
    check_quadratic()
