#!/usr/bin/env python3
"""Enumerate the full affine root stabilizers of binary irreducibles through degree 12."""

from array import array
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb, gcd, isqrt

from flint import fmpz, nmod_poly


def field_tables(n):
    """Find a primitive binary modulus; index all nonzero elements by its root."""
    order = 2**n-1
    x = nmod_poly([0, 1], 2)
    primes = [int(p) for p, _ in fmpz(order).factor()]
    for mask in range(2**n+1, 2**(n+1), 2):
        modulus = nmod_poly([(mask >> j) & 1 for j in range(n+1)], 2)
        if modulus.factor()[1] != [(modulus, 1)]:
            continue
        if all(x.pow_mod(order//p, modulus) != 1 for p in primes):
            break
    else:
        raise ValueError("missing primitive modulus")
    logs = [-1]*(order+1)
    powers = []
    elem = 1
    for j in range(order):
        assert logs[elem] == -1
        logs[elem] = j
        powers.append(elem)
        elem <<= 1
        if elem >> n:
            elem ^= mask
    assert elem == 1
    return powers*2, logs


def check_degree(n):
    powers, logs = field_tables(n)
    order = 2**n-1
    seen = {0}
    hist = Counter()

    def mul(x, y):
        return powers[logs[x]+logs[y]] if x and y else 0

    for root in range(1, order+1):
        if root in seen:
            continue
        roots = set()
        y = root
        while y not in roots:
            roots.add(y)
            y = mul(y, y)
        seen.update(roots)
        if len(roots) != n:
            continue
        x0, x1, x2, *_ = sorted(roots)
        if gcd(n, (order+1)*order*(order+2)) == 1:
            # Map each ordered triple to (0,1,infinity) and compare the resulting set.
            def normalized(a, b, c):
                unit = logs[b ^ c]-logs[b ^ a]
                return {powers[(unit+logs[t ^ a]-logs[t ^ c]) % order]
                        for t in roots if t != c and t != a}
            reference = normalized(x0, x1, x2)
            assert sum(normalized(*triple) == reference for triple in permutations(roots, 3)) == 1

        inverse = powers[order-logs[x0 ^ x1]]
        affine = []
        for a in roots:
            for b in roots-{a}:
                scale = mul(a ^ b, inverse)
                shift = a ^ mul(scale, x0)
                if all(mul(scale, t) ^ shift in roots for t in roots):
                    affine.append((scale, shift))
        translations = {shift for scale, shift in affine if scale == 1}
        assert len(translations) in (1, 2, 4)
        if len(translations) > 1:
            assert 1 in translations and len(affine) == len(translations)
        if len(translations) == 4:
            assert all(mul(mul(t, t), mul(t, t)) == t for t in translations)
        if len(affine) > len(translations):
            centers = {mul(shift, powers[order-logs[1 ^ scale]])
                       for scale, shift in affine if scale != 1}
            assert len(centers) == 1 and centers <= {0, 1}
            if gcd(logs[root], order) == 1:
                assert centers == {1}
        hist[len(translations), len(affine)] += 1
    return hist


def check_density():
    limit, cutoff, scale = 2**20, 8192, 10**14
    smallest = array("I", range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if smallest[p] == p:
            for j in range(p*p, limit+1, p):
                if smallest[j] == j:
                    smallest[j] = p
    count = upper = 0
    for p in range(5, limit+1):
        if smallest[p] != p:
            continue
        rest = order = p-1
        while rest > 1:
            ell = smallest[rest]
            while rest % ell == 0:
                rest //= ell
            while order % ell == 0 and pow(2, order//ell, p) == 1:
                order //= ell
        t = order//gcd(2, order)
        if t <= cutoff and gcd(t, 6) == 1:
            count += 1
            upper += (scale+p*t-1)//(p*t)
    assert (count, upper) == (2449, 3844729087469)
    eligible = sum(gcd(t, 6) == 1 for t in range(1, cutoff+1))
    assert eligible == 2731
    large_primes = Fraction(2*eligible, 20*limit)
    # log(2T) = 14 log(2) < 49/5, since exp(7/10)>2 by four Taylor terms.
    assert sum(Fraction(7, 10)**j/d for j, d in enumerate((1, 1, 2, 6))) > 2
    large_orders = Fraction(59, 81920)
    density = (1-Fraction(upper, scale)-large_primes-large_orders)/3
    assert density > Fraction(32019, 100000)
    print(f"binary degrees of trivial projective stabilizer: density >= {density}")


def check_order_rows():
    x = nmod_poly([0, 1], 2)
    modulus_sizes = ((3, 2, 6, 2), (3, 4, 12, 3), (3, 2, 18, 4),
                     (5, 4, 20, 4), (3, 2, 66, 6))
    for d, gap, degree, t in modulus_sizes:
        u = x+1
        tap = d if gap != 4 or d == 5 else degree-d
        modulus = 1+u**tap+u**degree
        assert modulus.factor()[1] == [(modulus, 1)]
        assert sum(map(int, modulus)) == 5
        if tap == d:
            D = d
            assert ((u.pow_mod(2**t, modulus)+u)*u**gap+1) % modulus == 0
        else:
            D = 4
            assert (u.pow_mod(2**t, modulus)*(u**4+u)+1) % modulus == 0
        q = 2**(degree//d)
        full = 2**degree-1
        factors = [int(prime) for prime, _ in fmpz(full).factor()]

        def order(value, multiple):
            result = multiple
            for p in factors:
                while result % p == 0 and value.pow_mod(result//p, modulus) == 1:
                    result //= p
            return result

        norm = order(x.pow_mod(full//(q-1), modulus), q-1)
        relative = order(x.pow_mod(q-1, modulus), full//(q-1))
        whole = order(x, full)
        assert whole >= norm*relative
        if norm == q-1:
            assert whole == norm*relative
        ell = 2 if d == 3 else 4
        budget = degree//ell-1
        bounds, cost = [1]*(budget+1), 1
        while cost <= budget:
            bounds = [max(bounds[h-cost*j]*comb(j+d-1, d-1)
                          for j in range(h//cost+1)) for h in range(budget+1)]
            cost *= D
        assert relative >= bounds[-1]
        print(f"degree {degree}: norm order {norm}, relative order {relative}, "
              f"independent-function bound {bounds[-1]}, whole order {whole}")


if __name__ == "__main__":
    check_density()
    check_order_rows()
    total = Counter()
    for degree in range(5, 13):
        hist = check_degree(degree)
        total.update(hist)
        print(f"degree {degree}: {sum(hist.values())} irreducible root sets, "
              f"{sum(v for (t, a), v in hist.items() if a > 1)} with affine symmetry")
    assert total[4, 4] and total[2, 2] and any(a > t for t, a in total)
