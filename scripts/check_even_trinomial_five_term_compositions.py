"""Check the five-term classification for mixed-even trinomial substitutions.

Run with uv run --no-project --with python-flint python scripts/check_even_trinomial_five_term_compositions.py
"""
from itertools import combinations
from math import gcd, prod

from flint import fmpz, nmod_poly


def check_subalgebras():
    """Enumerate every binary outer polynomial through degree 8."""
    odd_degree_bits = sum(1 << j for j in range(1, 9, 2))
    count = cases = 0
    for d in range(4, 33, 2):
        for v in range(2, d, 2):
            for u in range(v + 1, d, 2):
                values = [0]
                power = 1
                for _ in range(9):
                    values += [f ^ power for f in values]
                    power = (power << d) ^ (power << u) ^ (power << v)

                for outer, f in enumerate(values[2:], start=2):
                    count += 1
                    k = outer.bit_length() - 1
                    if not outer & 1:
                        frobenius_power = k & (k - 1) == 0 and outer == 1 << k
                        assert (f.bit_count() <= 3) == frobenius_power
                        continue
                    if not outer & odd_degree_bits:
                        continue
                    five = (k >= 2 and not k & (k - 1)
                            and outer == (1 << k) + 3 and d in (k*v, k*u))
                    assert (f.bit_count() <= 5) == (outer == 3 or five)
                    if five:
                        t = k*u if d == k*v else k*v
                        assert f == sum(1 << e for e in (d*k, t, u, v, 0))
                        cases += 1
    print(f"{count:,} inner/outer choices checked; {cases} separable pentanomials.")


def check_two_chains(x):
    """Independently test all three-tap inners of degree at most 20."""
    five = obstructions = 0
    for exponents in combinations(range(1, 21), 3):
        h = sum((x**e for e in exponents), start=0)
        for k in (2, 4):
            f = h**k + h + 1
            pairs = [e for e in exponents if k*e in exponents]
            assert (sum(int(a) for a in f) == 5) == (len(pairs) == 1)
            if len(pairs) != 1:
                continue
            five += 1
            v, = pairs
            j, = set(exponents) - {v, k*v}
            assert f == x**(k*k*v) + x**v + x**(k*j) + x**j + 1
            subfield = f.gcd(x**(k*k) + x)
            if gcd(j, k*k - 1) == 1:
                obstructions += 1
                assert subfield.degree() == k
                assert subfield.factor()[1] == [(subfield, 1)]
            else:
                assert subfield == 1
    print(f"{five} quadratic/quartic-outer pentanomials; {obstructions} subfield factors.")


def check_orders(x):
    # Each row gives (inner leading degree, odd tap, even tap, outer degree)
    # and the exact degrees of all irreducible factors of its composition.
    rows = [
        ((4, 3, 2, 2), [8]),
        ((6, 3, 2, 2), [2, 10]),
        ((8, 3, 2, 4), [32]),
        ((12, 3, 2, 4), [4, 8, 36]),
    ]
    divisors = {
        8: [3, 5, 17],
        32: [3, 5, 17, 257, 65537],
        78: [3, 3, 7, 79, 2731, 8191, 121369, 22366891],
    }
    examples = []
    for (d, u, v, k), degrees in rows:
        h = x**d + x**u + x**v
        f = h**k + h + 1
        unit, factors = f.factor()
        assert unit == 1 and all(e == 1 for _, e in factors)
        assert sorted(g.degree() for g, _ in factors) == degrees
        if len(degrees) == 1:
            examples.append(f)
    h = x**39 + x**2 + x
    f = h**2 + h + 1
    assert f == x**78 + x**39 + x**4 + x + 1 and f.factor()[1] == [(f, 1)]
    examples.append(f)
    for f in examples:
        n = f.degree()
        order = (1 << n) - 1
        primes = divisors[n]
        assert prod(primes) == order and all(fmpz(p).is_prime() for p in set(primes))
        assert x.pow_mod(order, f) == 1
        assert all(x.pow_mod(order // p, f) != 1 for p in set(primes))
    print("Primitive degrees 8, 32 and 78; factor degrees (2,10) and (4,8,36) in 12 and 48.")


if __name__ == "__main__":
    variable = nmod_poly([0, 1], 2)
    check_subalgebras()
    check_two_chains(variable)
    check_orders(variable)
