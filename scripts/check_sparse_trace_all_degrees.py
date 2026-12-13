"""Finite checks for the all-degree trace argument. Uses only Python integers."""

from collections import Counter
from math import gcd, lcm
from check_sparse_factor_tail import irreducibles, orbit, remainder


def divisors(r):
    return [d for d in range(1, r + 1) if r % d == 0]


def degree(q):
    if q == 1:
        return 1
    d, a = 1, 2
    while a != 1:
        d += 1
        a = 2 * a % q
    return d


def rank(values):
    rows = {}
    for value in values:
        while value:
            pivot = value.bit_length()
            if pivot not in rows:
                rows[pivot] = value
                break
            value ^= rows[pivot]
    return len(rows)


def multiply(a, b, f):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        b >>= 1
    return remainder(value, f)


def trace_words(f, powers):
    """Form all binary traces via field squaring and cyclic shifts."""
    n = f.bit_length() - 1
    r = len(powers)
    linear = []
    for i in range(n):
        a = 1 << i
        t = 0
        for _ in range(n):
            t ^= a
            a = multiply(a, a, f)
        assert t in (0, 1)
        linear.append(t)
    mask = sum(t << i for i, t in enumerate(linear))
    base = sum(((a & mask).bit_count() % 2) << j for j, a in enumerate(powers))
    words = [0]
    for i in range(n):
        shift = translate(base, i, r)
        words += [w ^ shift for w in words]
    assert len(set(words)) == 1 << n
    return words


def translate(word, a, r):
    # The bit at j is the original bit at j + a modulo r.
    a %= r
    return (word >> a) | ((word & ((1 << a) - 1)) << (r - a))


def check(f, support, stats):
    n = f.bit_length() - 1
    powers = orbit(f)
    r = len(powers)
    divs = divisors(r)
    primes = [p for p in divs if len(divisors(p)) == 2]
    basis = [0]
    m = 1
    groups = set()
    for p in primes:
        next_m = lcm(m, degree(p))
        basis = [(b + i * (r // p)) % r
                 for b in basis for i in range(next_m // m)]
        m = next_m
        group = tuple(a for a in support if a % p == 0)
        assert 0 < len(group) < len(support)
        groups.add(group)
    assert m == n and len(basis) == rank(powers[i] for i in basis) == n
    for q in divs:
        assert len({b % q for b in basis}) <= degree(q)
        stats["projections"] += 1

    words = trace_words(f, powers)
    full = (1 << r) - 1
    for word in words[1:]:
        covered = 0
        for b in basis:
            covered |= translate(word, b, r)
        assert covered == full
        stats["words"] += 1
    for group in groups:
        for k in range(n):
            h = pow(2, k, r)
            taps = {e: e*h % r for e in support}
            factor = 0
            for a in group:
                factor ^= powers[taps[a]]
            assert factor
            for c, word in enumerate(words[1:], 1):
                changed = words[multiply(c, factor, f)]
                assert changed
                sides = [0, 0]
                unions = [0, 0]
                for e, shift in taps.items():
                    bitset = translate(word, shift, r)
                    side = int(e in group)
                    sides[side] ^= bitset
                    unions[side] |= bitset
                assert sides[0] == changed == sides[1]
                assert changed & ~(unions[0] & unions[1]) == 0
                stats["changes"] += 1
    stats["polynomials"] += 1
    stats["several groups"] += len(groups) > 1
    stats["repeated prime"] += any(r % (p*p) == 0 for p in primes)


def census():
    stats = Counter()
    for f in irreducibles(10):
        support = [i for i in range(f.bit_length()) if (f >> i) & 1]
        if len(support) < 3 or gcd(*support) != 1:
            continue
        check(f, support, stats)
    assert stats == {"changes": 2146278, "words": 140581, "projections": 1130,
                     "polynomials": 223, "several groups": 117, "repeated prime": 6}
    print(stats)


if __name__ == "__main__":
    census()
