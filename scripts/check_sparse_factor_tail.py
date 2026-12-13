"""Exhaust the shifted cube construction and factor incidences in small degrees."""

from collections import Counter, defaultdict
from itertools import combinations
from math import ceil, log2


def remainder(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length() - g.bit_length())
    return f


def irreducibles(limit):
    found = []
    for d in range(1, limit + 1):
        for f in range((1 << d) + 1, 2 << d, 2):
            if all(remainder(f, g) for g in found if 2 * (g.bit_length() - 1) <= d):
                found.append(f)
                yield f


def orbit(f):
    powers = [1]
    while (value := remainder(powers[-1] << 1, f)) != 1:
        powers.append(value)
    return powers


def check_edges(f, powers, d):
    m = len(powers)
    tested = 0
    for length in sorted({d, (m + d) // 2, m}):
        groups = defaultdict(list)
        for i, j in combinations(range(length), 2):
            groups[powers[i] ^ powers[j]].append((i, j))
        b = ceil((length + d - 1) / d)
        v = min(m, length + d - 1)
        for t, pairs in groups.items():
            directions = [remainder(t << r, f) for r in range(d)]
            edges = set()
            for i, j in pairs:
                for r in range(d):
                    a, c = powers[(i + r) % m], powers[(j + r) % m]
                    assert a ^ c == directions[r]
                    edges.add(tuple(sorted((a, c))))
            assert len(edges) == d * len(pairs)
            assert len(edges) <= log2(8 * b) * (v - min(v/2, 2*b)) + 1e-9
            tested += 1
    return tested


def check_multiples(f, powers, n):
    d, m = f.bit_length() - 1, len(powers)
    target = 1 ^ powers[n % m]
    taps = [powers[j % m] for j in range(1, n)]
    counts = Counter(a ^ b for a in taps for b in taps)
    ordered = sum(counts[target ^ c] for c in taps)
    length = min(m, n)
    b = ceil((length + d - 1) / d)
    repeats = ceil(n / length)
    pair_bound = repeats**2 * 2 * (length + d - 1) * log2(8*b) / d
    assert ordered <= (n-1) * pair_bound + (n-1) * repeats**2
    masks = [1 << j for j in range(1, n)]
    actual = sum(remainder((1 << n) | 1 | a | b | c, f) == 0
                 for a, b, c in combinations(masks, 3))
    # Ordered triples with two or more equal entries have the third fixed.
    degenerate = taps.count(target) * (3 * len(taps) - 2)
    assert ordered == 6 * actual + degenerate
    return actual


if __name__ == "__main__":
    tests = low = high = tail = 0
    for f in irreducibles(12):
        d = f.bit_length() - 1
        powers = orbit(f)
        m = len(powers)
        if d <= 8:
            tests += check_edges(f, powers, d)
        for n in range(max(4, d), 19):
            count = check_multiples(f, powers, n)
            if m <= n:
                low += count
            else:
                high += count
            if m*m <= d**3:
                tail += count
    assert (tests, low, high, tail) == (21982, 2050, 2996, 279)
    print(f"{tests} nonempty pair groups, {low} incidences m <= n, "
          f"{high} incidences m > n, {tail} incidences m^2 <= d^3")
