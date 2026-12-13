"""Check the shifted divisor sums and energy bound on small binary fields."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd


def powers(mask):
    size = 1 << (mask.bit_length() - 1)
    x = 1
    table = []
    for _ in range(size - 1):
        table.append(x)
        x <<= 1
        if x >= size:
            x ^= mask
    assert x == 1 and len(set(table)) == size - 1
    return table


def mobius(d):
    sign = 1
    for p in range(2, d + 1):
        if d % p == 0:
            d //= p
            if d % p == 0:
                return 0
            sign *= -1
    return sign


def energy(values):
    pairs = Counter(a ^ b for a in values for b in values)
    return sum(count**2 for count in pairs.values())


def check_energy(table, N):
    values = table[:3*N]
    total = sum(energy(values[r::d]) for d in range(1, 2*N + 1) for r in range(d))
    # Each nonconstant quadruple is counted for divisors of any nonzero gap.
    bound = max(sum(k % d == 0 for d in range(1, 2*N + 1)) for k in range(1, 3*N))
    assert total <= bound * (energy(values) - len(values)) + 2*N * len(values)
    return total


def shifted_count(table, n, u, start, stop, pattern):
    target = table[u] ^ table[n+u]
    total = 0
    for d in range(1, n + 1):
        if n % d or (pattern and d % 2 == 0):
            continue
        values = [(b, table[b]) for b in range(start, stop) if (b-u) % d == 0]
        sets = [{v for b, v in values if not pattern or b % 2 == pattern[i]}
                for i in range(3)]
        total += mobius(d) * sum((target ^ a ^ b) in sets[2]
                                 for a in sets[0] for b in sets[1])
    return total


def check_counts(table, N, L):
    checked = 0
    for n in range(N, 2*N):
        M = N + (n-N)//L * L
        target = 1 ^ table[n]
        counts = Counter()
        for a, b, c in product(range(1, n), repeat=3):
            if table[a] ^ table[b] ^ table[c] == target and gcd(a, b, c, n) == 1:
                counts[()] += 1
                counts[a % 2, b % 2, c % 2] += 1
        patterns = [()] + [p for p in product(range(2), repeat=3) if n % 2 or any(p)]
        for u in range(0, L, 2):
            for pattern in patterns:
                def count(lo, hi):
                    return shifted_count(table, n, u, lo+1, hi, pattern)

                assert count(L, M) <= count(u, n+u) == counts[pattern] <= count(0, M+2*L)
                checked += 1
    return checked


def census(table, n):
    logs = {v: i for i, v in enumerate(table[:n])}
    total = squarefree_pattern = 0
    for a in range(1, n):
        for b in range(a+1, n):
            c = logs.get(1 ^ table[n] ^ table[a] ^ table[b], 0)
            if c <= b or gcd(a, b, c, n) != 1:
                continue
            taps = (0, a, b, c, n)
            if len({i+j for i, j in combinations_with_replacement(taps, 2)}) == 15:
                total += 1
                squarefree_pattern += sum(i % 2 for i in taps) in (1, 4)
    return total, squarefree_pattern


if __name__ == "__main__":
    for N, mask, step in [(20, 0x83, 1), (24, 0x11D, 3), (32, 0x11D, 1)]:
        base = powers(mask)
        order = len(base) // gcd(step, len(base))
        assert order > 3*N
        table = [base[i*step % len(base)] for i in range(order)]
        print(N, order, check_energy(table, N), check_counts(table, N, 6))
    for n in (1228, 1229, 1230):
        print(n, census(powers(0x8003), n))
