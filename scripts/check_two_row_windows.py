"""Check the half-window construction for square trinomial rows."""

from collections import Counter
from math import gcd

from check_sparse_trace_spacing import poly_gcd, remainder
from check_two_row_sections import sections


def window(x, taps, c, start, scale=1):
    """Multiply on the circle, dilate indices, read a half window."""
    p = 0
    for i in taps:
        p ^= x << i
    p = remainder(p, (1 << c) | 1)
    if scale == 2:
        p = sum(((p >> i) & 1) << (2*i % c) for i in range(c))
    return ((p | (p << c)) >> start) & ((1 << (c//2))-1)


def check_shape(taps, c):
    m = c//2
    basis = [1 << j for j in range(m)]

    def read(x, i):
        return window(x, taps, c, i)

    if taps[-1] <= m:
        for x in basis:
            assert read(x, m+1) < x
        return "short arc"

    _, s, b = taps
    r = c-b
    if r < m:
        assert max(r, b-s) <= s < m
        mask = (1 << s)-1
        for x in basis:
            z = (x & mask) ^ (x >> s)
            for i in (m-r, m-r+1):
                periodic = (z | z << s | z << (2*s)) >> i
                assert read(x, i) == periodic & ((1 << m)-1)
        # Each block advances the accumulated shift by one mod s.
        moves = [m-r]*(s-1) + [m-r+1]
        alive = mask
        for i in moves*s:
            alive = ((alive | alive << s) >> i) & mask
            alive &= ~((1 << (m-s))-1)
        assert alive == 0
        return "periodic fold"

    if s < m:
        assert 2*s > m
        for x in basis:
            assert read(read(x, 0), 0) == x
            assert read(read(x, 0), 1) == (x >> 1) | (((x >> (m-s)) & 1) << (m-1))
            for _ in range(m-s):
                x = read(read(x, 0), 1)
            # On periodic words, clear the tail and rotate one place.
            for _ in range(s):
                assert x >> s == x & ((1 << (m-s))-1)
                x = read(x, 0)
                assert x >> s == 0
                for _ in range(s+1):
                    x = read(read(x, 0), 1)
            assert x == 0
        return "one maximal gap"

    assert m >= 2
    for x in basis:
        assert read(x, 1) == (x >> 1) | ((x & 1) << (m-1))
        y = read(x, 2)
        for _ in range(m-2):
            y = read(y, 1)
        assert y == x ^ ((x & 1) << 1)
    assert window(1, taps, c, 2, 2) == 0
    return "two maximal gaps"


def check():
    stats = Counter()
    for c in range(3, 102, 2):
        m = c//2
        shapes = set()
        expected = set()
        # Canonical shapes up to rotations and reflection.
        for s in range(1, c):
            for b in range(s+1, c):
                if poly_gcd(1 | (1 << s) | (1 << b), 1 | (1 << c)) != 1:
                    continue
                gaps = tuple(sorted((s, b-s, c-b)))
                expected.add(gaps)
                if c-b > m:
                    if s > b-s:
                        continue
                elif c-b == m:
                    if s < b-s:
                        continue
                elif not b-s <= c-b <= s < m:
                    continue
                assert gaps not in shapes
                shapes.add(gaps)
                stats[check_shape((0, s, b), c)] += 1
        assert shapes == expected
        stats[check_shape((0,), c)] += 1

    # Check the reduction to windows directly using original A sections.
    for b in range(4, 31, 2):
        for a in range(2, b, 2):
            for c in range(3, 32, 2):
                if gcd(a, b, c) != 1:
                    continue
                B = 1 | (1 << c)
                for j in range(c//2):
                    p = 1 << (2*j+1)
                    product = remainder(list(sections(p, (0, a, b)))[1], B)
                    for start in (0, c//2, c-1):
                        rotated = remainder(product << ((-start) % c), B)
                        shifted = remainder(sum(((rotated >> i) & 1) << (2*i+1)
                                                for i in range(c)), B)
                        out = list(sections(shifted, (0,)))[1]
                        assert out == window(1 << j, (0, a//2, b//2), c, start)
                stats["section triples"] += 1
    print(stats)


if __name__ == "__main__":
    check()
