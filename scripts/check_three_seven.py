"""Verify the five-column residue sieve and the small scalar order exception."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, permutations, product
from math import comb

ASSIGNMENTS = sorted(set(permutations((0, 0, 1, 1, 2))))


def classify(x, y):
    blocks = defaultdict(list)
    for p in ASSIGNMENTS:
        a, b, c = (pow(30, k, 49) for k in p[2:])
        blocks[(a + b*x + c*y) % 49].append((p.index(2), a, b, c))
    forced = []
    for block in blocks.values():
        if len(block) == 1 or (len(block) == 2 and block[0][0] != block[1][0]):
            return "excluded"
        if len(block) <= 3:
            for u, v in zip(block, block[1:]):
                forced.append(tuple(a-b for a, b in zip(u[1:], v[1:])))
    if x == y == 0:
        return "four"
    if x == 0:
        assert any(a == c == 0 and b % 7 for a, b, c in forced)
        return "zero"
    assert any((b*f-c*e) % 7 for a, b, c in forced for d, e, f in forced)
    if x == y == 1:
        assert all((a+b+c) % 49 == 0 for a, b, c in forced)
        return "equal"
    assert (x, y) == (18, 30)
    # A relation in 1,H,H^2 is exact if all three coefficients agree.
    # Here each row is a difference of two sums of three roots of unity.
    for block in blocks.values():
        if len(block) <= 3:
            assert len({tuple(sorted((a, b*18 % 49, c*30 % 49)))
                        for _, a, b, c in block}) == 1
    return "orbit"


# Successive powers of X modulo X^3 + X + 1.
POWERS = (1, 2, 4, 3, 6, 7, 5)


def mul(*xs):
    if 0 in xs:
        return 0
    return POWERS[sum(POWERS.index(x) for x in xs) % 7]


def square(x):
    return mul(x, x)


def compatible(columns):
    def minor(a, b):
        return (mul(columns[a][0], columns[b][1])
                ^ mul(columns[a][1], columns[b][0]))

    sums = defaultdict(int)
    for p in ASSIGNMENTS:
        (a, b), (c, d), (e,) = ([i for i in range(5) if p[i] == j] for j in range(3))
        key = tuple(sorted((p[i]+i-2) % 3 for i in range(2, 5)))
        factor = mul(minor(a, b), square(minor(c, d)))
        for j in range(2):
            sums[key, j] ^= mul(factor, square(square(columns[e][j])))
    return not any(sums.values())


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert pow(2, 49, 49) == 30 and pow(30, 2, 49) == 18
    counts = Counter(classify(x, y) for x, y in combinations_with_replacement(range(49), 2))
    print(counts)
    assert counts == dict(excluded=1174, four=1, zero=48, equal=1, orbit=1)
    assert not any((2**81-1) % a == 0 for a in range(comb(29, 3), 81*49+1))
    assert len({(a+b+c) % 49 for a, b, c in
                combinations_with_replacement((1, 30, 18), 3)}) == 10
    survivors = 0
    for r in permutations(POWERS, 3):
        for u, v in product(POWERS, repeat=2):
            columns = [(1, 0), (0, 1)] + [(m, mul(m, x)) for m, x in zip((1, u, v), r)]
            if compatible(columns):
                assert u == v == 1 and r[1:] == (square(r[0]), square(r[1]))
                survivors += 1
    print("Conjugate triples:", survivors)
    assert survivors == 6


if __name__ == "__main__":
    main()
