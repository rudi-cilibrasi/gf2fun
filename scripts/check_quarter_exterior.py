"""Exhaustive checks of equal-size differences of disjoint binary masks."""
from collections import Counter
from math import comb


def construct(n, v):
    m = (1 << n)-1
    b = v.bit_count()
    rotations = [(v >> i) | ((v << (n-i)) & m) for i in range(n)]
    counts = [(x & ((1 << b)-1)).bit_count() for x in rotations]
    q = max(counts)
    split = b if min(counts) < q else b-1
    i = next(i for i,x in enumerate(rotations)
             if counts[i] == q and x & 1 and not (x >> split) & 1)
    high, low = divmod(rotations[i], 1 << split)
    x, y = (high+1) << split, (1 << split)-low
    assert x <= m and y <= m and not x & y
    assert x.bit_count() == b-q+1 and y.bit_count() == split-q+1
    assert max(x.bit_count(), y.bit_count()) <= n//4+1
    assert ((x-y) << i) % m == v


def differences(n):
    m = (1 << n)-1
    sets = [set() for _ in range(n//2+1)]
    count = Counter()
    for x in range(1, m):
        y = m ^ x
        r = x.bit_count()
        while y:
            if y.bit_count() == r:
                sets[r].add((x-y) % m)
                count[r] += 1
            y = (y-1) & (m ^ x)
    k, u = n//4+1, (n+2)//3
    for r in range(1, n//2+1):
        assert count[r] == comb(n, r)*comb(n-r, r)
        if r >= k:
            assert sets[r] == {v for v in range(1, m) if r <= v.bit_count() <= n-r}
        if n % 2 == 0:
            assert (m//3 in sets[r]) == (r >= k)
        if n % 3 == 0 and n >= 6 and r > u:
            assert not any(j*(m//7) in sets[r] for j in range(1,7))
    for e in range(1, m):
        if m % e == 0:
            for r in range(k, u+1):
                assert any(v in sets[r] for v in range(e, m, e))
    return sum(count.values())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    total = sum(differences(n) for n in range(3, 14))
    masks = 0
    for n in range(3, 17):
        for v in range(1, (1 << n)-1):
            construct(n, v)
            masks += 1
    print(total, "ordered disjoint pairs and", masks, "mask constructions.")
