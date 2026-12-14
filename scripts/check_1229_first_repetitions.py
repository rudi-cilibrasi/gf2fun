"""Count all repeated exterior eigenvalues at the first collision rank."""
from collections import Counter
from functools import reduce
from itertools import product
from operator import and_, or_

from check_degree_1229 import GROUP, N


def merge(old, new):
    """Keep minimum paths, taking union and intersection of their plus masks."""
    if old is None or new[0] < old[0]:
        return new
    if old[0] < new[0]:
        return old
    w, u, v, counts = old
    _, x, y, hist = new
    return w, u | x, v & y, counts+hist


def paths(r, n=N):
    assert 0 < r < (1 << n)-1
    states = {(c, c): (0, 0, 0, Counter({0: 1})) for c in (0, 1)}
    for i in range(n):
        out = {}
        for (a, c), (w, u, v, counts) in states.items():
            for b in (0, 1):
                digit = (r >> i & 1)+c-2*b
                if abs(digit) > 1:
                    continue
                mask = (digit == 1) << i
                hist = Counter({j+(digit == 1): m for j, m in counts.items()})
                new = w+abs(digit), u | mask, v | mask, hist
                out[a, b] = merge(out.get((a, b)), new)
        states = out
    return merge(states[0, 0], states[1, 1])


def census(p, k, expected):
    assert GROUP % p == 0
    seen = set()
    reps = []
    for j in range(1, p):
        if j in seen:
            continue
        orbit = [j*pow(2, i, p) % p for i in range(N)]
        both = set(orbit) | {p-x for x in orbit}
        assert len(both) == 2*N and not seen & both
        seen.update(both)
        w = sum(p < 6*x < 2*p or 4*p < 6*x < 5*p for x in orbit)
        assert w >= 2*k
        if w == 2*k:
            reps.append(j)
    assert len(seen) == p-1 and reps == list(expected)
    masks = {}
    for j in reps:
        for a in (j, p-j):
            w, u, v, counts = paths(a*(GROUP//p))
            assert w == 2*k and counts[k] == expected[j] > 0
            assert not v & ~u and v.bit_count() <= k <= u.bit_count()
            masks[a] = u, v
    # If a positive mask is shared it must contain both mandatory sets
    # and be contained in both possible sets. Fix the rotation of the first.
    for a, (u, v) in masks.items():
        for b, (x, y) in masks.items():
            for i in range(N):
                if a != b or i:
                    assert v & ~x or y & ~u
                x, y = 2*x % GROUP, 2*y % GROUP
    total = N*sum(expected.values())
    print("Index", p, "rank", k, "double eigenvalues", total)
    return total


def small():
    for n in range(2, 10):
        group = (1 << n)-1
        words = [[] for _ in range(group)]
        for d in product((-1, 0, 1), repeat=n):
            r = sum(x << i for i, x in enumerate(d)) % group
            mask = sum((x == 1) << i for i, x in enumerate(d))
            words[r].append((sum(map(abs, d)), mask))
        for r in range(1, group):
            w = min(x[0] for x in words[r])
            masks = [m for a, m in words[r] if a == w]
            hist = Counter(m.bit_count() for m in masks)
            assert paths(r, n) == (w, reduce(or_, masks), reduce(and_, masks), hist)


def verify():
    small()
    assert census(46703, 198, {
        11: 280184022692957411928848676,
        25: 525205396810990695342219783,
    }) == 989823596570352223836143136111
    assert census(36871, 195, {
        1: 4813430271337242688148095151599,
    }) == 5915705803473471263734008941315171


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    verify()
