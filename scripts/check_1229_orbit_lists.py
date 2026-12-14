"""Check the orbit-list reduction from the 198 versus 199 certificate."""
from math import comb, gcd

from check_1229_shifted_products import independent, sizes, tiled
from check_1229_signed_395 import GROUP, N, known_words


def block_counts(d, s, long, slack):
    assert 0 < d and 0 <= long <= s and s+long >= d+slack
    y = 0 if s >= d else min(long, d//2)
    x = d-2*y
    assert x >= 0 and x+y <= s and y <= long
    assert not y or y > slack or x <= 1
    return x, y


def terminal(source, quota):
    assert 0 <= quota <= len(source)
    chosen = set()
    for _ in range(quota):
        chosen.add(next(i for i in source-chosen if (i+2) % N not in source-chosen))
    return chosen


def construct(word, t=209, k=188, limit=199):
    p, q = ({i for i, x in enumerate(word) if x == s} for s in (1, -1))
    if len(p) < len(q):
        p, q = q, p
    assert independent(p | q, N) and t < len(p)+len(q) <= t+k
    if len(p) <= t:
        moves = terminal(q, t-len(p))
        a = p | moves
        b = (q-moves) | {(i+1) % N for i in moves}
        assert 1 <= len(b) <= (t+k)//2 and independent(b, N)
    else:
        short = {i for i in q if (i-2) % N in p}
        long = {i for i in short if (i-4) % N in p}
        x, y = block_counts(len(p)-t, len(short), len(long), t-limit)
        use = set(sorted(long)[:y])
        for j in use | set(sorted(short-use)[:x]):
            i = (j-(4 if j in use else 2)) % N
            p.remove(i)
            q.remove(j)
            q.update((i, (i+1) % N))
            if j in use:
                p.remove((i+2) % N)
                q.add((i+3) % N)
        moves = terminal(p, k-len(q))
        a = (p-moves) | {(i+1) % N for i in moves}
        b = q | moves
        assert len(b) == k and tiled(b, N)
        assert sum((i+1) % N in b for i in b) == x+y
        assert sum((i+1) % N in b and (i+3) % N in b for i in b) == y
    assert len(a) == t and independent(a, N) and not a & b
    original = sum(d << i for i, d in enumerate(word))
    diff = sum(1 << i for i in a)-sum(1 << i for i in b)
    assert diff % GROUP in (original % GROUP, -original % GROUP)
    return a, b


def count(t, k, limit):
    def necklaces(weight, x=0, y=0):
        blocks = weight-x-2*y
        choices = comb(blocks, x)*comb(blocks-x, y)*comb(N-2*weight+blocks-1, blocks-1)
        q, rem = divmod(choices, blocks)
        assert rem == 0
        return q

    a = necklaces(t)
    b = sum(necklaces(i) for i in range(1, (t+k)//2+1))
    b += sum(necklaces(k, x, y) for x in range(k//2+1) for y in range((k-2*x)//3+1)
             if x+y and (not y or y > t-limit or x <= 1))
    return a+b


def verify():
    for s in range(199):
        for long in range(s+1):
            for d in range(1, min(188, s+long-10)+1):
                block_counts(d, s, long, 10)
    for prime, word in known_words():
        a, b = construct(word)
        assert gcd(sum(1 << i for i in a)-sum(1 << i for i in b), GROUP) == GROUP//prime
    total = count(209, 188, 199)
    old_a, old_b = sizes(N, 199)
    assert 2**732 < total < 2**733
    assert old_a+old_b//N > 397799649*total
    print("Orbit lists fit below 2^733. Reduction factor", (old_a+old_b//N)//total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    verify()
