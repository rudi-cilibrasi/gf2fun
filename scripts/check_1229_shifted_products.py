"""Check cyclic product restrictions, the four known primes and the list counts."""
from itertools import combinations, product
from math import comb, gcd

from check_1229_order_358111 import FLOOR
from check_degree_1229 import GROUP, N, PRIMES


def independent(s, n):
    return all((i+1) % n not in s for i in s)


def tiled(s, n):
    """Check cyclic concatenation of 10, 1100, 110100 and padding zeros."""
    for i in s:
        if (i+1) % n not in s:
            continue
        if (i+2) % n in s:
            return False
        if (i+3) % n in s and ((i+4) % n in s or (i+5) % n in s):
            return False
    return True


def split_both(p, q, n, k):
    # Cut the step-two cycle at an empty position.
    gap = next(i for i in range(n) if i not in p | q)
    order = [(gap+2*j) % n for j in range(1, n)]
    a = [i for i in order if i in p]
    b = [i for i in order if i in q]
    u, v = k-len(q), k-len(p)
    if not v:
        return set(a[-u:]) if u else set(), set()
    if order.index(a[u-1]) > order.index(b[v-1]):
        q_split, p_split = split_both(q, p, n, k)
        return p_split, q_split
    end = order.index(a[u-1])+1
    while end < len(order) and order[end] in p:
        end += 1
    left = [i for i in order[:end] if i in p]
    right = [i for i in order[end+1:] if i in q]
    assert len(right) >= v
    return set(left[-u:]), set(right[-v:])


def capacity(p, q, n):
    return sum(1+int((i-4) % n in p) for i in q if (i-2) % n in p)


def construct(p, q, n, k):
    """Input signs are indexed in order of increasing binary place."""
    p, q = set(p), set(q)
    assert not p & q and independent(p | q, n)
    if len(p) < len(q):
        p, q = q, p
    assert len(p)+len(q) <= 2*k <= 2*n
    if len(p)+len(q) < (5*k+2)//3 or len(p)-capacity(p, q, n) > k:
        return None
    delta = sum(1 << i for i in p)-sum(1 << i for i in q)
    excess = max(0, len(p)-k)
    b_source = q.copy()
    moves = set()
    for i in sorted(q):
        if excess and (i-2) % n in p:
            length = min(excess, 1+int((i-4) % n in p))
            block = {(i-2*j) % n for j in range(length+1)}
            p -= block
            b_source |= block
            moves |= block-{(i-2*length) % n}
            excess -= length
    assert not excess
    if moves:
        # Exchange blocks have already increased the negative count.
        split = set()
        while len(b_source)+len(split) < k:
            i = next(i for i in p-split if (i+2) % n not in p-split)
            split.add(i)
        other = set()
    else:
        split, other = split_both(p, q, n, k)
    a = (p-split) | {(i+1) % n for i in split} | other
    b_source |= split
    assert not (moves and other)
    step = -1 if moves else 1
    moves |= other
    b = (b_source-moves) | {(i+step) % n for i in moves}
    assert independent(a, n) and independent(b_source, n) and tiled(b, n)
    assert len(a) == len(b) == len(b_source) == k and not a & b
    assert (sum(1 << i for i in a)-sum(1 << i for i in b)-delta) % (2**n-1) == 0
    return a, b


def sizes(n, k):
    a, rem = divmod(n*comb(n-k-1, k-1), k)
    assert rem == 0
    b = 0
    for short in range(k//2+1):
        for long in range((k-2*short)//3+1):
            blocks = k-short-2*long
            count = (n*comb(blocks, short)*comb(blocks-short, long)
                     * comb(n-2*k+blocks-1, blocks-1))
            total, rem = divmod(count, blocks)
            assert rem == 0
            b += total
    return a, b


def small():
    successes = 0
    for n in range(3, 20, 2):
        for k in range(1, (n-1)//2+1):
            source = [set(s) for s in combinations(range(n), k) if independent(s, n)]
            accepted = sum(tiled(s, n) for s in combinations(range(n), k))
            assert sizes(n, k) == (len(source), accepted)
            for s in source:
                for bits in product(range(2), repeat=k):
                    p = {i for i, d in zip(s, bits) if d}
                    for rank in range((k+1)//2, 3*k//5+1):
                        successes += construct(p, s-p, n, rank) is not None
    print(successes, "small constructions")


def main():
    small()
    for prime, j in zip(PRIMES, (1, 11, 1, 1), strict=True):
        p, q = set(), set()
        for i in range(N):
            x = j*pow(2, i, prime) % prime
            if prime < 6*x < 2*prime:
                p.add((N-2-i) % N)
            if 4*prime < 6*x < 5*prime:
                q.add((N-2-i) % N)
        a, b = construct(p, q, N, 199)
        delta = sum(1 << i for i in a)-sum(1 << i for i in b)
        assert gcd(delta, GROUP) == GROUP//prime
    a, b = sizes(N, 199)
    assert b % N == 0 and 2**761 < a+b//N < 2**762
    assert 492694*(a+b//N) < comb(N, 199)
    witnesses = (2718*FLOOR-10**7)//(2*10**7)
    assert witnesses > 497*10**15 and witnesses*35 > N*14*10**15
    print("Four known primes passed. List size below 2^762.")


if __name__ == "__main__":
    main()
