"""Exact rational checks for the uniform lower bound on trinomial powers."""

from fractions import Fraction as F


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def upper_root(x):
    # Bracket the positive hundredth root by rationals.
    lo, hi = F(0), F(2)
    require(0 < x <= hi**100, "root range")
    for _ in range(32):
        mid = (lo + hi)/2
        if mid**100 < x:
            lo = mid
        else:
            hi = mid
    require(lo**100 < x <= hi**100, "bracket")
    return hi


def multiply(x, y):
    out = 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        y >>= 1
    return out


def children(x):
    halves = [0, 0]
    while x:
        i = x.bit_length() - 1
        halves[i % 2] |= 1 << (i//2)
        x ^= 1 << i
    return [half for half in halves if half]


def check_table():
    # Independent finite regression covering all three types.
    counts = {100: 0, 128: 0, 138: 0}
    for b in range(3, 12, 2):
        h = 1 + (1 << b)
        for a in range(1, 2*b, 2):
            if a == b:
                continue
            d = 1 + (1 << a) + (1 << (2*b))

            def type_a(p):
                return len(children(p)) == 1 or len(children(multiply(p, d))) == 1

            def reward(p):
                if type_a(p):
                    return 100
                q = 0
                while p.bit_length() > b:
                    shift = p.bit_length()-1-b
                    q ^= 1 << shift
                    p ^= h << shift
                return 138 if not p and type_a(q) else 128

            for p in range(1, 1 << 10):
                v = reward(p)
                counts[v] += 1
                l, u = sorted(sum(reward(c) for c in children(f)) for f in (p, multiply(p, d)))
                left, right = {100: (100, 238), 128: (200, 200), 138: (200, 228)}[v]
                require(l >= left and u >= right, "section table")
    require(all(counts.values()), "type coverage")
    print("Section tests by reward in hundredths", counts)


def main():
    check_table()
    rate, ordinary, special = F(154, 100), F(128, 100), F(138, 100)
    cases = [(1, 1, 1+special), (ordinary, 2, 2), (special, 2, 1+ordinary)]
    require(2*ordinary >= 1+special and 1 < ordinary < special < 2, "reward order")
    for reward, left, right in cases:
        bound = (upper_root(rate*reward/left) + upper_root(rate*reward/right))/2
        require(bound < F(999999, 1000000), "moment contraction")
    require(rate**100000 > 2**62293, "logarithm bound")

    # Outside the odd-b hypothesis a pointwise comparison can fail.
    def fifth(a, b):
        bits = 0
        for i in (0, a, b):
            for j in (0, a, b):
                bits ^= 1 << (i+4*j)
        return bits.bit_count()

    require(fifth(1, 2) == 9 and fifth(1, 4) == 7, "fifth power")
    print("All three negative-moment bounds verified. log2(1.54) > 0.62293.")


if __name__ == "__main__":
    main()
