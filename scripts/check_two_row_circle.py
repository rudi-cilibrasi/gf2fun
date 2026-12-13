"""Check the two-row circle update proof independently of the width census."""

from collections import Counter, deque
from math import gcd

from check_sparse_trace_spacing import poly_gcd, remainder
from check_two_row_sections import sections


def polynomial_maps(a, b, c):
    A, B = 1 | 1 << a | 1 << b, 1 | 1 << c
    # B sections return a polynomial of degree < b to its remainder mod B.
    length = 2
    while length < b or length % c != 1:
        length *= 2
    for i in range(b):
        p = 1 << i
        for _ in range(length.bit_length() - 1):
            p = list(sections(p, (0, c)))[1]
        assert p == remainder(1 << i, B)

    if b % c == 0:
        # Send each nonzero monomial to the all-ones vector.
        for i in range(c):
            x = 1 << i
            for j in range(c-1):
                u = (i+j*a) % c
                x ^= bit(x, u) << ((u+a) % c)
            assert x == (1 << c) - 1
        if a <= b-c:
            image = remainder(x << b, A)
        else:
            image = x ^ (x << (b-a))
            assert remainder(image << a, A) == x
        assert image and image.bit_length() <= b and not remainder(image, B)

    # Compare both elementary maps on a basis with their lifted versions.
    for i in range(c):
        p = 1 << i
        low = remainder(((p ^ ((p & 1) * A)) >> 1) << 1, B)
        high = remainder(remainder(p << (b-c+1), A) << ((c-b-1) % c), B)
        for value, pos, base in ((low, 0, 0), (high, c-1, (c-1-b) % c)):
            expect = p
            if i == pos:
                expect ^= remainder(A << base, B)
            assert value == expect


def bit(x, i):
    return (x >> i) & 1


def rules(a, b, c):
    # Each pair stores the update target and the parity mask for a flip.
    for h in (1, 2):
        for i in range(c):
            j = (i + h*b) % c
            mask = (1 << i) ^ (1 << j) ^ (1 << ((i + h*a) % c))
            yield i, mask
            yield j, mask


def freeze_order(a, b, c):
    g = gcd(b, c)
    order = list(range(g)) + [j*b % c for j in range(1, c//g)]
    for k in range(1, g):
        base = (-k*a) % g
        order.extend((base-j*b) % c for j in range(1, c//g))
    assert sorted(order) == list(range(c))
    return order


def flip_path(x, target, free, moves):
    # Multi-source BFS from the currently legal flips.
    back = {}
    todo = deque()
    for v, mask in moves:
        if v in free and v not in back and (x & mask).bit_count() % 2:
            todo.append(v)
            back[v] = None, mask
    while todo and target not in back:
        u = todo.popleft()
        for v, mask in moves:
            if v in free and v not in back and bit(mask, u):
                back[v] = u, mask
                todo.append(v)
    path = []
    while target is not None:
        u, mask = back[target]
        path.append((target, mask))
        target = u
    return path[::-1]


def zero_product(a, b, c):
    moves = list(rules(a, b, c))
    # Work on the columns of the accumulated map. Previously killed columns
    # stay zero. Each chosen rule acts on all columns at once.
    columns = [1 << j for j in range(c)]
    steps = 0
    for i in range(c):
        free = set(range(c))
        for target in freeze_order(a, b, c):
            if bit(columns[i], target):
                for v, mask in flip_path(columns[i], target, free, moves):
                    assert (columns[i] & mask).bit_count() % 2
                    for j, x in enumerate(columns):
                        if (x & mask).bit_count() % 2:
                            columns[j] ^= 1 << v
                    steps += 1
            assert not bit(columns[i], target)
            free.remove(target)
        assert columns[i] == 0
    assert not any(columns)
    return steps


def check():
    stats = Counter()
    for c in range(3, 24, 2):
        for a in range(c):
            for b in range(1, c):
                if gcd(a, b, c) > 1 or poly_gcd(1 ^ (1 << a) ^ (1 << b), 1 | (1 << c)) > 1:
                    continue
                steps = zero_product(a, b, c)
                stats["circle cases"] += 1
                stats["several cycles"] += gcd(b, c) > 1
                stats["longest product"] = max(stats["longest product"], steps)
    for b in range(4, 25):
        for a in range(1, b):
            for c in range(3, b, 2):
                if a % 2 == b % 2 == 0 or gcd(a, b, c) > 1:
                    continue
                if poly_gcd(1 | 1 << a | 1 << b, 1 | 1 << c) != 1:
                    continue
                polynomial_maps(a, b, c)
                stats["divisible widths"] += b % c == 0
                stats["polynomial cases"] += 1
    print(stats)


if __name__ == "__main__":
    check()
