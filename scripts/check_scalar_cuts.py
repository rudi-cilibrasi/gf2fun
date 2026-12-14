"""Finite row assignments for the order-prime cut theorem."""

from collections import Counter
from itertools import combinations_with_replacement, permutations


def test(q, length, steps):
    checked = Counter()
    for size in range(2, min(length, 4) + 1):
        for mult in combinations_with_replacement(range(1, length), size):
            if sum(mult) != length:
                continue
            labels = tuple(i for i, m in enumerate(mult) for _ in range(m))
            orders = sorted(set(permutations(labels)))
            # Use consecutive blocks even though some other minors also work.
            blocks = [i for i, order in enumerate(orders)
                      if sum(a != b for a, b in zip(order, order[1:])) == size-1]
            weights = []
            for step in steps:
                rows = [pow(2, step*i, q) for i in range(length)]
                weights.append([tuple(sum(w for w, j in zip(rows, order) if j == k) % q
                                      for k in range(1, size)) for order in orders])
            for rest in permutations(range(2, q), size-2):
                # Translation and scaling of the labels preserve collisions.
                residues = (1, *rest)
                for step, matrix in zip(steps, weights):
                    sums = [sum(x*y for x, y in zip(row, residues)) % q for row in matrix]
                    counts = Counter(sums)
                    if any(counts[sums[i]] == 1 for i in blocks):
                        checked[step] += 1
                        break
                else:
                    raise ValueError((q, mult, residues))
    print(q, length, dict(checked))


if __name__ == '__main__':
    test(7, 3, (1,))
    test(23, 5, (1, 2, 3))
    for n in (2, 3, 4):
        test(31, n, (1, 2, 3, 4))
