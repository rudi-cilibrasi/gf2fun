"""Verify the section census and compare it to direct bivariate multiplication."""

from collections import Counter
from math import gcd, log
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from check_sparse_trace_spacing import poly_gcd


def sections(p, taps):
    product = 0
    for i in taps:
        product ^= p << i
    for parity in (0, 1):
        result = 0
        for j in range(parity, product.bit_length(), 2):
            result |= ((product >> j) & 1) << (j // 2)
        yield result


def small(a, b, c):
    size = 1 << max(b, c)
    rows = [(0, a, b), (0, c)]
    edges = [list(sections(p, rows[0])) + list(sections(p, rows[1]))
             for p in range(size)]
    if b == 2 and c <= 2:
        matrix = [[edges[p].count(q) for q in (1, 2, 3)] for p in (1, 2, 3)]
        expected = ([[3, 0, 1], [1, 2, 1], [1, 1, 1]] if c == 1 else
                    [[1, 0, 2], [0, 1, 2], [1, 1, 2]])
        assert matrix == expected

    # Ordinary products in GF(2)[T,Y] with disjoint bit ranges for Y.
    stride = 32 * max(b, c) + 1
    support = list(rows[0]) + [stride + e for e in rows[1]]
    power = 1
    counts = [p.bit_count() for p in range(size)]
    for exponent in range(1, 32):
        new = 0
        for shift in support:
            new ^= power << shift
        power = new
        if exponent & (exponent + 1) == 0:
            counts = [sum(counts[q] for q in edges[p]) for p in range(size)]
            assert counts[1] == power.bit_count()

    reached = {0}
    radius = 0
    while len(reached) < size:
        larger = reached | {p for p, out in enumerate(edges) if reached.intersection(out)}
        if larger == reached:
            return -1
        reached = larger
        radius += 1
    return radius


def verify():
    for value, target in ((2 + 3**0.5, 2.111150), ((3 + 17**0.5)/2, 2.201192)):
        assert round(log(value)/log(value/2), 6) == target
    with TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / "sections")
        run(["g++", "-std=c++17", "-O3", "-fopenmp",
             str(Path(__file__).with_suffix(".cpp")), "-o", binary], check=True)
        output = check_output([binary], text=True)
    print(output, end="")
    census = [tuple(map(int, row.split())) for row in output.splitlines()]
    assert [r[0] for r in census] == list(range(2, 21))
    assert sum(r[1] for r in census) == 2873 and sum(r[2] for r in census) == 82
    assert max(r[3] for r in census) == 15
    for d, total, failures, longest in census:
        radii = Counter()
        for b in range(2, d+1):
            for a in range(1, b):
                for c in range(1, d+1):
                    if max(b, c) != d or gcd(a, b, c) != 1:
                        continue
                    if poly_gcd(1 + (1 << a) + (1 << b), 1 + (1 << c)) > 1:
                        continue
                    obstruction = b == c and b % 2 == 1
                    radius = -1 if obstruction else 0
                    if d <= 8:
                        radius = small(a, b, c)
                        assert (radius == -1) == obstruction
                    radii[radius] += 1
        assert (sum(radii.values()), radii[-1]) == (total, failures)
        if d <= 8:
            assert max(radii) == longest


if __name__ == "__main__":
    verify()
