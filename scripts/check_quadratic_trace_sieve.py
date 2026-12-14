"""Verify the normalized order <= n^2 classification in degrees through 2000 with an optional extension."""

from argparse import ArgumentParser
from math import gcd
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from check_sparse_trace_spacing import split


EXPECTED = {
    (2, 3): [(1,)],
    (3, 7): [(1,)],
    (4, 5): [(1, 2, 3)],
    (4, 15): [(1,)],
    (6, 21): [(1, 2, 4)],
    (8, 17): [(3, 4, 5)],
    (8, 51): [(1, 3, 4)],
    (9, 73): [(1,), (1, 2, 4), (1, 3, 6), (2, 5, 6)],
    (10, 33): [(1, 5, 9), (3, 5, 7)],
    (10, 93): [(1, 3, 8), (2, 4, 5)],
    (11, 89): [(1, 6, 7)],
    (12, 91): [(1, 9, 10)],
    (14, 129): [(5, 7, 9)],
    (18, 219): [(1, 2, 10)],
}


def direct_prefix(f, n):
    # Newton sums from the leading coefficients, without a root representation.
    b = (n - 1) // 2
    traces = []
    for j in range(1, b + 1):
        value = (j & 1) & (f >> (n - j))
        for i in range(1, j):
            value ^= traces[j - i - 1] & (f >> (n - i))
        traces.append(value)
    ones = [j for j in range(1, b + 1, 2) if traces[j - 1]]
    return not ones or ones == list(range(ones[0], b + 1, 2 * ones[0]))


def cross_check(binary):
    lines = check_output([binary, "--small"], text=True).splitlines()
    assert len(lines) == 511
    comparisons = positives = 0
    for expected, line in enumerate(lines):
        r, n, answer = map(int, line.split())
        assert r == 3 + 2*expected
        assert next(j for j in range(1, r) if pow(2, j, r) == 1) == n
        factors = split(r, n)
        result = any(direct_prefix(f, n) for f in factors)
        assert result == answer, (r, n)
        comparisons += len(factors)
        positives += result
    assert (comparisons, positives) == (2732, 208)
    print(f"Small orders: {len(lines)}, factors: {comparisons}, passes: {positives}")


def classify(lines):
    hits = {}
    total = 0
    for line in lines:
        r, n = map(int, line.split())
        assert r <= n*n and n <= 2000
        assert next(j for j in range(1, r) if pow(2, j, r) == 1) == n
        factors = split(r, n)
        total += len(factors)
        passing = [f for f in factors if direct_prefix(f, n)]
        assert passing and n <= 126
        if r == 9417:
            assert n == 126 and [f.bit_count() for f in passing] == [73]
        for f in factors:
            if f.bit_count() not in (3, 5):
                continue
            taps = tuple(i for i in range(1, n) if f >> i & 1)
            assert gcd(n, *taps) == 1
            if taps <= tuple(n - i for i in reversed(taps)):
                hits.setdefault((n, r), []).append(taps)
    assert (len(lines), total) == (70, 818)
    print(f"Surviving orders: {len(lines)}, factors: {total}")
    for key in sorted(hits):
        print(*key, sorted(hits[key]))
    assert {k: sorted(v) for k, v in hits.items()} == EXPECTED
    return hits


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--quick", action="store_true",
                        help="use saved orders instead of repeating the full order search")
    parser.add_argument("--extend-to", type=int, choices=(2500,),
                        help="also search degrees above 2000, even with --quick")
    args = parser.parse_args()
    saved = Path(__file__).resolve().parents[1] / "data/quadratic-trace-orders.txt"
    with TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / "quadratic")
        run(["g++", "-O3", "-std=c++17", "-fopenmp", "-march=native",
             str(Path(__file__).with_suffix(".cpp")), "-o", binary], check=True)
        cross_check(binary)
        orders = saved.read_text()
        if not args.quick:
            computed = check_output([binary], text=True)
            assert computed == orders
        classify(orders.splitlines())
        if args.extend_to:
            extra = check_output([binary, "--range", "2001", str(args.extend_to)], text=True)
            assert not extra, extra
            print(f"No passing orders in degrees 2001 through {args.extend_to}")
