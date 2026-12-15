"""Verify every Frobenius shift through bidegree (19,19).

Compile the adjacent C++ file and pass the resulting binary with --census.
"""
import argparse
from collections import Counter
from pathlib import Path
import subprocess

from check_1229_grid24 import CERT, first_relation, parse, read_supports, require
from check_1229_q64_parameter import relation


def verify(rows, text):
    expected = []
    profiles = []
    totals = []

    def include(i, k, curve):
        a, b = max(curve).bit_length()-1, len(curve)-1
        if max(a, b) <= 19:
            expected.append((i, k, (20-a)*(20-b)))
            total = max(j+x.bit_length()-1 for j, x in enumerate(curve) if x)
            low = min(j+(x & -x).bit_length()-1 for j, x in enumerate(curve) if x)
            reverse = tuple(1229-t for t in reversed(rows[i]))
            totals.extend([(total, k, rows[i]), (a+b-low, k, reverse)])
            profiles.append((max(a, b), a+b, total, k, rows[i]))

    for i, taps in enumerate(rows):
        curve = relation(taps)
        if curve:
            include(i, 6, curve)
    for i, k, _ in parse(CERT.read_text(), len(rows)):
        curve = first_relation(rows[i], 1 << k)
        include(i, k, curve)
    require(min(t[0] for t in profiles) == 12 and
            Counter(t[3] for t in profiles if t[0] == 12) == {9: 12}, "square minimum")
    require([t[3:] for t in profiles if t[1] <= 18] == [(11, (3, 410, 822))]
            and min(t[1] for t in profiles) == 18, "sum minimum")
    require(sorted(t for t in totals if t[0] <= 14) ==
            [(14, 9, (104, 615, 1127)), (14, 9, (105, 410, 411))], "total degree minimum")
    counts = Counter(k for _, k, _ in expected)
    require(counts == {6: 19729, 9: 48, 10: 10, 11: 2}, "incorrect reference counts")
    lines = text.splitlines()
    require(lines.pop() == f"TOTAL {len(rows)}", "incomplete run")
    actual = sorted(tuple(map(int, line.split())) for line in lines)
    require(actual == sorted(expected), "unexpected kernel or dimension")
    print(609*len(rows), "squares checked, nonzero kernels by shift", counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", type=Path, required=True)
    args = parser.parse_args()
    rows = read_supports()
    payload = "".join(f"{a} {b} {c}\n" for a, b, c in rows)
    run = subprocess.run([args.census.resolve()], input=payload, text=True,
                         stdout=subprocess.PIPE, check=True)
    verify(rows, run.stdout)


if __name__ == "__main__":
    main()
