"""Exclude low-height separated equations by the fibres of a bivariate relation.

Build the adjacent C++17 file and pass its path with --census for a full scan.
Without it, replay every positive nullity and every fibre certificate.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess

from flint import fmpz_mod_mpoly_ctx

from check_1229_frobenius_height import read_supports
from check_1229_frobenius_curves import check_kernel
from check_factor_base import DATA

SIDE = 24
CERT = DATA / "degree-1229-grid24.txt"
RING = fmpz_mod_mpoly_ctx.get(("X", "Y"), 2)
X, Y = RING.gens()


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def first_relation(taps, q):
    """Stop at the first dependent column, keeping the column combination."""
    f = sum(1 << i for i in (0, *taps, 1229))
    basis = {}
    power = 1
    width = SIDE+1
    for j in range(width):
        for i in range(width):
            x, mask = power, 1 << (width*j+i)
            while x:
                k = x.bit_length()
                if k not in basis:
                    basis[k] = x, mask
                    break
                a, b = basis[k]
                x ^= a
                mask ^= b
            else:
                return [(mask >> (width*l)) & ((1 << width)-1) for l in range(j+1)]
            power <<= 1
            if power >> 1229:
                power ^= f
        power <<= q-width
        while power >> 1229:
            power ^= f << (power.bit_length()-1230)
    raise ArithmeticError("no relation")


def translate(rows, point):
    """Coefficients in the parameter X, X+1 or 1/X at the three binary points."""
    if point == 0:
        return rows
    if point == 2:
        return rows[::-1]
    result = [0]*len(rows)
    for i, c in enumerate(rows):
        # The nonzero coefficients of (1+X)^i are indexed by submasks of i.
        j = i
        while True:
            result[j] ^= c
            if not j:
                break
            j = (j-1) & i
    return result


def local_test(rows):
    """Look for incompatible local degrees along a single edge or a cycle."""
    graph = [[] for _ in range(6)]
    for y in range(3):
        coeff = translate(rows, y)
        cols = [sum(((r >> i) & 1) << j for j, r in enumerate(coeff))
                for i in range(max(rows).bit_length())]
        for x in range(3):
            values = translate(cols, x)
            if values[0] & 1:
                continue
            u = next(i for i, c in enumerate(values) if c & 1)
            v = (values[0] & -values[0]).bit_length()-1
            require(u > 0 and v > 0, "axis component")
            if any(i*v + ((c & -c).bit_length()-1)*u < u*v
                   for i, c in enumerate(values) if c):
                return "two slopes"
            graph[x].append((3+y, Fraction(v, u)))
            graph[3+y].append((x, Fraction(u, v)))
    degree = {}
    for root in range(6):
        if root in degree:
            continue
        degree[root] = 1
        stack = [root]
        while stack:
            x = stack.pop()
            for y, ratio in graph[x]:
                candidate = degree[x]*ratio
                if y not in degree:
                    degree[y] = candidate
                    stack.append(y)
                elif degree[y] != candidate:
                    return "cycle"
    return "fibre"


def radical(f):
    require(not f.is_zero(), "zero resultant")
    out = RING.constant(1)
    for factor, _ in f.factor_squarefree()[1]:
        out *= factor
    return out


def spread(rows, bound):
    """Two or four successive projections. Each starting root allows at most bound outputs."""
    curve = RING.from_dict({(i, j): 1 for j, row in enumerate(rows)
                            for i in range(row.bit_length()) if row >> i & 1})
    for axis, v in enumerate((X, Y)):
        for start in (v+1, v, v*v+v+1):
            middle = radical(start.resultant(curve, axis))
            if middle.is_constant():
                continue
            end = radical(middle.resultant(curve, 1-axis))
            size = int(end.degrees()[axis])
            if size > bound*int(start.degrees()[axis]):
                return axis, str(start), size
    value = X+1
    for axis in (0, 1, 0, 1):
        value = radical(value.resultant(curve, axis))
    size = int(value.degrees()[0])
    require(size > bound, "no fibre obstruction")
    return 0, "four steps from 1", size


def parse(text, count):
    lines = text.splitlines()
    require(lines.pop() == f"TOTAL {count}", "incomplete scan")
    records = [tuple(map(int, line.split())) for line in lines]
    require(len(set((i, j) for i, j, _ in records)) == len(records), "duplicate record")
    require(all(0 <= i < count and 7 <= j <= 12 and d > 0 for i, j, d in records),
            "invalid record")
    return sorted(records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    supports = read_supports()
    records = parse(CERT.read_text(), len(supports))
    if args.census:
        text = "".join(f"{a} {b} {c}\n" for a, b, c in supports)
        run = subprocess.run([args.census.resolve()], input=text, text=True, check=True,
                             stdout=subprocess.PIPE,
                             env={**os.environ, "OMP_NUM_THREADS": str(args.jobs)})
        require(parse(run.stdout, len(supports)) == records, "census mismatch")
    counts, tests = Counter(), Counter()
    old = json.loads((DATA / "degree-1229-frobenius-curves.json").read_text())["curves"]
    old += json.loads((DATA / "degree-1229-rational-21.json").read_text())
    old_keys = {(row["q"], tuple(row["taps"])) for row in old}
    for i, k, nullity in records:
        taps, q = supports[i], 1 << k
        rows = first_relation(taps, q)
        side = check_kernel(q, taps, rows, SIDE)
        a, b = max(rows).bit_length()-1, len(rows)-1
        require(nullity == (SIDE+1-a)*(SIDE+1-b), "nullity mismatch")
        if side <= 21 and 256 <= q <= 2048:
            old_keys.remove((q, taps))
        bound = 1228//(a+b)
        method = local_test(rows)
        if method == "fibre":
            spread(rows, bound)
        tests[method] += 1
        counts[q, side] += 1
        if taps == (3, 410, 822):
            print(taps, q, a, b, bound, method)
    require(not old_keys, "missing earlier curves")
    table = {
        256: (0, 0, 1, 0, 2, 3, 1169),
        512: (42, 6, 9, 4, 13, 23, 143),
        1024: (8, 2, 5, 1, 8, 4, 15),
        2048: (2, 0, 0, 1, 1, 0, 4),
    }
    grouped = Counter()
    for (q, side), count in counts.items():
        grouped[q, max(18, side)] += count
    require(grouped == {(q, s): n for q, row in table.items()
                        for s, n in enumerate(row, 18) if n}, "wrong square counts")
    require(tests == {"two slopes": 812, "cycle": 363, "fibre": 291}, "wrong tests")
    print(len(records), "nonzero kernels checked", tests)


if __name__ == "__main__":
    main()
