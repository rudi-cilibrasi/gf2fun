"""Check the quadratic-order weight and end-term bounds. Requires NTL and x86 BMI2/PCLMUL."""
import argparse
from math import comb
import os
from pathlib import Path
import shlex
from subprocess import check_output, run
from tempfile import TemporaryDirectory


def check(candidates, lines, sample=False):
    counts = {}
    short = []
    for line in lines:
        if line.startswith("W "):
            short.append(tuple(map(int, line.split()[1:])))
        else:
            r, n, num, direct = map(int, line.split())
            assert (r, n) not in counts and 0 <= direct <= num and num > 0
            counts[r, n] = num, direct
    assert sorted(counts) == sorted(candidates)
    total = sum(x for x, _ in counts.values())
    print(len(counts), "orders,", total, "factors,", sum(y for _, y in counts.values()),
          "selected for direct inspection")
    assert (len(counts), total) == ((497, 12797) if sample else (93967, 44658787))
    if not sample:
        tested = sum(x for (r, n), (x, _) in counts.items() if n >= 255)
        passing = sum(y for (r, n), (_, y) in counts.items() if n >= 255)
        assert (tested, passing) == (44583883, 370383)
        upper = sum(comb(127, j) for j in range(10))
        assert (passing << 64) > 7990*tested*upper
    # Each entry gives order, degree, weight, number of taps in the
    # shortened interval and position of the tenth tap (zero if absent).
    assert sorted(row for row in short if row[1] >= 99) == [
        (6497, 99, 37, 9, 52),
        (1065873, 2340, 1073, 8, 138),
        (4885817, 2520, 1169, 9, 132),
        (4885817, 2520, 1205, 9, 133),
    ]
    bounds = (9, 18, 24, 36, 36, 36, 60, 60, 60, 72)
    orders = (73, 219, 221, 1095, 1095, 1095, 533, 533, 2501, 1241)
    for w, bound, witness in zip(range(3, 22, 2), bounds, orders):
        # The excluded single-orbit factors have degree at most w-1.
        assert bound > w-1
        assert max(n for r, n, weight, _, _ in short if weight <= w) == bound
        assert any((r, n) == (witness, bound) and weight <= w
                   for r, n, weight, _, _ in short)
        print("weight at most", w, "last degree", bound)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true",
                        help="audit degrees 2-126 and three large orders by direct comparison")
    args = parser.parse_args()
    source = Path(__file__).resolve()
    compile_cmd = [os.getenv("CXX", "g++"), "-std=c++17", "-O3", "-march=native",
                   "-fopenmp", *shlex.split(os.getenv("CXXFLAGS", ""))]
    with TemporaryDirectory() as tmp:
        order = str(Path(tmp)/"orders")
        end = str(Path(tmp)/"end")
        run([*compile_cmd, str(source.with_name("check_quadratic_trace_sieve.cpp")),
             "-o", order], check=True)
        run([*compile_cmd, str(source.with_suffix(".cpp")), "-o", end,
             *shlex.split(os.getenv("LDFLAGS", "")),
             *shlex.split(os.getenv("NTL_LIBS", "-lntl -lgf2x -lgmp"))], check=True)
        rows = check_output([order, "--list", "2", "3000"], text=True)
        candidates = [tuple(map(int, row.split())) for row in rows.splitlines()]
        assert len(candidates) == 93967
        cmd = [end]
        if args.sample:
            candidates = [(r, n) for r, n in candidates
                          if n <= 126 or r in (264089, 1065873, 4885817)]
            cmd.append("--audit")
        data = "".join(f"{r} {n}\n" for r, n in candidates)
        check(candidates, check_output(cmd, input=data, text=True).splitlines(), args.sample)


if __name__ == "__main__":
    main()
