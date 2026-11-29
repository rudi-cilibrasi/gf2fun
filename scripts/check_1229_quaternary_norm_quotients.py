"""Test the 29 selected pentanomials and two controls in quaternary model 21149.

Build check_1229_quaternary_norm_quotients.cpp with C++17, -O3, -march=native,
-fopenmp and NTL. The default degree is 26. Use --group principal or --sample
for shorter replays. The field checks use python-flint.
"""
import argparse
from collections import Counter
from pathlib import Path
import os
import subprocess

from check_1229_hermitian_relations import inputs, mask_of, prepare
from check_1229_quaternary_two_factor_search import FOCUS
from period_coordinate import DEGREE


DYADIC = ((5, 555, 964), (7, 575, 1030))
PLANT = (0x10bb011fcde6a, 0x14f339834df13)


def gf4(a, b):
    return ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))[a][b]


def product(a, b):
    value = 0
    for i in range((a.bit_length()+1)//2):
        for j in range((b.bit_length()+1)//2):
            value ^= gf4((a >> (2*i)) & 3, (b >> (2*j)) & 3) << (2*(i+j))
    return value


def normalize(a):
    low = (a & -a).bit_length()-1
    digit = (a >> (low-low%2)) & 3
    return product(a, gf4(digit, digit))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--asymmetric", action="store_true", help="use the separate norm-boundary backend")
    parser.add_argument("--two-sided", action="store_true", help="impose rank one on both matrices")
    parser.add_argument("--group", choices=("all", "principal", "dyadic"), default="all")
    parser.add_argument("--sample", type=int, default=DEGREE, metavar="CONJUGATES")
    args = parser.parse_args()
    if args.jobs < 1 or not 1 <= args.sample <= DEGREE:
        parser.error("jobs must be positive and sample must be in [1,1229]")
    if args.asymmetric and args.two_sided:
        parser.error("select one boundary mode")
    header, previous, control = inputs()
    def roots_for(taps):
        out = []
        for support in taps:
            _, model, _, r = prepare(support)
            if mask_of(model) != header[0]:
                raise ArithmeticError("inconsistent binary model for sparse root")
            out.append(mask_of(r))
        return out

    principal, dyadic = roots_for(FOCUS), roots_for(DYADIC)
    all_roots = list(dict.fromkeys([*principal, *previous, *dyadic]))
    if len(all_roots) != 29 or len(set(dyadic)) != 2:
        raise ArithmeticError("incorrect combined sparse-root list")
    roots = {"all": all_roots, "principal": principal, "dyadic": dyadic}[args.group]
    payload = "\n".join(map(str, [*header, len(roots), args.sample, *roots, control]))+"\n"
    command = [args.backend.resolve(), *(["--two-sided"] if args.two_sided else [])]
    result = subprocess.run(command, input=payload, text=True, check=True,
                            env={**os.environ, "OMP_NUM_THREADS": str(args.jobs)}, stdout=subprocess.PIPE)
    count = len(roots)*args.sample
    if args.asymmetric:
        bounds = {27:20, 28:18, 29:17, 30:15, 31:13, 32:10, 33:7, 34:1}
        complete_census = {27:(4264,2), 28:(0,0), 29:(2212,2), 30:(26,1),
                           31:(113,1), 32:(0,0), 33:(116,1), 34:(49539,4)}
        verified = set()
        for line in result.stdout.splitlines():
            cells = line.split()
            if cells[0] == "seconds":
                continue
            if cells[0] == "hit":
                raise ArithmeticError(f"actual asymmetric norm quotient: {line}")
            a, b, examined, nonzero, dimension, matches, planted = map(int, cells)
            if (a in verified or b != bounds[a] or examined != 2*count or matches != 0
                    or planted != 1 or not 0 <= nonzero <= examined or dimension < 0):
                raise ArithmeticError("incorrect asymmetric boundary census")
            if args.group == "all" and args.sample == DEGREE and (nonzero, dimension) != complete_census[a]:
                raise ArithmeticError("complete asymmetric restricted-kernel census differs")
            verified.add(a)
            print(line)
        if verified != set(bounds):
            raise ArithmeticError("incomplete asymmetric boundary")
        print(f"Verified all eight asymmetric shapes on {2*count:,} oriented conjugates.")
        return
    found = Counter()
    d = None
    for line in result.stdout.splitlines():
        parts = line.split()
        if parts[0] == "hit":
            index, numerator, denominator = map(int, parts[1:])
            if not 0 <= index < count+2:
                raise ArithmeticError("invalid target index")
            if index < count:
                raise ArithmeticError(f"actual rank-one numerator: {line}")
            found[index, numerator, denominator] += 1
        elif parts[0] == "summary":
            if d is not None or len(parts) != 10 or parts[8] != "seconds":
                raise ArithmeticError("invalid cover summary")
            d, nr, nc, residual, largest, actual, controls = map(int, parts[1:8])
            if (d not in (25, 26) or nr != len(roots) or nc != args.sample or actual
                    or residual < 1 or largest < 1 or controls != sum(found.values())):
                raise ArithmeticError("inconsistent cover totals")
        else:
            raise ArithmeticError(f"unrecognized result: {line}")
    # For the rank-one/rank-one control, multiply both polynomials by the
    # same monic polynomial whose product still has degree at most d.
    if d is None:
        raise ArithmeticError("missing cover result")
    expected = Counter()
    for k in range(d-24+1):
        for low in range(4**k):
            factor = (1 << (2*k)) | low
            g, h = (normalize(product(v, factor)) for v in PLANT)
            expected[count, g, h] += 1
    if not args.two_sided:
        expected[count+1, (1 << (2*d)) | 5, 0] += 1
    if found != expected:
        raise ArithmeticError("incorrect full-field rank-one or rank-two control")
    if (args.group == "all" and args.sample == DEGREE and d == 26 and not args.two_sided
            and (residual != 774 or largest != 1)):
        raise ArithmeticError("the complete one-sided restricted-kernel census differs")
    excluded = "rank-one pairs" if args.two_sided else "rank-one numerators"
    print(f"Height {d}, {count:,} actual conjugates, zero {excluded}. "
          f"{residual:,} nonzero restricted kernels including controls, maximum dimension {largest}. "
          f"Recovered all {sum(expected.values())} planted representations.")


if __name__ == "__main__":
    main()
