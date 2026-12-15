"""Check explicit relative sextics and the hypotheses of the ordering theorem.

Use the degree_1229_dyadic and check_1229_free_lines executables.
The optional export is the explicit reduction, not an ordering certificate.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess

from check_1229_three_blocks import require, verify
from check_factor_base import polynomial
from period_coordinate import mask_of

CASES = [(52502569, 120, 2), (18161532, 120, 2), (29843889, 120, 2)]


def bound():
    q, Q, S = 1024, 2**120, 2**60
    d = 24*q*(q*q-1)
    genus2 = 2+d*(3+Fraction(2, q-1))
    rho = Fraction(1, 36871)+Fraction(1, 46703)+Fraction(14, 2**71)
    # Four tests per coordinate, then two per cut.
    tests = 4*1029+2*(1028+2059)
    mass = 8+2*(Fraction(1026, 2)+Fraction(6, 4)+Fraction(2059, 1025))
    failures = tests*(Q+1)*rho+16*(tests*genus2+1229*d*mass)*S
    exclusions = 7+4*61*1025*(1+S)+240*2**32
    available = (Q+1-genus2*S-failures)/d-exclusions
    print("tests", tests, "mass", mass, "available", int(available), flush=True)
    require(available > 2**80 and 3*2059*1029 == 6356133 < 2**32, "line count")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True)
    parser.add_argument("--check", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--row", type=int, choices=(1, 2, 3))
    parser.add_argument("--export", type=Path)
    parser.add_argument("--log", type=int)
    args = parser.parse_args()
    if args.row is None and (args.log is not None or args.export):
        parser.error("select a row for logarithm verification or export")
    bound()
    path = Path(__file__).resolve().parents[1]/"data"/"degree-1229-six-ordered.json"
    rows = json.loads(path.read_text())
    require(len(rows) == 3, "row count")
    seen = set()
    for i, row in enumerate(rows):
        if args.row is not None and i+1 != args.row:
            continue
        masks = verify(args, row, i, CASES)
        require(seen.isdisjoint(masks), "shared sextic")
        seen.update(masks)
        del masks
        A = polynomial(int(row["numerator"], 16))
        parents = sorted(mask_of(p) for p, _ in A.factor()[1])
        pairs = zip(parents, [0]+row["first"][1:], strict=True)
        text = "".join(f"{p} {j}\n" for p, j in pairs)
        proc = subprocess.run([args.check.resolve()], text=True, input=text,
                              stdout=subprocess.PIPE, check=True)
        counts = zip(parents, [1, 1029, 1029], strict=True)
        require(proc.stdout == "".join(f"{p} {k}\n" for p, k in counts), "geometry")
        print(i+1, "2059 geometric tests passed", flush=True)


if __name__ == "__main__":
    main()
