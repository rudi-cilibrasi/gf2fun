"""Verify the cubic descent for taps (293,343,786).

Use degree_1229_dyadic and check_1229_product_lines as native backends.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from math import gcd, isqrt
from pathlib import Path
import subprocess

from check_1229_paired_descents import C, compare
from check_1229_product_lines import BLOCK, SIZE, children, excluded
from check_1229_six_ordered import CASES
from check_1229_three_blocks import GROUP, PRIMES, Q, initial, require
from check_factor_base import DATA
from period_coordinate import mask_of


def shifts(R, g, field, b, h, starts):
    v = 1025-4*Q
    c = -125583360*Q+60*Q*(2*v**2+Q*v)
    require(c == 837078343680, "final scalar")
    lo = -16400*Q-4*Q**2
    hi = 2101250+1025*Q+32*Q**2
    require(lo+hi == 2*v**2+Q*v and gcd(60*Q*h, GROUP) == 1, "range")
    first = -b*Q**3
    offset = first-125583360*Q*h
    step = 60*Q*h
    end = offset+step*(lo+hi)
    scalars = [0, first, first+600*Q**3*h, offset, end]
    require(all(gcd(x-y, GROUP) == 1 for j, x in enumerate(scalars)
                for y in scalars[:j]), "nonprimitive quotient")
    r = R.pow_mod(Q**3, field)
    for p in PRIMES:
        x = r.pow_mod(GROUP//p, field)
        y = g.pow_mod(GROUP//p, field)
        require(all(x != y.pow_mod(z % p, field) for z in scalars), "prime checks")
    bad = excluded(r, field, offset, -step, lo, hi)
    require(bad == set(range(starts[0], hi+1, 36871)) | set(range(starts[1], hi+1, 46703)),
            "known exclusions")
    require(len(bad) <= 2801 and hi-lo+1-len(bad)-12 >= 57690374, "count")
    # A rectangular product covers the interval with a short harmless overrun.
    size = isqrt(hi-lo)+1
    start = (offset*pow(step, -1, C)+lo) % C
    compare([(start+i*size) % C for i in range(size)], list(range(0, -size, -1)))
    holes = [lo-1, *sorted(bad), hi+1]
    lengths = [y-x-1 for x, y in zip(holes, holes[1:])]
    require((max(lengths), lengths.count(max(lengths))) == (36870, 329), "runs")
    print("57,693,187 stop positions and all cofactor differences verified", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True)
    parser.add_argument("--lines", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    replay(args, 0, (-20986012, -20977715), "degree-1229-quartic-cubics.bin.gz")


def replay(args, index, starts, filename):
    row = json.loads((DATA/"degree-1229-six-ordered.json").read_text())[index]
    field, R, g, parents, b, h, _ = initial(row, index, CASES)
    shifts(R, g, field, b, h, starts)
    model = mask_of(field)
    high = zip(parents[1:], row["first"][1:], strict=True)
    low = sorted(x for p, j in high for x in children(args.dyadic, model, p, j))
    require(len(set(low+[parents[0]])) == 2059, "repeated parent")
    pairs = list(zip(low, row["last"], strict=True))+[(parents[0], row["first"][0])]
    path = Path(__file__).resolve().parents[1]/"data"/filename
    archive = gzip.decompress(path.read_bytes())
    require(len(archive) == len(pairs)*BLOCK.size, "archive size")

    def check(i):
        masks = children(args.dyadic, model, *pairs[i])
        indices = BLOCK.unpack_from(archive, i*BLOCK.size)
        text = "".join(f"{p} {j}\n" for p, j in zip(masks, indices, strict=True))
        proc = subprocess.run([args.lines.resolve(), "--cubics"], input=text,
                              text=True, stdout=subprocess.PIPE, check=True)
        require(int(proc.stdout) == SIZE, "missing line")

    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(check, range(len(pairs))))
    print(len(pairs)*SIZE, "last lines,", len(pairs)*SIZE**2, "cubic occurrences")


if __name__ == "__main__":
    main()
