"""Extend the 1229 selective certificates to all t congruent to 1 modulo 3.

Use --replay to repeat the six full windows with GMP-ECM 7.0.5.
The eleven extra products in each window were excluded modulo five
in check_1229_floor_70.py. See check_1229_neighbors_75.py for prior tests.
"""
import argparse
import json
from math import gcd
from pathlib import Path

from check_1229_floor_70 import DATA as OLD, EDGES, END
from check_1229_neighbors_75 import DATA as PREVIOUS, minus
from check_1229_semismooth import (
    STEP, check_window_numbers, later_base, product_digest, run_window,
)

DATA = OLD.with_name("degree-1229-multiplier-classes.json")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ecm", type=Path, default=Path("ecm"))
    parser.add_argument("--replay", action="store_true")
    parser.set_defaults(minus=False, transcripts=None, maxmem=None)
    args = parser.parse_args()
    minus(json.loads(PREVIOUS.read_text())["window"], args)
    archive = json.loads(OLD.read_text())
    extra = json.loads(DATA.read_text())
    base = later_base(10**15)
    for i, (row, addition) in enumerate(zip(archive["windows"], extra, strict=True)):
        # The previous verifier rebuilt the CRT sets and all omitted blocks.
        missing = [j for j, r in row["excluded"] if r == 5]
        if len(missing) != 11 or [j for j, _ in addition["selected"]] != missing:
            raise ValueError("incorrect extra indices")
        entries = sorted(row["selected"] + addition["selected"])
        omitted = [j for j, r in row["excluded"] if r == 3]
        if sorted(omitted + [j for j, _ in entries]) != list(range(1, 89)):
            raise ValueError("incomplete coverage")
        values = [int(x) for _, x in entries]
        if product_digest(values) != addition["sha256"]:
            raise ValueError("incorrect combined digest")
        lo, hi = EDGES[i:i+2]
        check_window_numbers(base, lo, hi, *row["effective"], row["parameters"][0], values)
        if args.replay:
            full = run_window(args, f"window-{i}", lo, hi, base, 12500)
            if full["effective"] != row["effective"] or any(
                    int(full["products"][j-1]) != int(x) for j, x in entries):
                raise ArithmeticError("different evaluation products")
    for bits in range(71, 76):
        cap = ((1 << bits) - 1) // STEP // (END + 1)
        if cap != {71: 1, 72: 3, 73: 7, 74: 15, 75: 30}[bits]:
            raise ArithmeticError("incorrect multiplier bound")
        print(f"At {bits} bits and t = 1 mod 3, t <= {cap}.")
    possible = [t for t in range(1, 56) if t % 4 != 2 and (t <= 30 or t % 3 != 1)]
    classes = []
    for a in (1, 7, 17, 23, 25, 31, 41, 47):
        hits = [t for t in possible if any((1 + STEP*t*q) % 48 == a
                for q in range(1, 24) if gcd(q, 24) == 1)]
        classes.append((len(hits), gcd(24, 2*(a+1))))
    if classes != [(2, 4), (9, 8), (3, 12), (14, 24), (2, 4), (9, 8), (4, 12), (14, 24)]:
        raise ArithmeticError("wrong residue table")
    print(f"{len(possible)} remaining multipliers through 2^75: {possible}")


if __name__ == "__main__":
    main()
