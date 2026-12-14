"""Verify the full six P-1 windows and the small multiplier power grid.

Use --replay for the six GMP-ECM 7.0.5 windows. Use --derivative to
recompute the product of derivative values with python-flint and gmpy2.
The latter uses a few GiB. The default checks archived values only.
"""
import argparse
import gzip
import json
from math import gcd, lcm
from pathlib import Path

from flint import fmpz_mod_poly_ctx
import gmpy2

from check_1229_both_sides import require
from check_1229_floor_70 import DATA, EDGES, END, LAST, PREVIOUS
from check_1229_neighbors_75 import DATA as OLD, minus
from check_1229_selective_floor import check_full
from check_1229_semismooth import COFACTOR, STEP, later_base, run_window
from check_degree_1229 import KNOWN

SIZE = 1 << 19
PERIOD = lcm(*range(1, 31))
DERIVATIVE = int(
    "311711863423073114804012662560770902713289522351719395945016812315705943"
    "168574975343695770186901839077232161770882669614733860471916154576895657"
    "522560220328614194060365723446215206391076541703396565438691365597850021"
    "38686082976226970519070676631003642134601150588741806573078106649336"
)


def product(size):
    """Product of F'(y) at all nodes y, with F the monic node polynomial."""
    ring = fmpz_mod_poly_ctx(COFACTOR)
    nodes = [int(gmpy2.powmod(a, STEP*PERIOD, COFACTOR)) for a in range(1, 2*size, 2)]
    level = [ring([-y, 1]) for y in nodes]
    while len(level) > 1:
        tail = level[-1:] if len(level) % 2 else []
        level = [a*b for a, b in zip(level[::2], level[1::2])] + tail
    value = 1
    for term in level[0].derivative().multipoint_evaluate(nodes):
        value = value * int(term) % COFACTOR
    return value


def windows(args):
    minus(json.loads(OLD.read_text())["window"], args)
    with gzip.open(DATA.with_name("degree-1229-full-windows.json.gz")) as source:
        record = json.load(source)
    earlier = json.loads(DATA.read_text())
    require(int(record["cofactor"]) == COFACTOR and len(record["windows"]) == 6,
            "wrong inputs")
    base = later_base(10**15)
    end = PREVIOUS
    for i, row in enumerate(record["windows"]):
        lo, hi = EDGES[i:i+2]
        end = check_full(row, base, lo, hi, end)
        previous = earlier["windows"][i]
        require(row["count"] == 88 and row["effective"] == previous["effective"]
                and all(int(row["products"][j-1]) == int(x) for j, x in previous["selected"]),
                "inconsistent window")
        if args.replay:
            require(run_window(args, f"full-{i}", lo, hi, base, 12500) == row,
                    "window replay disagrees")
    require(check_full(earlier["final"], base, *LAST, end) == END, "wrong endpoint")
    counts = []
    for bits in range(71, 76):
        cap = (2**bits - 1)//STEP//(END+1)
        counts.append(sum(t%4 != 2 for t in range(1, cap+1)))
    require(cap == 30 and counts == [1, 2, 5, 11, 22], "wrong multiplier counts")
    print("Checked 528 products and the last window. Multiplier counts", counts)


def grid():
    require(STEP == 2458 and PERIOD == 2329089562800 and gcd(DERIVATIVE, COFACTOR) == 1,
            "invalid power certificate")
    require(KNOWN < 2**348 and SIZE-319583 == 204705 and SIZE-25-319572 == 204691,
            "incorrect counts")
    require([((2*SIZE-1)//p + 1)//2 for p in (36871, 46703)] == [14, 11],
            "incorrect nonunit counts")
    require(END//((SIZE-1)*319583+1) == 2983116
            and END//((SIZE-26)*319572+1) == 2983361, "wrong gap bounds")
    print("Verified the stored derivative gcd and gap bounds.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ecm", type=Path, default=Path("ecm"))
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--derivative", action="store_true")
    parser.set_defaults(minus=False, maxmem=None, transcripts=None)
    args = parser.parse_args()
    windows(args)
    grid()
    if args.derivative:
        require(product(SIZE) == DERIVATIVE, "wrong product of derivative values")
        print("Recomputed all derivative values.")
