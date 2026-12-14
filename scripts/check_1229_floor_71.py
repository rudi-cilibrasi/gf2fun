"""Audit thirteen selective P-1 windows covering the remaining t=1 interval.

Use python-flint and gmpy2. Add --replay for GMP-ECM 7.0.5.
Each large replay needs about 6.5 GiB. Prior windows can be replayed
separately with check_1229_power_grid.py and its dependencies.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import gzip
import json
from pathlib import Path

from check_1229_power_grid import END as PREVIOUS, require, windows
from check_1229_selective_floor import check_partial, replay
from check_1229_semismooth import COFACTOR, STEP, later_base, run_window
from check_degree_1229 import KNOWN

DATA = Path(__file__).resolve().parents[1]/"data"/"degree-1229-floor-71.json.gz"
EDGES = tuple((4998+377*i)*10**14 for i in range(13)) + (9622*10**14,)
END = 962_327_981_153_430_580
FLOOR = 2_365_402_177_675_132_365_641


def check_rows(rows):
    base = later_base(10**15)
    end = PREVIOUS
    for i, row in enumerate(rows):
        lo, hi = check_partial(row, base, *EDGES[i:i+2])
        require(lo <= end+1 and end < hi, "interval gap")
        end = hi
        counts = Counter(p for _, p in row["excluded"])
        expected = ({3:44, 5:11}, 33, 49) if i < 12 else ({3:48, 5:12, 7:6}, 30, 96)
        require((dict(counts), len(row["selected"]), row["selected"][-1][0]) == expected,
                "selective block counts")
    return end


def inequalities():
    require(STEP == 2458 and END < 3*PREVIOUS and FLOOR == 1+STEP*END, "prime floor")
    require(2**71 < FLOOR < 2**75 and KNOWN*FLOOR > 2**357, "order floor")
    require((FLOOR+1)**12*2**91 > COFACTOR, "largest possible prime")
    for bits, count in ((73, 4), (74, 7), (75, 9), (76, 10), (78, 11), (90, 12), (91, 13)):
        require((FLOOR+1)**(count-1)*2**(bits*(14-count)) > COFACTOR, "factor counts")
    cutoff = 1+24*STEP*PREVIOUS
    require((FLOOR+1)**7*cutoff**6 > COFACTOR and cutoff < 2**75, "two-sided count")
    require(all((1+STEP*t*q) % 48 != 1 for t in range(1, 24)
                for q in range(1, 48, 2) if q % 3), "exceptional class")
    print("Prime floor", FLOOR, "order above 2^357, eight two-sided factors if Omega=13")


def audit():
    windows(argparse.Namespace(minus=False, replay=False))
    with gzip.open(DATA) as f:
        record = json.load(f)
    rows = record["windows"]
    require(int(record["cofactor"]) == COFACTOR and len(rows) == 13, "archive size")
    require(check_rows(rows) == END, "endpoint")
    inequalities()
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ecm", type=Path, default=Path("ecm"))
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--workers", type=int, default=1)
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    rows = audit()
    if args.replay:
        base = later_base(10**15)
        work = partial(replay, args=args, base=base, archive=rows, full_count=0, edges=EDGES)
        with ThreadPoolExecutor(args.workers) as pool:
            list(pool.map(work, range(12)))
        last = run_window(args, "last", *EDGES[-2:], base, 6500)
        require(last["effective"] == rows[-1]["effective"] and
                all(int(last["products"][i-1]) == int(x) for i, x in rows[-1]["selected"]),
                "last replay")


if __name__ == "__main__":
    main()
