"""Check the 358.182-bit order bound and 3200 multiplicative generators.

Use --replay to regenerate four complete continuations, the bridge,
and two selective prefixes with GMP-ECM.
"""
import argparse
import gzip
import json
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path

from check_1229_floor_71 import DATA as OLD, EDGES as FULL, END as BRIDGE
from check_1229_order_358111 import CERT as PRIOR, END as PREVIOUS, audit as prior_audit
from check_1229_period_3200 import CERT as EXTRA, LIMIT, quotient, require, verify
from check_1229_power_grid import END as GRID, SIZE, grid
from check_1229_selective_floor import check_full, check_partial, replay
from check_1229_semismooth import COFACTOR, STEP, later_base, run_window
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import DATA, irreducible, modulus
from check_period_relations import (checked_period_logs, extend_dickson, read_relations,
                                    small_irreducibles)
from period_coordinate import CANDIDATES, DEGREE, coordinate, period_polynomial

CERT = DATA / "degree-1229-order-358182.json.gz"
EDGES = tuple((9622+377*i)*10**14 for i in range(14, 17))
ALL_END = 650614524985883676
END = 1565414525531905266
FLOOR = 3847788903757423143829


def full_windows(rows, base):
    with gzip.open(OLD) as f:
        earlier = json.load(f)["windows"]
    end = GRID
    for i in (0, 1, 2, 3, 12):
        row = rows[4 if i == 12 else i]
        if i == 12:
            end = earlier[11]["effective"][1]
        end = check_full(row, base, *FULL[i:i+2], end)
        old = earlier[i]
        require(row["effective"] == old["effective"] and row["count"] == (96 if i == 12 else 88)
                and all(row["products"][j-1] == v for j, v in old["selected"]),
                "disagreement with selective archive")
        if i == 3:
            require(end == ALL_END, "wrong all-multiplier endpoint")
    require(end == BRIDGE and 1+STEP*16*(end+1) > 2**75, "insufficient bridge")
    for row in earlier[4:12]:
        require(all(16 % p == 1 for _, p in row["excluded"]), "uncovered multiplier 16")
    print("Four full windows and all 96 bridge products checked. Uniform q floor", ALL_END)


def consequences():
    require(END < 3*ALL_END and LIMIT < FLOOR == 1+STEP*END < 2**75, "prime floor")
    require((KNOWN*FLOOR)**1000 > 2**358182, "order bound")
    for b, k in ((73, 6), (74, 9), (75, 10), (76, 11), (77, 12), (83, 13)):
        require((FLOOR+1)**(k-1)*2**(b*(14-k)) > COFACTOR, "multiplicity bound")
    cap = (2**75-1)//STEP//(ALL_END+1)
    allowed = [t for t in range(1, cap+1) if t % 4 != 2 and t != 16]
    require(cap == 23 and allowed == [1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 17, 19, 20, 21, 23],
            "multiplier set")
    require(all(STEP*t % m for t in allowed for m in (32, 48)), "exceptional residue")
    require((2**75+1)//1267672796495471 == 29801800
            and (2**75+1)//(10**8+1)**2 == 3777893 and (10**8)**3 > 2**75+1,
            "neighbor bounds")
    grid()
    require(ALL_END//((SIZE-1)*319583+1) == 3883032
            and ALL_END//((SIZE-26)*319572+1) == 3883351, "power grid gaps")
    print("Every p | C exceeds", FLOOR, "and all survivor orders exceed 2^358.182")


def audit(rows):
    with gzip.open(PRIOR) as f:
        prior_audit(json.load(f)["windows"])
    require(len(rows) == 7, "missing intervals")
    base = later_base(10**15)
    full_windows(rows, base)
    end = PREVIOUS
    for i, row in enumerate(rows[5:]):
        lo, hi = check_partial(row, base, *EDGES[i:i+2])
        require(lo <= end+1 and end < hi, "gap in coverage")
        require(Counter(p for _, p in row["excluded"]) == {3: 44, 5: 11}
                and len(row["selected"]) == 33 and row["parameters"][0] == 2119382265,
                "wrong exclusions")
        end = hi
    require(end == END, "wrong endpoint")
    consequences()


def regenerate(i, *, args, rows, base):
    if i < 5:
        j = 12 if i == 4 else i
        row = run_window(args, f"complete-{j}", *FULL[j:j+2], base, 6500 if j == 12 else 12500)
        require(row == rows[i], "full replay failed")
    else:
        replay(i-5, args=args, base=base, archive=rows[5:], full_count=0, edges=EDGES)


def generators():
    with gzip.open(PRIOR) as f:
        prior = json.load(f)
    small = small_irreducibles()
    pivots = read_relations(small)
    masks = extend_dickson(small, pivots)
    with gzip.open(EXTRA) as f:
        rows, covered, _ = verify(prior, json.load(f), masks, pivots)
    inputs = set(prior["inputs"]) - {11341}
    require(2 in inputs and len(inputs) == 3200 and inputs <= small, "bad input set")
    field = period_polynomial(DEGREE)
    require(field.degree() == DEGREE and irreducible(field), "incorrect period polynomial")
    check_known_order(field)
    counts = Counter(x.bit_length()-1 for x in covered)
    score, = quotient(counts, prior["weights"], floors=(FLOOR,))
    require(122700527 < score*100000 < 122700528, "wrong directed score")
    print("3200 generators, 10451 listed values. Directed score", float(score))
    return inputs, masks, rows, covered


def robust(inputs, rows, covered, half):
    """Bound the loss from any 42 of a specified set of 300 omissions."""
    deps = {}
    for x in sorted(covered):
        if x in inputs:
            deps[x] = {x} if x.bit_length() == 14 else set()
        else:
            deps[x] = set().union(*(deps[t] for t in rows[x] if t != x))
    loss = {x: Counter() for x in inputs if x.bit_length() == 14}
    for x, terms in deps.items():
        for t in terms:
            loss[t][x.bit_length()-1] += 1
    cap = Counter({13: 1, 26: 2, 52: 2})
    eligible = {x for x, v in loss.items() if all(n <= cap[d] for d, n in v.items())}
    require(len(eligible) == 300 and len(inputs)-42 == 3158, "wrong omission set")
    counts = Counter(x.bit_length()-1 for x in covered)
    counts.subtract({d: n*42 for d, n in cap.items()})
    require(min(counts.values()) >= 0, "invalid worst-case counts")
    require(len(half) == 149 and all(type(x) is int and x > 0 for x in half), "bad weights")
    w = half + half[-2::-1]

    def cross(k):
        return sum(w[i]*w[i+k] << (150-(k+i%2+(i+k)%2)//2)
                   for i in range(len(w)-k))

    lower = 2**142
    total = 0
    for k in range(1, len(w)):
        b = sum(d*n for d, n in counts.items() if k % d == 0)
        total += 2*cross(k)*(lower*(1+b)-1-2**k)
    denominator = lower*cross(0)
    require(12270074*denominator < 10000*total < 12270075*denominator
            and FLOOR**2 > lower and 1229-142 == 1087, "robust bound")
    print("Omit any 42 of 300 masks. Worst-case score", total/denominator)
    return eligible


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--ecm", type=Path, default=Path("ecm"))
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--logs", type=Path, nargs="+")
    parser.add_argument("--projected", action="store_true")
    parser.add_argument("--taps", type=int, nargs=3, default=CANDIDATES["product"])
    parser.add_argument("--export", type=Path, help="write the generator masks one per line")
    parser.add_argument("--eligible", type=Path, help="write the 300 eligible omission masks")
    parser.set_defaults(maxmem=None, transcripts=None)
    args = parser.parse_args()
    with gzip.open(CERT) as f:
        record = json.load(f)
    archive = record["windows"]
    audit(archive)
    if args.replay:
        work = partial(regenerate, args=args, rows=archive, base=later_base(10**15))
        with ThreadPoolExecutor(args.workers) as pool:
            list(pool.map(work, range(7)))
    inputs, masks, rows, covered = generators()
    eligible = robust(inputs, rows, covered, record["half"])
    if args.eligible:
        args.eligible.write_text("".join(f"{p}\n" for p in sorted(eligible)))
    if args.export:
        args.export.write_text("".join(f"{p}\n" for p in sorted(inputs)))
    if args.logs:
        require(len(set(args.taps)) == 3 and all(0 < i < DEGREE for i in args.taps),
                "invalid interior taps")
        f = modulus(DEGREE, args.taps)
        require(irreducible(f), "reducible candidate")
        check_known_order(f)
        logs, given = checked_period_logs("period", args.logs, rows, masks, f, coordinate(f),
                                          KNOWN if args.projected else 1)
        missing = inputs - logs.keys()
        require(missing <= eligible and len(missing) <= 42, "incomplete logarithms")
        print(given, "supplied,", len(logs), "verified for", args.taps)
        if missing:
            print("Index one or a prime below 2^142")
        else:
            require(covered <= logs.keys(), "incomplete closure")
            print("Full order proved")


if __name__ == "__main__":
    main()
