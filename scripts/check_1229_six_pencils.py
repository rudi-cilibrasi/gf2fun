"""Check shift-six equations at height <=24. For the complete replay use
--census PATH (check_1229_all_shifts.cpp built with -DSHIFT_SIX_24)
and --pencils PATH (check_1229_six_pencils.cpp).
"""
import argparse
from collections import Counter
from pathlib import Path
from subprocess import check_output

from check_1229_all_grids import payload
from check_1229_frobenius_curves import remainder
from check_1229_grid24 import first_relation, read_supports, require
from check_1229_q64_separated_models import MODELS

CERT = Path(__file__).resolve().parents[1]/"data"/"degree-1229-six-pencils.txt"


def recover(taps, u, v):
    """First dependency by increasing height recovers alpha U + beta V."""
    f = sum(1 << i for i in (0, *taps, 1229))
    base = [sum(((p >> j) & 1) << (64*j) for j in range(25)) for p in (u, v)]
    pivots = {}
    for i in range(25):
        for j, p in enumerate(base):
            x, pair = remainder(p << i, f), 1 << (25*j+i)
            while x:
                k = x.bit_length()
                if k not in pivots:
                    pivots[k] = x, pair
                    break
                a, b = pivots[k]
                x ^= a
                pair ^= b
            else:
                return pair >> 25, pair & ((1 << 25)-1)
    return None


def blocks(t):
    """Smallest nonnegative shift putting all residues in [0,24]."""
    exponents = (0, *t, 1229)
    shift = max((64-e % 64 for e in exponents if e % 64 > 24), default=0)
    if shift > 11:
        return None
    rows = [0]*20
    for e in exponents:
        j, i = divmod(e+shift, 64)
        if i > 24:
            return None
        rows[j] |= 1 << i
    return rows


def shortcut(taps):
    result = {}
    count = 0
    for t in taps:
        rows = blocks(t)
        if rows is None:
            continue
        count += 1
        if len(set(rows)-{0}) == 2:
            result[t] = max(19, max(rows).bit_length()-1)
    require(count == 44768, "shiftable supports")
    return result


def grid_census(taps, census):
    raw = check_output([census], text=True, input=payload(taps)).splitlines()
    require(raw.pop() == "TOTAL 319583" and len(raw) == 44796, "census")
    curves = {}
    for line in raw:
        i, k, loss = map(int, line.split())
        require(0 <= i < len(taps) and i not in curves and k == 6, line)
        rows = first_relation(taps[i], 64)
        a, b = max(rows).bit_length()-1, len(rows)-1
        require(19 <= b <= 24 and (25-a)*(25-b) == loss, line)
        curves[i] = rows
    require(Counter(len(r)-1 for r in curves.values()) ==
            {19: 44768, 20: 5, 21: 3, 22: 8, 23: 5, 24: 7}, "curve degrees")
    require(all(blocks(taps[i]) == (r if len(r) == 20 else None)
                for i, r in curves.items()), "grid generators")
    return curves


def replay(taps, census, pencils):
    curves = grid_census(taps, census)
    feed = "".join(" ".join(map(str, (i, *curves[i])))+"\n" for i in sorted(curves))
    hits = check_output([pencils], text=True, input=feed).splitlines()
    records = []
    for line in hits:
        i, u, v = map(int, line.split())
        require(i in curves, line)
        pair = recover(taps[i], u, v)
        if pair:
            records.append((*taps[i], *pair, u, v))
    require(len(hits) == 26, "sieve count")
    return sorted(records)


def check_pair(p, q):
    require(0 < min(p, q) and max(p, q) < 1 << 25, "height")
    require((p | q) & 0xaaaaaa, "inseparable")
    while q:
        p, q = q, remainder(p, q)
    require(p == 1, "gcd")


def new_fibres(records):
    from math import gcd
    from check_1229_q64_separated_models import X, homogeneous, polynomial

    seeds = (X**(((1 << 18)-1)//19) + 1).factor()[1]
    require(len(seeds) == 804 and all(e == 1 for _, e in seeds), "seeds")
    counts = []
    for a, b, c, p, q, u, v in records:
        if max(u, v) != 1 << 19 or (a, b, c) in MODELS:
            continue
        if u == 1:
            p, q = q, p
        target = polynomial(p), polynomial(q)
        hist = Counter()
        for seed, _ in seeds:
            factors = homogeneous(seed, *target).factor()[1]
            hist[max(g.degree()//gcd(18, g.degree()) for g, _ in factors)] += 1
        counts.append(tuple(sum(hist[d] for d in range(1, h+1)) for h in (2, 3)))
    require(counts == [(0, 1), (0, 1), (0, 0), (0, 0), (0, 0), (0, 1)], counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census")
    parser.add_argument("--pencils")
    parser.add_argument("--fibres", action="store_true")
    args = parser.parse_args()
    if bool(args.census) != bool(args.pencils):
        parser.error("supply both executables")
    taps = read_supports()
    records = [tuple(map(int, row.split())) for row in CERT.read_text().splitlines()]
    if args.census:
        require(replay(taps, args.census, args.pencils) == records, "full replay")
    heights = {}
    for a, b, c, p, q, u, v in records:
        t = a, b, c
        require(t in taps and t not in heights, t)
        check_pair(p, q)
        check_pair(u, v)
        require(p % 2 == 0 and q % 2 and v < (u ^ v), "normalization")
        require(recover(t, u, v) == (p, q), t)
        require(min(u, v) == 1 and max(u, v).bit_length() == 20, "polynomial")
        rows = [(q if u >> i & 1 else 0) ^ (p if v >> i & 1 else 0)
                for i in range(20)]
        require(rows == blocks(t), "exact recomposition")
        heights[t] = max(p, q, u, v).bit_length()-1
    require({t for t in heights if heights[t] == 19} == set(MODELS), "height 19")
    require(Counter(heights.values()) == {19: 15, 20: 2, 22: 3, 23: 3, 24: 3},
            "heights")
    require(heights == shortcut(taps), "support criterion")
    require(sum(max(r[-2:]) == 1 << 19 for r in records) == 15, "monomials")
    if args.fibres:
        new_fibres(records)
    print(Counter(heights.values()))


if __name__ == "__main__":
    main()
