"""Verify or query the least mixed quadratic genus for all degree-1229 irreducible pentanomials."""
import argparse
import csv
import gzip
import io
import itertools
import json
import math
import statistics
import struct
import subprocess
from collections import Counter
from hashlib import sha256
from pathlib import Path

from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_1229_three_prime_logarithms import require
from check_degree_1229 import N
from check_factor_base import DATA
from check_quadratic_mixed_genera import genus, polar_data


def minimizing_charts(taps):
    entries = (0, *taps, N)
    best = None
    charts = set()
    for a, b, c in itertools.permutations(entries, 3):
        shift = 2*b-a
        u = a-b
        s, t = [i-shift for i in entries if i not in (a,b,c)]
        v = math.gcd(c-b,s,t)
        if c < b:
            v = -v
        d = (c-b)//v
        s, t = sorted((s//v,t//v))
        if (s-t) % 2 == 0:
            continue
        g = genus(d, polar_data(d,s), polar_data(d,t))
        if best is None or g < best:
            best = g
            charts = set()
        if g == best:
            charts.add((d,s,t,u,v))
    return best, sorted(charts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, help="compiled check_1229_minimum_mixed_genus.cpp")
    parser.add_argument("--lookup", type=int, nargs=3, metavar=("A","B","C"))
    args = parser.parse_args()
    support_bytes = gzip.decompress(SUPPORTS.read_bytes())
    require(sha256(support_bytes).hexdigest() == SUPPORT_DIGEST, "wrong ordered support archive")
    with gzip.open(DATA/"degree-1229-minimum-mixed-genus.bin.gz","rb") as archive:
        raw = archive.read()
    require(len(raw) == 2*319583, "wrong minimum table size")
    values = struct.unpack(f"<{len(raw)//2}H", raw)
    if args.replay:
        result = subprocess.run([str(args.replay.resolve())], input=support_bytes,
                                stdout=subprocess.PIPE, check=True)
        require(tuple(map(int,result.stdout.split())) == values, "full genus replay differs")
    rows = csv.DictReader(io.StringIO(support_bytes.decode()))
    query = tuple(sorted(args.lookup)) if args.lookup else None
    if query:
        if not 0 < query[0] < query[1] < query[2] < N:
            parser.error("expected three distinct interior taps")
        query = min(query,tuple(N-a for a in reversed(query)))
    low = {}
    found = False
    extremal = []
    failures = []
    for i,(row,g) in enumerate(zip(rows,values,strict=True)):
        taps = tuple(int(row[a]) for a in "abc")
        if g <= 2:
            low[taps] = g
        if g == 791:
            extremal.append(taps)
        if int(row["missing_mask"]):
            failures.append(g)
        if query == taps or i%997 == 0 or g <= 2 or g == 791:
            verified, charts = minimizing_charts(taps)
            require(verified == g, f"independent chart enumeration disagrees at {taps}")
            if query == taps:
                found = True
                print(f"{taps}: minimum genus {g}; minimizing (d,s,t,u,v) = {charts}")
    if query and not found:
        parser.error("this support is absent from the irreducible census")
    prev = json.loads((DATA/"degree-1229-quadratic-curve-census.json").read_text())
    expected = {tuple(r["taps"]): 0 for r in prev["roots"] if any((m[1]-m[2])%2 for m in r["models"])}
    pos = json.loads((DATA/"degree-1229-quadratic-mixed-genera.json").read_text())
    for g in (1,2):
        for row in pos["census"][str(g)]["irreducibles"]:
            expected.setdefault(tuple(row["taps"]), g)
    require(low == expected, "low-genus classification differs")
    hist = Counter(values)
    require([hist[i] for i in range(3)] == [5,13,22] and statistics.median(values) == 204
            and max(values) == 791 and extremal == [(6,798,1196)], "incorrect distribution")
    require(sum(hist[i] for i in range(51)) == 12690 and len(failures) == 11 and min(failures) == 51,
            "incorrect genus comparison with known prime-index tests")
    print("319,583 reciprocal pairs. Median minimum genus 204; maximum 791 at (6,798,1196).")
    print("All 12,690 pairs of minimum genus at most 50 pass the four known prime-index tests.")


if __name__ == "__main__":
    main()
