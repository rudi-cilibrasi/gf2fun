"""Check the low-weight tail for cyclic logarithms of width at most 30.

The default verifies the saved block minima against the hit list and
reconstructs witnesses by binary linear algebra. Give --backend the compiled
check_1229_odd_trace_scan.cpp for exhaustive replay, or add --hits-only to
rerun just blocks reporting weights <=519 and the two nonunit scans.
"""
import argparse
import gzip
import json
from math import gcd
from pathlib import Path
import subprocess

from check_1229_first_511 import BLOCK, COUNT, DATA, GROUP, LENGTH, N, OFFSET
from check_1229_subgroup_traces import mask_of, minimal_polynomial, polynomial

LIMIT = 1 << 30
HITS = {
    48409063: 517,
    134630113: 511,
    227272485: 515,
    313809017: 517,
    354329303: 517,
    540000817: 517,
    606429755: 513,
    831065121: 519,
}
NONUNITS = [(36871, 549, 490863623), (46703, 549, 911409045)]


def blocks():
    with gzip.open(DATA / "degree-1229-odd-trace-scan.json.gz") as source:
        first = [row[1] for row in json.load(source)]
    with (DATA / "degree-1229-first-511.txt").open() as source:
        second = [int(line.split()[1]) for line in source]
    with gzip.open(DATA / "degree-1229-log30.txt.gz", "rt") as source:
        last = [int(line) for line in source]
    start = OFFSET + LENGTH * BLOCK
    if (len(first) != COUNT or len(second) != LENGTH or OFFSET > COUNT * BLOCK
            or not 0 <= start + len(last)*BLOCK - LIMIT//2 < BLOCK):
        raise ArithmeticError("incomplete range")
    return [(0, first), (OFFSET, second), (start, last)]


def replay(backend, mask, start, weights):
    result = subprocess.check_output(
        [backend, str(start), str(len(weights)), "--through-519"],
        input=f"{mask}\n", text=True)
    lines = result.splitlines()
    if len(lines) != len(weights):
        raise ArithmeticError("incomplete replay")
    for i, line in enumerate(lines):
        j, weight, best, *pairs = map(int, line.split())
        lo = 2 * (start + i*BLOCK)
        hi = lo + 2*BLOCK
        expected = [v for m, w in sorted(HITS.items()) if lo < m < hi for v in (w, m)]
        if (j != i or weight != weights[i] or not lo < best < hi or best%2 != 1
                or gcd(best, GROUP) != 1 or pairs != expected):
            raise ArithmeticError(f"replay mismatch for {lo} < m < {hi}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path)
    parser.add_argument("--hits-only", action="store_true")
    args = parser.parse_args()
    if args.hits_only and not args.backend:
        parser.error("--hits-only needs --backend")
    cert = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    mask = int(cert["modulus_hex"], 16)
    field = polynomial(mask)
    for m, w in list(HITS.items()) + [(m, w) for _, w, m in NONUNITS]:
        root = polynomial(2).pow_mod(m, field)
        f = minimal_polynomial(mask_of(root), mask)
        if (not 0 < m < LIMIT or m%2 != 1 or (gcd(m, GROUP) == 1) != (m in HITS)
                or f.bit_length() != N+1 or f.bit_count() != w
                or polynomial(f).compose_mod(root, field) != 0):
            raise ArithmeticError(f"incorrect witness at {m}")
    for start, weights in blocks():
        for i, w in enumerate(weights):
            hits = [v for m, v in HITS.items() if (m//2-start)//BLOCK == i]
            if not 3 <= w <= N or w%2 != 1 or min(w, 520) != min(hits, default=520):
                raise ArithmeticError(f"unexpected block minimum at {start+i*BLOCK}")
            if args.hits_only and hits:
                replay(args.backend.resolve(), mask, start+i*BLOCK, [w])
        if args.backend and not args.hits_only:
            replay(args.backend.resolve(), mask, start, weights)
    if args.backend:
        raw = subprocess.check_output([args.backend.resolve(), "--nonunits"],
                                      input=f"{mask}\n", text=True)
        if [tuple(map(int, line.split())) for line in raw.splitlines()] != NONUNITS:
            raise ArithmeticError("wrong nonunit minima")
    counts = []
    for p, w, m in NONUNITS:
        if m%p or w <= 519:
            raise ArithmeticError("wrong nonunit witness")
        counts.append(((LIMIT-1)//p + 1)//2)
    if (counts != [14561, 11495] or 36871*46703 < LIMIT
            or (LIMIT//2-sum(counts))*2*N != 1319564656048
            or LIMIT*N != 1319628701696):
        raise ArithmeticError("wrong size")
    print("Verified saved minima and witnesses.", sorted(HITS.items()))
    if args.backend:
        print("Replayed nonunits and", "qualifying blocks." if args.hits_only else "all blocks.")


if __name__ == "__main__":
    main()
