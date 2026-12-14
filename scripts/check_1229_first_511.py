"""Check the first exponents attaining weights below 523 and 517 for the q=1024 generator.

Use --backend with the compiled check_1229_odd_trace_scan.cpp to reproduce
both the initial and the extension scans. Without it only saved minima and
the three attaining polynomials are checked.
"""
import argparse
import gzip
import json
from math import gcd
from pathlib import Path
import subprocess

from check_1229_odd_trace_scan import BLOCK, COUNT, DATA, GROUP, N, polynomial

OFFSET = 33_508_160
LENGTH = 516


def replay(backend, mask, offset, rows):
    result = subprocess.check_output([backend.resolve(), str(offset), str(len(rows))],
                                     input=f"{mask}\n", text=True)
    if [list(map(int, line.split())) for line in result.splitlines()] != rows:
        raise ArithmeticError("scan differs from saved minima")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path)
    args = parser.parse_args()
    cert = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    mask = int(cert["modulus_hex"], 16)
    with gzip.open(DATA / "degree-1229-odd-trace-scan.json.gz") as source:
        first = json.load(source)
    with (DATA / "degree-1229-first-511.txt").open() as source:
        extra = [list(map(int, line.split())) for line in source]
    base = [row[:3] for row in first]
    if len(first) != COUNT or len(extra) != LENGTH or OFFSET > COUNT*BLOCK:
        raise ValueError("gap or incomplete block list")
    for start, rows in ((0, base), (OFFSET, extra)):
        for i, (j, w, m) in enumerate(rows):
            if (i != j or not m % 2 or gcd(m, GROUP) != 1 or (m//2-start)//BLOCK != i
                    or w > N or w < 3 or w % 2 == 0):
                raise ValueError(f"incorrect block at offset {start}, index {i}")
        if args.backend:
            replay(args.backend, mask, start, rows)
    if (min(row[1:] for row in base[:256]) != [523, 8767467]
            or min(row[1:] for row in base + extra[:-1]) != [517, 48409063]
            or min(r[1] for r in extra[:-1]) != 521
            or extra[-1][1:] != [511, 134630113]
            or 2*(OFFSET+(LENGTH-1)*BLOCK) < 2**27):
        raise ArithmeticError("incorrect minima or insufficient range")
    # A block minimum can hide an earlier record in its own block.
    # Search one shifted block ending immediately before each new record.
    for rows, start, m, target, previous in (
            (base, 0, 48409063, 523, [0, 531, 48293045]),
            (extra, OFFSET, 134630113, 517, [0, 541, 134609891])):
        index = (m//2-start)//BLOCK
        shifted = m//2-BLOCK
        if (rows[index][2] != m or min(r[1] for r in rows[:index]) < target
                or start + index*BLOCK < shifted or previous[1] < target
                or not 2*shifted < previous[2] < m):
            raise ArithmeticError("incorrect record boundary")
        if args.backend:
            replay(args.backend, mask, shifted, [previous])
    units = 134630113//2 - sum((134630112//p+1)//2 for p in (36871, 46703))
    if units != 67311789 or units*2*N != 165452377362:
        raise ArithmeticError("wrong orbit count")
    record = json.loads((DATA / "degree-1229-primitive-511.json").read_text())
    field = polynomial(mask)
    best = min(first, key=lambda row: row[1:3])
    earlier = min(first[:256], key=lambda row: row[1:3])
    for w, m, encoded in (earlier[1:], best[1:], (511, 134630113, record["polynomial_hex"])):
        f = int(encoded, 16)
        if (f.bit_count() != w or f.bit_length() != N+1
                or polynomial(f).compose_mod(polynomial(2).pow_mod(m, field), field) != 0):
            raise ArithmeticError("wrong witness")
    print("Replayed both ranges." if args.backend else "Checked saved minima and three witnesses.")
    print("First drops below 523 and 517 at 48409063 and 134630113, respectively.")


if __name__ == "__main__":
    main()
