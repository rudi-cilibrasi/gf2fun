"""Verify 512 witnesses by FLINT. Use --backend for the exhaustive minimum check.

The generator certificate has its own verifier, check_1229_q1024_logs.py.
Build the backend as described in check_1229_odd_trace_scan.cpp.
"""
import argparse
import gzip
import json
import subprocess
from math import gcd
from pathlib import Path

from check_degree_1229 import GROUP, N
from check_factor_base import DATA, polynomial

BLOCK = 1 << 16
COUNT = 512


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, help="replay all blocks with the compiled scanner")
    parser.add_argument("--record-only", action="store_true", help="check just the 511-term witness")
    args = parser.parse_args()
    if args.record_only and args.backend:
        parser.error("--record-only is incompatible with --backend")
    cert = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    mask = int(cert["modulus_hex"], 16)
    field = polynomial(mask)
    x = polynomial(2)
    record = json.loads((DATA / "degree-1229-primitive-511.json").read_text())
    m, f = record["exponent"], int(record["polynomial_hex"], 16)
    if (m != 134630113 or gcd(m, GROUP) != 1 or field.degree() != N
            or f.bit_length() != N + 1 or f.bit_count() != 511
            or polynomial(f).compose_mod(x.pow_mod(m, field), field) != 0):
        raise ArithmeticError("invalid 511-term witness")
    print("Verified 511 terms at exponent 134630113 relative to the certified generator.")
    if args.record_only:
        return
    with gzip.open(DATA / "degree-1229-odd-trace-scan.json.gz") as source:
        rows = json.load(source)
    if len(rows) != COUNT or field.degree() != N:
        raise ValueError("wrong block count or field")
    for i, (j, weight, m, encoded) in enumerate(rows):
        if j != i or m % 2 != 1 or m // (2 * BLOCK) != i or gcd(m, GROUP) != 1:
            raise ValueError(f"bad exponent in block {i}")
        f = int(encoded, 16)
        if f.bit_length() != N + 1 or f.bit_count() != weight:
            raise ValueError(f"bad polynomial in block {i}")
        if polynomial(f).compose_mod(x.pow_mod(m, field), field) != 0:
            raise ArithmeticError(f"polynomial does not vanish in block {i}")
    print("Verified all 512 primitive witnesses relative to the certified generator.")
    if args.backend:
        result = subprocess.check_output([args.backend.resolve(), "0", str(COUNT)],
                                         input=f"{mask}\n", text=True)
        if [list(map(int, line.split())) for line in result.splitlines()] != [r[:3] for r in rows]:
            raise ArithmeticError("block minima disagree")
        print("Reproduced every block minimum.")
    for bits in range(17, 27):
        end = 1 << (bits - 17)
        w, m = min((w, m) for _, w, m, _ in rows[:end])
        units = end * BLOCK - sum((((1 << bits) - 1) // p + 1) // 2 for p in (36871, 46703))
        print(f"{bits} bits, {units} odd units, best saved weight {w} at {m}")


if __name__ == "__main__":
    main()
