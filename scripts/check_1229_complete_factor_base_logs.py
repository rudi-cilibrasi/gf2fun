"""Combine the three archives and verify g^e=P(g) in the degree-1229 field.

Run with uv run --no-project --with python-flint==0.9.0 python
scripts/check_1229_complete_factor_base_logs.py. The argument --jobs selects
the number of worker processes for the independent field calculation.
"""

import argparse
import csv
import gzip
import json
import os
import struct
import subprocess
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from math import gcd, prod
from pathlib import Path

from check_degree_1229 import COFACTOR, GROUP, N, PRIMES
from check_factor_base import DATA, irreducible, polynomial


def component(path, magic, width, modulus):
    with gzip.open(path, "rb") as stream:
        if stream.read(8) != magic + struct.pack("<I", 52488):
            raise ValueError(f"unexpected archive header in {path.name}")
        result = {}
        previous = 0
        for _ in range(52488):
            row = stream.read(width + 4)
            mask = int.from_bytes(row[:4], "little")
            log = int.from_bytes(row[4:], "little")
            if len(row) != width + 4 or mask <= previous or log >= modulus:
                raise ValueError(f"invalid record in {path.name}")
            result[mask] = log
            previous = mask
        if stream.read(1):
            raise ValueError(f"extra data in {path.name}")
    return result


def full_logarithms():
    """Return every factor-base mask and its canonical exponent modulo 2^1229-1."""
    small = prod(PRIMES[:3])
    prime = PRIMES[3]
    moduli = (small, prime, COFACTOR)
    if prod(moduli) != GROUP or any(gcd(m, GROUP // m) != 1 for m in moduli):
        raise ArithmeticError("invalid CRT decomposition of the group order")
    a = component(DATA / "degree-1229-q1024-small-logs.bin.gz", b"G2S1", 13, small)
    b = component(DATA / "degree-1229-q1024-prime183-logs.bin.gz", b"G2P1", 23, prime)
    with gzip.open(DATA / "degree-1229-q1024-projected-logs.csv.gz", "rt") as stream:
        rows = list(csv.DictReader(stream))
    c = {int(row["mask"]): int(row["exponent"]) for row in rows}
    if (len(rows) != 52488 or a.keys() != b.keys() or a.keys() != c.keys()
            or any(not 0 <= x < COFACTOR for x in c.values())):
        raise ValueError("the projected logarithm collections do not agree on the factor base")
    weights = [(GROUP // m) * pow(GROUP // m, -1, m) for m in moduli]
    result = {p: (a[p]*weights[0] + b[p]*weights[1] + c[p]*weights[2]) % GROUP for p in a}
    degrees = Counter(mask.bit_length()-1 for mask in result)
    if result.get(2) != 1 or degrees != {1:2, 2:1, 4:3, 5:6, 10:99, 20:52377}:
        raise ArithmeticError("unexpected generator anchor or degree distribution")
    return result


_field = None
_powers = None


def initialize(mask):
    global _field, _powers
    _field = polynomial(mask)
    base = polynomial(2)
    _powers = []
    for _ in range((N + 7) // 8):
        window = [polynomial(1)]
        for _ in range(255):
            window.append(window[-1] * base % _field)
        _powers.append(window)
        base = window[-1] * base % _field


def verify_chunk(rows):
    for mask, exponent in rows:
        p = polynomial(mask)
        v = polynomial(1)
        for table, digit in zip(_powers, exponent.to_bytes(len(_powers), "little")):
            if digit:
                v = v * table[digit] % _field
        if v != p or not irreducible(p):
            raise ArithmeticError(f"irreducibility or full-field logarithm failed for mask {mask}")
    return len(rows)


def native_powers(backend, field_mask, rows, jobs, group_order=GROUP):
    """Check full or projected powers for polynomial representatives, including products."""
    if group_order <= 1 or GROUP % group_order:
        raise ValueError("projection order must divide the multiplicative group order")
    mode = ["--full"] if group_order == GROUP else ["--component", str(group_order)]
    with subprocess.Popen([str(backend.resolve()), *mode], stdin=subprocess.PIPE, text=True,
                          env={**os.environ, "OMP_NUM_THREADS": str(jobs)}) as proc:
        print(field_mask, *PRIMES, file=proc.stdin)
        for mask, exponent in rows:
            print(mask, exponent, file=proc.stdin)
        proc.stdin.close()
        if proc.wait():
            raise ArithmeticError("NTL full-field check failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", default=4, type=int)
    parser.add_argument("--backend", type=Path, help="compiled census_1229_factor_base.cpp for NTL powering")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    logs = list(full_logarithms().items())
    record = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    mask = int(record["modulus_hex"], 16)
    f = polynomial(mask)
    if f.degree() != N or not irreducible(f):
        raise ArithmeticError("incorrect generator field")
    if args.backend:
        if any(not irreducible(polynomial(p)) for p, _ in logs):
            raise ArithmeticError("reducible factor-base entry")
        native_powers(args.backend, mask, logs, args.jobs)
    else:
        chunks = [logs[i::args.jobs] for i in range(args.jobs)]
        with ProcessPoolExecutor(args.jobs, initializer=initialize, initargs=(mask,)) as pool:
            if sum(pool.map(verify_chunk, chunks)) != len(logs):
                raise ArithmeticError("incomplete full-field verification")
    indices = Counter(gcd(e, GROUP) for _, e in logs)
    if (indices != {1: 52487, 46703: 1}
            or [p for p, e in logs if gcd(e, GROUP) != 1] != [0x16fec7]):
        raise ArithmeticError("incorrect factor-base order distribution")
    print(f"Verified all {len(logs)} full logarithms in the generator field. Root indices {dict(indices)}.")


if __name__ == "__main__":
    main()
