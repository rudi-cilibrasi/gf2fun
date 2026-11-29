"""Compare powers of six sparse roots with pairs of known quaternary norms.

Build the companion interval scanner with C++17 and OpenMP. The second
backend is built from check_1229_prescribed_norm_powers.cpp with C++17 and NTL.
"""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

from check_1229_q512_norm_root_descent import packed
from check_1229_quaternary_fibre_logs import absolute_value
from check_1229_quaternary_anchor_bridge import (
    ARCHIVE,
    CERTIFICATE,
    HEADER,
    M,
    sparse_roots,
)
from check_1229_q256_quintic_models import model_field
from check_degree_1229 import N
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of

BOUND = 306915609028624514345


def inputs():
    bridge = json.loads(CERTIFICATE.read_text())
    raw = gzip.decompress(ARCHIVE.read_bytes())
    if hashlib.sha256(raw).hexdigest() != bridge["norms"]["sha256_uncompressed"]:
        raise ArithmeticError("incorrect norm archive")
    magic, count, kw, vw = HEADER.unpack_from(raw)
    if (magic, count, kw, vw) != (b"G4B1", 245974, 11, 13) or len(
        raw
    ) != HEADER.size + count * (kw + vw):
        raise ArithmeticError("incorrect norm archive layout")
    records = []
    for i in range(HEADER.size, len(raw), kw + vw):
        key = int.from_bytes(raw[i : i + kw], "little")
        log = int.from_bytes(raw[i + kw : i + kw + vw], "little")
        records.append((key, log))
    if records[0] != (4, bridge["log_g_w"]) or any(log >= M for _, log in records):
        raise ArithmeticError("incorrect norm archive normalization")
    pins = json.loads((DATA / "degree-1229-q512-prescribed-quartics.json").read_text())
    new = [(packed(row["place"]), int(row["log"])) for row in pins["rows"]]
    with gzip.open(DATA / "degree-1229-q512-prescribed-subtree.json.gz", "rt") as fp:
        new.extend(
            (packed((u, v)), int(log))
            for u, v, _, log, *_ in json.load(fp)["numerical"]
        )
    if len({key for key, _ in new}) != 94 or {key for key, _ in new} & {
        key for key, _ in records
    }:
        raise ArithmeticError("new and old norms overlap")
    return bridge, sorted(new), records


def find(scanner, small, large, bound):
    payload = (
        " ".join(map(str, [M, bound, len(small), len(large), *small, *large])) + "\n"
    )
    out = subprocess.run(
        [scanner], input=payload, text=True, stdout=subprocess.PIPE, check=True
    )
    lines = out.stdout.splitlines()
    if not lines or lines.pop() != f"TOTAL {len(small)} {len(large)}":
        raise ArithmeticError("incomplete interval census")
    return [tuple(map(int, line.split())) for line in lines]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("scanner", type=Path)
    p.add_argument("field_backend", type=Path)
    args = p.parse_args()
    scanner = args.scanner.resolve()
    # Put a planted solution exactly at each endpoint and across the residue wrap.
    for a, b in [
        (1, BOUND + 1),
        (BOUND + 1, 1),
        (M - 1, BOUND - 1),
        (BOUND - 1, M - 1),
    ]:
        m = (b - a + M // 2) % M - M // 2
        if (0, 0, 1, 0, 0, m) not in find(scanner, [a], [b], BOUND):
            raise ArithmeticError("missed an interval endpoint")
    bridge, new, old = inputs()
    field, omega = model_field(669, 20, q=512)
    binary = next(
        row
        for row in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
        if row["q"] == 1024
    )
    generator = polynomial(int(bridge["g_in_quaternary_hex"], 16))
    if polynomial(int(binary["modulus_hex"], 16)).compose_mod(generator, field) != 0:
        raise ArithmeticError("incorrect common binary generator")
    roots = list(sparse_roots(binary))
    for (taps, root_hex, root_log), cert in zip(roots, bridge["sparse"], strict=True):
        if root_log != cert["log_g"] or list(taps) != cert["taps"]:
            raise ArithmeticError("incorrect sparse root")
        scale = pow(root_log, -1, M)
        small = [log * bridge["log_g_w"] * scale % M for _, log in new]
        large = [log * scale % M for _, log in old]
        hits = find(scanner, small, large, BOUND)
        root = polynomial(int(root_hex, 16)).compose_mod(generator, field)
        payload = [
            str(x)
            for x in [
                mask_of(field),
                mask_of(omega),
                mask_of(root),
                *taps,
                len(hits) + 1,
            ]
        ]
        for a, i, s, b, j, m in hits:
            if abs(m) > BOUND or (m + (s << i) * small[a] - (1 << j) * large[b]) % M:
                raise ArithmeticError("incorrect projected interval candidate")
            payload.extend(map(str, [new[a][0], i, s, old[b][0], j, m]))
        # In the degree-two extension the norm of sqrt(r) is r. This plants
        # a nonzero power with a prescribed norm on each of the six roots.
        plant_a = new[0][0]
        plant_value = (
            root.pow_mod(1 << (N - 1), field) * absolute_value(plant_a, omega, field)
        ) % field
        plant_b = packed((mask_of(plant_value), 0))
        payload.extend(map(str, [plant_a, 5, 1, plant_b, 5, 32]))
        run = subprocess.run(
            [args.field_backend.resolve()],
            input=" ".join(payload) + "\n",
            text=True,
            stdout=subprocess.PIPE,
            check=True,
        )
        expected = [
            f"MATCH {plant_a} 5 1 {plant_b} 5 32",
            f"TOTAL {len(hits) + 1} MATCHES 1",
        ]
        if run.stdout.splitlines() != expected:
            raise ArithmeticError(run.stdout)
        nearest = min(abs(h[-1]) for h in hits)
        print(
            f"{taps}: {len(hits)} projected candidates, minimum |m| {nearest}, no field match.",
            flush=True,
        )


if __name__ == "__main__":
    main()
