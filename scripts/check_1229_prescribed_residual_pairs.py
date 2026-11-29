"""Test the actual residual products of the prescribed q512 root equations.

Compile check_1229_norm_pair_residues.cpp with C++17, -O3 and OpenMP, and
pass the executable. The test also covers cubes, fifth and seventh powers of
the six roots with a verified logarithm modulo the three-prime product.
"""

import argparse
import gzip
import json
from pathlib import Path
import subprocess

from check_1229_prescribed_norm_intervals import inputs
from check_1229_q256_quintic_models import model_field
from check_1229_quaternary_anchor_bridge import M
from check_degree_1229 import GROUP, N
from check_factor_base import DATA, polynomial


def scan(backend, logs, targets):
    payload = " ".join(map(str, [M, len(logs), len(targets), *logs, *targets])) + "\n"
    run = subprocess.run(
        [backend], input=payload, text=True, stdout=subprocess.PIPE, check=True
    )
    summaries = {}
    hits = set()
    for line in run.stdout.splitlines():
        parts = line.split()
        if parts[0] == "MATCH":
            row = tuple(map(int, parts[1:]))
            target, t, b, sg, a, i, sign = row
            if ((targets[target] << t) + sg * logs[b] - sign * (logs[a] << i)) % M:
                raise ArithmeticError("incorrect exact projected match")
            hits.add(row)
        elif (
            len(parts) == 6
            and parts[0] == "TARGET"
            and parts[2] == "COMPARISONS"
            and parts[4] == "MATCHES"
        ):
            summaries[int(parts[1])] = (int(parts[3]), int(parts[5]))
        else:
            raise ArithmeticError(line)
    if set(summaries) != set(range(len(targets))) or any(
        queries != 2 * N * len(logs) or count != sum(row[0] == k for row in hits)
        for k, (queries, count) in summaries.items()
    ):
        raise ArithmeticError("incomplete orbit comparison")
    return hits


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("backend", type=Path)
    args = p.parse_args()
    backend = args.backend.resolve()
    small = [36871 * 17, 39, 123456789]
    plants = [((small[0] << 23) - small[1]) % M, (-(small[2] << 118) + small[0]) % M]
    expected = {(0, 0, 1, 1, 0, 23, 1), (1, 0, 0, -1, 2, 118, -1)}
    if not expected <= scan(backend, small, plants):
        raise ArithmeticError("signed or zero-residue planted orbit missed")
    bridge, new, old = inputs()
    logs = [e * bridge["log_w_g"] % M for _, e in old] + [e % M for _, e in new]
    field, omega = model_field(669, 20, q=512)
    anchor = polynomial(2).pow_mod((1 << N) + 1, field)
    mu = anchor.pow_mod(GROUP // M, field)
    if any(mu.pow_mod(M // p, field) == 1 for p in bridge["primes"]):
        raise ArithmeticError("deficient projected norm generator")
    with gzip.open(DATA / "degree-1229-q512-norm-root-descent.json.gz", "rt") as fp:
        roots = json.load(fp)["records"]
    pins = json.loads((DATA / "degree-1229-q512-prescribed-quartics.json").read_text())[
        "rows"
    ]
    with gzip.open(DATA / "degree-1229-q512-prescribed-subtree.json.gz", "rt") as fp:
        second = json.load(fp)
    targets = {}
    for row in roots:
        (ref,) = [s for s in bridge["sparse"] if s["taps"] == row["taps"]]
        r = polynomial(int(row["root"], 16))
        actual = r.pow_mod(GROUP // M, field)
        value = mu.pow_mod(ref["log_w"], field)
        for j in range(N):
            if value == actual:
                break
            value = value * value % field
        else:
            raise ArithmeticError(
                "root is outside the recorded projected Frobenius orbit"
            )
        rlog = (ref["log_w"] << j) % M
        unpeeled = ((rlog << (row["j"] + 10)) - int(row["halved_known_log"])) % M
        targets[row["name"]] = unpeeled
        for pin in pins:
            if pin["target"] != row["name"]:
                continue
            exponent = (unpeeled + int(pin["log"])) % M
            targets[(row["name"], tuple(pin["place"]))] = exponent
            if row["name"] == second["target"] and pin["place"] == second["prescribed"]:
                targets["second"] = (
                    512 * exponent + int(second["numerical_offset"])
                ) % M
    for root in bridge["sparse"]:
        for k in (3, 5, 7):
            targets[tuple(root["taps"]), k] = root["log_w"] * k % M
    if len(targets) != 29 or len(set(targets.values())) != 29:
        raise ArithmeticError("incorrect target count")
    hits = scan(backend, logs, list(targets.values()))
    if hits:
        raise ArithmeticError(f"Projected candidate relations: {sorted(hits)}")
    print(
        f"All {len(targets)} targets exclude every signed product of two independently "
        f"conjugated norms from {len(logs):,} places modulo the three-prime product."
    )


if __name__ == "__main__":
    main()
