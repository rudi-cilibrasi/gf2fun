"""Replay the rational-power search for cofactor logarithms of actual sparse roots.

Use the three original binary coordinate banks from the projective census in
HANDOFF.md. Build the C++17 sources check_1229_sparse_projective_logs.cpp and
check_1229_norm_power_transfers.cpp with -O3 -march=native -fopenmp -lntl -lgmp
(libraries after the source). Scratch holds 192 MB of reusable polynomials.
"""

import argparse
import os
import subprocess
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

from check_1229_height_two_norm_pairs import load_json, require, valid
from check_1229_sparse_norm_prime_orbits import CUBIC, LINEAR, SPARSE
from check_degree_1229 import COFACTOR, KNOWN, N
from check_factor_base import polynomial

RECEIPT = "degree-1229-norm-power-transfers.json"


def check_field_samples(coordinates, projections, rows, field):
    with coordinates.open("rb") as values, projections.open("rb") as polys:
        for i in (0, rows // 2, rows - 1):
            values.seek(160 * i)
            polys.seek(160 * i)
            z = polynomial(int.from_bytes(values.read(160), "little")).pow_mod(
                KNOWN, field
            )
            f = polynomial(int.from_bytes(polys.read(160), "little"))
            require(
                z not in (0, 1) and f.degree() == N and f.compose_mod(z, field) == 0,
                "sample projection polynomial failed in the original field",
            )


def replay(args):
    record = load_json(RECEIPT)
    n = load_json("degree-1229-height-two-cubic-census.json")
    s = load_json("degree-1229-sparse-norm-prime-orbits.json")["inputs"]
    (model,) = [
        m for m in load_json("degree-1229-frobenius-models.json") if m["q"] == 1024
    ]
    field_mask = int(model["modulus_hex"], 16)
    env = dict(os.environ, OMP_NUM_THREADS=str(args.threads))
    args.work_dir.mkdir(parents=True, exist_ok=True)
    banks = []
    for label, rows, fingerprint in (
        ("sparse", SPARSE, s["sparse_generator_coordinates_sha256"]),
        ("linear", LINEAR, n["coordinates_sha256"]),
        ("cubic", CUBIC, n["cubic_coordinates_sha256"]),
    ):
        original = getattr(args, label)
        require(
            valid(original, 160 * rows, fingerprint), f"incorrect {label} coordinates"
        )
        path = args.work_dir / (label + ".poly")
        expected_digest = record["projected_polynomial_sha256"][label]
        if not valid(path, 160 * rows, expected_digest):
            with TemporaryDirectory(dir=args.work_dir) as tmp:
                dest = Path(tmp) / path.name
                subprocess.run(
                    [
                        args.projector.resolve(),
                        "--projected-polynomials",
                        original,
                        str(rows),
                        dest,
                    ],
                    input=f"{field_mask} {KNOWN}\n",
                    text=True,
                    check=True,
                    env=env,
                )
                require(
                    valid(dest, 160 * rows, expected_digest),
                    f"incorrect {label} projection polynomials",
                )
                dest.replace(path)
        check_field_samples(original, path, rows, polynomial(field_mask))
        banks.append(path)
    a, b = record["maximum_odd_powers"]
    require(
        (a, b) == (2047, 127)
        and all(gcd(i, COFACTOR) == 1 for i in range(1, a + 1, 2)),
        "incorrect or nonunit exponents",
    )
    count = sum(gcd(i, j) == 1 for i in range(1, a + 1, 2) for j in range(1, b + 1, 2))
    require(
        count == record["coprime_odd_ratios"]
        and count * SPARSE * (LINEAR + CUBIC) == record["row_ratio_choices"],
        "incorrect number of tested ratios",
    )
    report = subprocess.run(
        [args.scanner.resolve(), *banks, str(a), str(b)],
        check=True,
        text=True,
        stdout=subprocess.PIPE,
        env=env,
    ).stdout
    print(report, end="", flush=True)
    require(
        report.splitlines() == record["scan_lines"],
        "full transfer census disagrees with receipt",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("projector", "scanner", "sparse", "linear", "cubic", "work-dir"):
        parser.add_argument("--" + arg, type=Path, required=True)
    parser.add_argument("--threads", type=int, default=6)
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    replay(args)
