"""Count exact two-small-prime obstructions for two conjugates of one norm.

Supply the binary census and atlas from check_1229_projection_classes.cpp,
or pass --generate with the compiled executable to reconstruct them.
Requires python-flint, NumPy and SymPy.
"""

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from check_1229_height_two_norm_pairs import load_json, valid
from check_1229_height_two_pair_orders import bank_columns
from check_1229_projection_classes import (
    BYTES,
    N,
    P,
    Q,
    generate,
    read_records,
    support_table,
)
from check_1229_sparse_norm_prime_orbits import CUBIC, LINEAR, SPARSE, require
from check_1229_sparse_norm_prime_orbits import RECEIPT as ORBIT_RECEIPT
from check_1229_sparse_norm_small_counts import classes, sign_table
from check_factor_base import DATA

RECEIPT = DATA / "degree-1229-two-conjugate-small-cover.json"


def positive_orbits():
    """Return the unsigned q-coordinate orbit index and displacement for each residue."""
    index = np.full(Q, -1, dtype=np.int64)
    phase = np.full(Q, -1, dtype=np.int64)
    count = 0
    for r in range(1, Q):
        if index[r] >= 0:
            continue
        y = r
        for j in range(N):
            require(index[y] < 0, "short unsigned orbit")
            index[y], phase[y] = count, j
            y = 2 * y % Q
        require(y == r, "nonperiodic doubling orbit")
        count += 1
    require(count == 38 and index[0] == -1, "incorrect unsigned orbit count")
    return index, phase, count


def atlas_occupancy(census, atlas, size, mixed):
    hashes = load_json(ORBIT_RECEIPT)["small_prime_inputs_sha256"]
    require(
        valid(census, 4 * SPARSE * BYTES, hashes["sparse_census"])
        and valid(atlas, size * BYTES, hashes["atlas"]),
        "incorrect sparse census or atlas",
    )
    index = {key: i for i, (key,) in enumerate(read_records(atlas, size, 1))}
    require(len(index) == size, "atlas classes repeat")
    weights = np.bincount(
        [index[row[0]] for row in read_records(census, SPARSE, 4)], minlength=size
    )
    require(
        Counter(weights[weights > 0].tolist())
        == {1: 202340, 2: 46265, 3: 7050, 4: 777, 5: 81, 6: 7, 8: 1}
        and weights[mixed] == 0,
        "incorrect sparse occupancy",
    )
    require(
        int(weights[:mixed:Q].sum()) == 6 and int(weights[mixed + 1 :].sum()) == 5,
        "small prime exceptions",
    )
    return weights > 0


def excluded_phase_counts(occupied):
    # For a target phase t, the intersection of A-t and t-A has
    # coefficient (1_A * 1_A)(2t). Remove the shift 0 if t belongs to A.
    doubled = 2 * np.arange(N) % N
    counts = []
    for row in occupied:
        row = row.astype(np.int32)
        product = np.convolve(row, row)
        cyclic = product[:N].copy()
        cyclic[:-1] += product[N:]
        counts.append(2 * int(row.sum()) - cyclic[doubled] - row)
    out = np.array(counts)
    require(np.all((out >= 0) & (out < N) & (out % 2 == 0)), "invalid bad-shift count")
    return out


def compute(census, atlas):
    p_reps, p_labels, multiplier = sign_table(P, Q)
    q_reps, q_signed, _ = sign_table(Q, P)
    mixed = len(p_reps) * Q
    valid_pairs = atlas_occupancy(census, atlas, mixed + 1 + len(q_reps), mixed)
    q_labels, phase, clusters = positive_orbits()
    cells = np.repeat(np.arange(len(p_reps)) * clusters, Q - 1) + np.tile(
        q_labels[1:], len(p_reps)
    )
    phases = np.tile(phase[1:], len(p_reps))
    occupied = np.zeros((len(p_reps) * clusters, N), dtype=bool)
    occupied[cells, phases] = valid_pairs[:mixed].reshape(-1, Q)[:, 1:].flatten()
    require(
        len(np.unique(cells * N + phases)) == 570 * N and occupied.sum() == 256511,
        "incorrect phase atlas",
    )
    costs = excluded_phase_counts(occupied)
    _, linear, cubic = bank_columns()
    (anchor,) = [
        r
        for r in load_json("degree-1229-height-two-gauss-bridge.json")["elements"]
        if r["name"] == "W0"
    ]
    powers_p = np.array([pow(2, d, P) for d in range(1, N)])
    powers_q = np.array([pow(2, d, Q) for d in range(1, N)])
    family, histograms = {}, {}
    for name, bank, expected in (("linear", linear, LINEAR), ("cubic", cubic, CUBIC)):
        # The atlas encodes (g^(G/P))^a (g^(G/Q))^b. W0's log is to g.
        a, b = [
            z.astype(np.int64) * (anchor["logarithm"] % p) * pow(q, -1, p) % p
            for z, p, q in zip(bank, (P, Q), (Q, P), strict=True)
        ]
        require(len(a) == len(b) == expected, "wrong norm bank size")
        admitted = (a != 0) & (b != 0)
        if name == "linear":
            require(
                admitted[0]
                and admitted[1142]
                and all(
                    (row[0] + 2048 * row[1142]) % p == 0
                    for row, p in zip(bank, (P, Q), strict=True)
                ),
                "incorrect removed pole row",
            )
            admitted[1142] = False
        a, b = a[admitted], b[admitted]
        normalized = multiplier[a] * b % Q
        cell = p_labels[a] * clusters + q_labels[normalized]
        t = phase[normalized]
        bad = costs[cell, t]
        # Check whole sets of candidate shifts for representative actual norms in
        # the original prime coordinates. Inversion accounts for the minus sign.
        for j in np.unique(np.linspace(0, len(a) - 1, 31, dtype=int)):
            first = classes(
                (np.full(N - 1, a[j]), b[j] * powers_q % Q),
                p_labels,
                multiplier,
                q_signed,
                mixed,
            )
            second = classes(
                (a[j] * powers_p % P, np.full(N - 1, b[j])),
                p_labels,
                multiplier,
                q_signed,
                mixed,
            )
            literal = valid_pairs[first] | valid_pairs[second]
            ds = np.arange(1, N)
            predicted = (
                occupied[cell[j], (t[j] + ds) % N] | occupied[cell[j], (t[j] - ds) % N]
            )
            require(
                np.array_equal(literal, predicted) and literal.sum() == bad[j],
                "original residue control",
            )
        histograms[name] = np.bincount(cell * N + t, minlength=570 * N).reshape(570, N)
        excluded = int(bad.sum())
        choices = len(a) * (N - 1)
        family[name] = {
            "admitted_norms": len(a),
            "choices": choices,
            "excluded_choices": excluded,
            "surviving_choices": choices - excluded,
            "excluded_per_norm_range": [int(bad.min()), int(bad.max())],
        }

    # Independently count every d using boolean union, with no convolution or
    # inclusion-exclusion. Shifts d and -d give the same individual constraint.
    excluded_by_shift = {k: np.zeros(N - 1, dtype=np.int64) for k in family}
    for d in range(1, (N + 1) // 2):
        bad = np.roll(occupied, d, axis=1) | np.roll(occupied, -d, axis=1)
        for name, hist in histograms.items():
            count = np.sum(hist, where=bad, dtype=np.int64)
            excluded_by_shift[name][d - 1] = excluded_by_shift[name][N - d - 1] = count
    for name, row in family.items():
        vector = excluded_by_shift[name]
        require(
            int(vector.sum()) == row["excluded_choices"],
            "two independent full counts disagree",
        )
        surviving = row["admitted_norms"] - vector
        row["survivors_per_shift_range"] = [int(surviving.min()), int(surviving.max())]
        row["excluded_by_shift_le32_sha256"] = hashlib.sha256(
            vector.astype("<u4").tobytes()
        ).hexdigest()
    return {
        "nonzero_joint_classes": int(occupied.sum()),
        "simultaneous_sign_cells": len(occupied),
        "removed_linear_row": 1142,
        "families": family,
    }


def check(census, atlas):
    result = compute(census, atlas)
    require(
        result == json.loads(RECEIPT.read_text()), "two-small-prime receipt differs"
    )
    for name, row in result["families"].items():
        print(
            f"{name}: {row['excluded_choices']:,} excluded and {row['surviving_choices']:,} surviving choices "
            f"among {row['admitted_norms']:,} multipliers; per shift {row['survivors_per_shift_range']} survive."
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tables", nargs="*", type=Path, metavar="TABLE")
    parser.add_argument("--generate", type=Path, metavar="BACKEND")
    args = parser.parse_args()
    if args.generate and not args.tables:
        supports = support_table()
        modulus = int(
            load_json("degree-1229-q1024-certificate.json")["modulus_hex"], 16
        )
        with TemporaryDirectory() as tmp:
            census, atlas = (Path(tmp) / name for name in ("census", "atlas"))
            generate(
                args.generate.resolve(),
                "census",
                f"{len(supports)}\n"
                + "".join(f"{a} {b} {c}\n" for a, b, c, _ in supports),
                census,
            )
            generate(args.generate.resolve(), "atlas", f"{modulus}\n", atlas)
            check(census, atlas)
    elif len(args.tables) == 2 and not args.generate:
        check(*args.tables)
    else:
        parser.error("supply census and atlas files or --generate BACKEND")
