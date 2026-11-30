"""Verify logarithms and the projective orbit census for every sparse reciprocal pair.

Run without arguments to decode the published small-prime digits, check the exact
counts and verify every exceptional row in the sparse polynomial's own field.
The optional --backend is the C++ file of the same name, built with NTL and
OpenMP. It takes --sparse (from check_1229_sparse_norm_prime_orbits.py
--export-sparse), --linear and --cubic (from the cubic census).
"""

import argparse
import csv
import gzip
import hashlib
import os
import subprocess
from collections import Counter
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from check_1229_height_two_norm_pairs import load_json, valid
from check_1229_projection_classes import support_table
from check_1229_sparse_norm_prime_orbits import CUBIC, LINEAR, SPARSE, require
from check_1229_sparse_norm_small_counts import classes, sign_table, split
from check_degree_1229 import GROUP, KNOWN, PRIMES, N
from check_factor_base import DATA, modulus, polynomial

P, Q = PRIMES[:2]
ORBIT = 2 * N
RECEIPT = "degree-1229-sparse-projective-logs.json"
ARCHIVE = DATA / "degree-1229-sparse-projective-digits.bin.gz"


def summarize(raw):
    require(len(raw) == 8 * SPARSE, "incomplete logarithm bank")
    a, b, c, d = np.frombuffer(raw, dtype="<u2").reshape(SPARSE, 4).astype(np.int64).T
    require(
        np.all(a < P) and np.all(b < P) and np.all(c < Q) and np.all(d < Q),
        "invalid small-prime digit",
    )
    first = np.stack((a, b, (b - a) % P), axis=1)
    second = np.stack((c, d, (d - c) % Q), axis=1)
    flags = (first == 0).astype(int) + 2 * (second == 0)
    exceptions = [[int(i), *flags[i].tolist()] for i in np.where(flags.any(axis=1))[0]]
    pr, pi, multiplier = sign_table(P, Q)
    _, qi, _ = sign_table(Q, P)
    joint = classes(
        (first.flatten(), second.flatten()), pi, multiplier, qi, len(pr) * Q
    )
    # Each nonzero signed Frobenius orbit visits each residue once. A zero
    # projection contributes all 2458 conjugates to a single residue.
    hits = []
    for values, labels in ((first, pi), (second, qi)):
        flat = values.flatten()
        zero = int((flat == 0).sum())
        loads = Counter(labels[flat[flat != 0]].tolist())
        hits.append(
            comb(ORBIT * zero, 2) + ORBIT * sum(comb(v, 2) for v in loads.values())
        )
    joint_zero_key = len(pr) * Q
    loads = Counter(joint.tolist())
    both = comb(ORBIT * loads.pop(joint_zero_key, 0), 2) + ORBIT * sum(
        comb(v, 2) for v in loads.values()
    )
    pair_counts = split(comb(3 * SPARSE * ORBIT, 2), *hits, both)
    return {
        "exceptions": exceptions,
        "pair_counts": pair_counts,
        "full_triples": SPARSE - len(exceptions),
        "original_pass": int((flags[:, 0] == 0).sum()),
        "passing_classes": int((flags == 0).sum()),
    }


def sparse_controls(exceptions):
    supports = support_table()
    x = polynomial(2)
    for row, *flags in exceptions:
        require(
            flags[0] == supports[row][3], "sparse root differs from the support census"
        )
        field = modulus(N, supports[row][:3])
        for j, p in enumerate(PRIMES):
            a, b = (value.pow_mod(GROUP // p, field) for value in (x, x + 1))
            require(
                [a == 1, b == 1, a == b] == [bool(v & (1 << j)) for v in flags],
                "native projective order check failed",
            )


def verify_quotient_sets(raw):
    first, second, third, fourth = (
        np.frombuffer(raw, dtype="<u2").reshape(SPARSE, 4).astype(np.int64).T
    )
    p_reps, p_class, _ = sign_table(P, Q)
    q_reps, q_class, _ = sign_table(Q, P)
    require(
        (len(p_reps), len(q_reps)) == (15, 19), "wrong number of nonzero signed orbits"
    )
    ordinary = (first != 0) & (third != 0)
    cells = q_class[third[ordinary]] + len(q_reps) * p_class[first[ordinary]]
    counts = np.bincount(cells, minlength=len(p_reps) * len(q_reps))
    zero = first == 0
    require(
        counts.min() == 1019
        and zero.sum() == 5
        and np.all(third[zero] != 0)
        and len(np.unique(q_class[third[zero]])) == 5,
        "sparse quotient-set extension failed",
    )

    original = [0, 2, 3, 4, 5, 8, 9, 19, 20, 49, 57, 89, 118, 136, 233]
    charts = [0, 3, 26, 377, 13911]
    chart_p = np.stack((first, second, (second - first) % P), axis=1)
    chart_q = np.stack((third, fourth, (fourth - third) % Q), axis=1)
    for a, b, extra in [
        (first[original], third[original], 193926),
        (chart_p[charts].flatten(), chart_q[charts].flatten(), 195321),
    ]:
        require(
            np.all(a != 0)
            and np.all(b != 0)
            and len(np.unique(p_class[a])) == 15
            and len(np.unique(q_class[b])) == 15
            and first[extra] == 0
            and third[extra] != 0
            and q_class[third[extra]] not in q_class[b],
            "incompatible quotient-set certificate",
        )
    return P


def digit_controls(raw, sparse, field_mask):
    field = polynomial(field_mask)
    base = polynomial(2)
    digits = np.frombuffer(raw, dtype="<u2").reshape(SPARSE, 4)
    with sparse.open("rb") as source:
        for row in (0, SPARSE // 2, SPARSE - 1):
            source.seek(160 * row)
            root = polynomial(int.from_bytes(source.read(160), "little"))
            for j, prime in enumerate((P, Q)):
                exponent = GROUP // prime
                for k, value in enumerate((root, root + 1)):
                    lhs = value.pow_mod(exponent, field)
                    rhs = base.pow_mod(exponent * int(digits[row, 2 * j + k]), field)
                    require(lhs == rhs, "small-prime digit differs in the common field")


def export_csv(destination, raw):
    digits = np.frombuffer(raw, dtype="<u2").reshape(SPARSE, 4)
    with destination.open("w", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(
            (
                "row",
                "a",
                "b",
                "c",
                "r_mod_36871",
                "r_plus_one_mod_36871",
                "r_mod_46703",
                "r_plus_one_mod_46703",
            )
        )
        for row, (support, logs) in enumerate(
            zip(support_table(), digits, strict=True)
        ):
            writer.writerow((row, *support[:3], *logs))


def main(args):
    record = load_json(RECEIPT)
    raw = gzip.decompress(ARCHIVE.read_bytes())
    require(
        hashlib.sha256(raw).hexdigest() == record["digits_le16_sha256"],
        "changed logarithm bank",
    )
    summary = summarize(raw)
    require(
        all(record.get(k) == v for k, v in summary.items()), "projective counts differ"
    )
    sparse_controls(summary["exceptions"])
    print(
        "Verified sharp pairwise quotient families of",
        verify_quotient_sets(raw),
        "roots or projective images.",
    )
    if args.export:
        export_csv(args.export, raw)
    print(
        "Verified",
        summary["full_triples"],
        "reciprocal sparse pairs with all six images passing the four known primes.",
    )
    if args.backend:
        previous = load_json("degree-1229-sparse-norm-prime-orbits.json")["inputs"]
        norms = load_json("degree-1229-height-two-cubic-census.json")
        require(
            valid(
                args.sparse,
                160 * SPARSE,
                previous["sparse_generator_coordinates_sha256"],
            )
            and valid(args.linear, 160 * LINEAR, norms["coordinates_sha256"])
            and valid(args.cubic, 160 * CUBIC, norms["cubic_coordinates_sha256"]),
            "incorrect field inputs",
        )
        (model,) = [
            v for v in load_json("degree-1229-frobenius-models.json") if v["q"] == 1024
        ]
        f = int(model["modulus_hex"], 16)
        digit_controls(raw, args.sparse, f)
        env = dict(os.environ, OMP_NUM_THREADS=str(args.threads))

        def run(params, numbers):
            return subprocess.run(
                [args.backend.resolve(), *params],
                input=" ".join(map(str, numbers)),
                text=True,
                env=env,
                stdout=subprocess.PIPE,
                check=True,
            ).stdout.splitlines()

        cofactor = run([args.linear, args.cubic, args.sparse], [f, KNOWN])
        require(
            cofactor
            == [
                "repeat 0 1142",
                "rows 1833416 classes 1833415 short 0 repeat_groups 1 mixed 0",
            ],
            "cofactor orbit separation failed",
        )
        expected = [
            "exception " + " ".join(map(str, row)) for row in summary["exceptions"]
        ]
        expected.extend(f"prime {p} classes {3 * SPARSE}" for p in PRIMES[2:])
        expected.append(f"primary rows {SPARSE}")
        with TemporaryDirectory() as temp:
            digits = Path(temp) / "digits.bin"
            primary = run(["--primary", args.sparse, digits], [f, *PRIMES])
            require(
                primary == expected and digits.read_bytes() == raw,
                "known-primary replay failed",
            )
        print("Verified all projected orbits and regenerated every small-prime digit.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("backend", "sparse", "linear", "cubic"):
        parser.add_argument("--" + name, type=Path)
    parser.add_argument(
        "--export",
        type=Path,
        metavar="CSV",
        help="export taps and the four logarithm digits",
    )
    parser.add_argument("--threads", type=int, default=6)
    args = parser.parse_args()
    inputs = (args.backend, args.sparse, args.linear, args.cubic)
    if args.threads < 1 or (any(inputs) and not all(inputs)):
        parser.error("the native replay takes a backend and all three coordinate banks")
    main(args)
