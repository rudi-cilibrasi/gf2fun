"""Verify the (6,246) reducible cubic norm census and its real circle logarithms.

Run with NumPy, SymPy and python-flint. --sparse-backend takes the NTL executable
built from check_1229_height_two_cubic_norms.cpp together with --signed-bank and
--projected-roots. --generator and --orders-backend replay both small-prime
logarithms and all large-prime tests from the original finite field.
Build --generator from check_1229_height_two_norm_pairs.cpp and --orders-backend
from check_1229_height_two_cubic_orders.cpp with -O3 -march=native -std=c++17
-fopenmp -lntl -lgmp (link libraries after the source). --export writes one
row per irreducible cubic, ordered by its two Hermitian coefficients a,c.
"""

import argparse
import csv
import gzip
import hashlib
import json
import os
import subprocess
from math import gcd
from multiprocessing import get_context
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

import numpy as np
from check_1229_height_two_norm_pairs import (
    digest,
    labels,
    load_json,
    model_parameters,
    require,
)
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_height_two_translated_circles import model, scalar_table
from check_degree_1229 import COFACTOR, PRIMES
from check_factor_base import DATA
from flint import fmpz_mod_poly_ctx

Q = 1024
SIZE = Q * (Q + 1) // 2
TOTAL = ((2 * Q**3 + Q) // 3, Q**3 - Q**2)
RECORD = DATA / "degree-1229-height-two-cubic-census.json"
SECOND = DATA / "degree-1229-height-two-46703.bin.gz"


def transform(values):
    """Apply the unnormalized binary Walsh transform along the last axis."""
    width = 1
    while width < values.shape[-1]:
        blocks = values.reshape(*values.shape[:-1], -1, 2 * width)
        left = blocks[..., :width].copy()
        right = blocks[..., width:]
        blocks[..., :width] = left + right
        blocks[..., width:] = left - right
        width *= 2


def circle_logs(logs, modulus, geometry):
    """All real circle sums by the Fourier slice identity on the additive plane."""
    masks, _, children, parents, split, compact = geometry
    trace, norm = np.divmod(masks, Q)
    dtype = np.int64 if modulus <= PRIMES[1] else object
    logs = np.asarray(logs, dtype=dtype)
    values = np.zeros((Q, Q), dtype=dtype)
    values[trace, norm] = logs * (1 + (trace != 0))
    affine = values.sum(axis=1) % modulus
    transform(values)
    values = values.T.copy()
    transform(values)
    # values[v,u] is the transform at the trace frequency u and norm frequency v.
    coords, mul, squares, inv, _ = scalar_table()
    parity = np.array([i.bit_count() % 2 for i in range(Q)])
    dual = np.zeros((Q, Q), dtype=np.int32)
    for j in range(10):
        dual |= parity[coords[None, :] & mul[:, 1 << j, None]].astype(np.int32) << j
    sums = values[coords[None, :], dual].copy()
    transform(sums)
    sums = (sums // Q) % modulus
    # Directly check the Fourier-slice construction on every bin at three slopes.
    for b in (0, 1, 847):
        check = [0] * Q
        for i, d in enumerate((norm ^ mul[b, trace]).tolist()):
            check[d] += int(logs[i]) * (1 + int(trace[i] != 0))
        require(list(sums[b]) == [x % modulus for x in check], "wrong Radon transform")
    all_logs = np.append(logs, 0)
    poles = sum(int(x) for x in all_logs[children[-1]])
    require(
        Q * poles % modulus == modulus - 1
        and np.all(
            (all_logs[parents] + Q * (poles - all_logs[children[parents]].sum(axis=1))) % modulus == 0
        )
        and np.all((sums.flat[split] + Q * (poles - all_logs[compact].sum(axis=1))) % modulus == 0),
        "incorrect pole, pullback or split compact equation",
    )
    selection = np.ones((Q, Q), dtype=bool)
    selection[coords, squares] = False
    selection.flat[split] = False
    keys = np.flatnonzero(selection)
    require(len(keys) == 349531 and keys[0] >= Q, "incorrect irreducible compact census")
    # Normalize the real Hermitian coefficient of T^q to one. In the
    # missing affine chart the finite roots have trace c, with infinity once.
    b, d = np.divmod(keys, Q)
    den = squares ^ coords ^ 246
    finite = den != 0
    with_root = np.unique((coords ^ mul[6, inv[den]])[finite])
    lines = np.setdiff1d(coords, with_root)
    require(len(lines) == 336, "incorrect affine compact census")
    labels = np.concatenate((lines, Q * inv[b] + mul[d, inv[b]]))
    numerators = np.concatenate((affine[lines], sums.flat[keys])) - 1
    order = np.argsort(labels)
    require(len(np.unique(labels)) == 349867, "duplicate projective cubic")
    return labels[order], (numerators[order] * pow(2 * Q, -1, modulus)) % modulus


def projective_counts():
    coords, mul, squares, inv, _ = scalar_table()
    results = []
    for u, v in ((3, 1019), (6, 246), (6, 285), (6, 454), (7, 88)):
        k = u ^ v
        e = int(np.sum((coords[1:] ^ mul[v, inv[1:]]) == mul[k, inv[v]]))
        t = int(np.sum((mul[coords, squares] ^ mul[v, coords]) == k))
        n = Q * Q - Q + 1 + Q * e - t
        require(n % 3 == 0, "nonintegral cubic count")
        results.append([u, v, e, t, n // 3])
    return results


def failures(raw, modulus):
    logs = np.asarray(raw, dtype=np.int64)
    real = logs[:Q] * pow(2, -1, modulus) % modulus
    residues, counts = np.unique(real, return_counts=True)
    hist = dict(zip(residues.tolist(), counts.tolist()))

    def multiplicities(array):
        return sum(hist.get(int(v) % modulus, 0) for v in array.flat)

    irr = logs[Q:]
    pairs = (real[:, None] + real[None, :]) % modulus
    triples = (
        multiplicities(-pairs) + 3 * multiplicities(-2 * real) + 2 * sum(3 * v % modulus == 0 for v in real)
    ) // 6
    # The variables exchanged in a transposition of three factors leave values 2a+b.
    polynomials = triples + multiplicities(-irr)
    fractions = (
        (multiplicities(pairs) + multiplicities(2 * real)) // 2 + multiplicities(irr) - Q * hist.get(0, 0)
    )
    return int(polynomials), int(fractions)


def small_counts(first, second):
    p, h = PRIMES[:2]
    both = first.astype(np.int64) + p * ((second.astype(np.int64) - first) * pow(p, -1, h) % h)
    singles = [failures(x, m) for x, m in ((first, p), (second, h), (both, p * h))]
    return [[t - a - b + c, a - c, b - c, c] for t, a, b, c in zip(TOTAL, *singles)]


def _init_evaluation(coefficients, quadratics):
    global _root_polynomial, _quadratic_logs
    _root_polynomial = fmpz_mod_poly_ctx(COFACTOR)(coefficients)
    _quadratic_logs = quadratics


def _product_at_block(task):
    sign, start = task
    xs = [sign * v % COFACTOR for v in _quadratic_logs[start : start + 2048]]
    product = 1
    for value in _root_polynomial.multipoint_evaluate(xs):
        product = product * int(value) % COFACTOR
    return product


def cofactor_check(logs, jobs=1):
    # A gcd of all sums/differences with every quadratic logarithm tests every
    # cubic polynomial and fraction at once. Cancellations add only linear values.
    real = [v * pow(2, -1, COFACTOR) % COFACTOR for v in logs[:Q]]
    quads = logs[Q:] + [(a + b) % COFACTOR for i, a in enumerate(real) for b in real[i:]]
    require(len(quads) == Q**2, "incorrect list of monic quadratics")
    ring = fmpz_mod_poly_ctx(COFACTOR)
    poly = ring.one()
    for v in real:
        poly *= ring([-v, 1])
    coefficients = [int(c) for c in poly]
    out = []
    with get_context().Pool(jobs, initializer=_init_evaluation, initargs=(coefficients, quads)) as pool:
        for sign in (-1, 1):
            acc = 1
            for part in pool.imap_unordered(
                _product_at_block, ((sign, i) for i in range(0, len(quads), 2048))
            ):
                acc = acc * part % COFACTOR
            print("C product", sign, acc, "gcd", gcd(acc, COFACTOR), flush=True)
            out.append(acc)
    return out


def check(args):
    record = json.loads(RECORD.read_text())
    raw = [
        gzip.decompress(path.read_bytes())
        for path in (DATA / "degree-1229-height-two-radon-36871.bin.gz", SECOND)
    ]
    digits = [np.frombuffer(data, dtype="<u2") for data in raw]
    for j in range(2):
        require(
            len(digits[j]) == SIZE
            and digits[j][0] == 1
            and digits[j].max() < PRIMES[j]
            and hashlib.sha256(raw[j]).hexdigest() == record["small_log_sha256"][j],
            "wrong log archive",
        )
    counts = small_counts(*digits)
    require(counts == record["primary_counts"], "primary census differs")
    require(projective_counts() == record["projective_counts"], "wrong projective census")
    print("Polynomial and fraction counts by the four known-prime indices:", counts, flush=True)
    geometry = model()
    profiles = []
    for i, (z, p) in enumerate(zip(digits, PRIMES[:2])):
        keys, exponents = circle_logs(z, p, geometry)
        packed = np.asarray(exponents, dtype="<u2").tobytes()
        require(
            hashlib.sha256(packed).hexdigest() == record["cubic_log_sha256"][i], "wrong real cubic logs"
        )
        profiles.append(exponents)
    require(
        [int(np.count_nonzero(v == 0)) for v in profiles] == record["cubic_primary_zeros"],
        "incorrect primary failure count for irreducible cubics",
    )
    print("Verified both small-prime logs for", len(keys), "distinct irreducible cubics.", flush=True)
    if args.sparse_backend:
        cert = load_json("degree-1229-height-two-norm-pairs.json")
        require(
            digest(args.signed_bank) == cert["sha256"]["signed"]
            and digest(args.projected_roots)
            == load_json("degree-1229-sparse-root-products.json")["projected_sha256"],
            "wrong sparse target or signed norm bank",
        )
        proc = subprocess.run(
            [args.sparse_backend.resolve(), args.projected_roots, args.signed_bank],
            env=dict(os.environ, OMP_NUM_THREADS=str(args.jobs)),
            capture_output=True,
            text=True,
            check=True,
        )
        require(
            proc.stdout.strip()
            == f"cubic polynomials {TOTAL[0]} coprime fractions {TOTAL[1]} exact matches 0",
            "unexpected sparse norm match or incomplete scan",
        )
        print(proc.stdout.strip(), flush=True)
    if args.cofactor:
        logs = cofactor_exponents(args.cofactor)
        keys, cofactor_values = circle_logs(logs, COFACTOR, geometry)
        profiles.append(cofactor_values)
        if "cubic_C_sha256" in record:
            from collections import Counter

            width = (COFACTOR.bit_length() + 7) // 8
            fingerprint = hashlib.sha256()
            indices = Counter()
            for a, b, e in zip(*profiles):
                e = int(e)
                fingerprint.update(e.to_bytes(width, "little"))
                indices[gcd(e, COFACTOR) * (1 if a else PRIMES[0]) * (1 if b else PRIMES[1])] += 1
            require(
                fingerprint.hexdigest() == record["cubic_C_sha256"]
                and dict(indices) == {int(k): v for k, v in record["irreducible_cubic_indices"].items()},
                "incorrect irreducible cubic exponents or indices",
            )
        print(
            "Irreducible cubics with unit cofactor exponent:",
            sum(gcd(int(x), COFACTOR) == 1 for x in cofactor_values),
            flush=True,
        )
    if args.generator:
        (full,) = [r for r in load_json("degree-1229-frobenius-models.json") if r["q"] == Q]
        model_input = " ".join(map(str, model_parameters(full, [6, 246])))
        order_input = " ".join(map(str, [int(full["modulus_hex"], 16), *PRIMES]))
        with TemporaryDirectory() as directory:
            w = Path(directory)
            (w / "labels").write_bytes(labels())
            env = dict(os.environ, OMP_NUM_THREADS=str(args.jobs))
            subprocess.run(
                [args.generator.resolve(), "--coordinates", w / "labels", w / "coordinates"],
                input=model_input,
                text=True,
                env=env,
                check=True,
            )
            require(
                digest(w / "coordinates") == record["coordinates_sha256"],
                "incorrect original field coordinates",
            )
            c = subprocess.run(
                [args.orders_backend.resolve(), w / "coordinates", w / "digits"],
                input=order_input,
                text=True,
                capture_output=True,
                env=env,
                check=True,
            )
            require(
                c.stdout.strip() == f"primary logarithm rows {SIZE} large exceptions 0"
                and np.array_equal(
                    np.fromfile(w / "digits", dtype="<u2").reshape(-1, 2), np.stack(digits, axis=1)
                ),
                "incorrect digit or unexpected large-prime exception",
            )
            np.asarray(keys, dtype="<u4").tofile(w / "cubic-keys")
            subprocess.run(
                [args.generator.resolve(), "--cubics", w / "cubic-keys", w / "cubics", w / "projections"],
                input=model_input,
                text=True,
                env=env,
                check=True,
            )
            require(
                digest(w / "cubics") == record["cubic_coordinates_sha256"]
                and digest(w / "projections") == record["cubic_projections_sha256"],
                "incorrect cubic norms",
            )
            command = [args.orders_backend.resolve(), "--projective", w / "coordinates", w / "cubics"]
            for i, (values, m) in enumerate(zip(profiles, (*PRIMES[:2], COFACTOR))):
                path = w / f"column-{i}"
                width = (m.bit_length() + 7) // 8
                with path.open("wb") as stream:
                    stream.writelines(int(x).to_bytes(width, "little") for x in values)
                command.append(path)
            p = subprocess.run(
                command, input=order_input, text=True, env=env, check=True, capture_output=True
            )
            require(
                p.stdout.strip()
                == f"verified cubic norms {len(keys)} exponent columns {len(profiles)} large exceptions 0",
                "incorrect original-field cubic order census",
            )
            if args.export_coordinates:
                args.export_coordinates.mkdir(parents=True, exist_ok=True)
                copyfile(w / "coordinates", args.export_coordinates / "linear.bin")
                copyfile(w / "cubics", args.export_coordinates / "cubic.bin")
            if args.sparse_backend:
                p = subprocess.run(
                    [
                        args.sparse_backend.resolve(),
                        "--projective",
                        args.projected_roots,
                        w / "projections",
                    ],
                    text=True,
                    env=env,
                    check=True,
                    capture_output=True,
                )
                require(
                    p.stdout.strip() == f"irreducible cubics {len(keys)} exact matches 0",
                    "unexpected cubic match",
                )
    if args.cofactor:
        print("Testing every cubic at the composite cofactor.", flush=True)
        residues = cofactor_check(logs, args.jobs)
        if "cofactor_products" in record:
            require(
                residues == [int(x) for x in record["cofactor_products"]]
                and all(gcd(x, COFACTOR) == 1 for x in residues),
                "wrong cubic cofactor products",
            )
    if args.export:
        with args.export.open("w", newline="") as stream:
            writer = csv.writer(stream)
            writer.writerow(
                ["a", "c", *["log_" + str(p) for p in PRIMES[:2]]] + (["log_C"] if args.cofactor else [])
            )
            writer.writerows(
                [*divmod(int(key), Q), *(int(values[i]) for values in profiles)]
                for i, key in enumerate(keys)
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in (
        "sparse-backend",
        "signed-bank",
        "projected-roots",
        "generator",
        "orders-backend",
        "cofactor",
        "export",
        "export-coordinates",
    ):
        parser.add_argument("--" + name, type=Path)
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    if (
        len({bool(args.sparse_backend), bool(args.signed_bank), bool(args.projected_roots)}) != 1
        or bool(args.generator) != bool(args.orders_backend)
        or (args.export_coordinates and not args.generator)
        or args.jobs < 1
    ):
        parser.error("supply all inputs of an optional replay and a positive job count")
    check(args)
