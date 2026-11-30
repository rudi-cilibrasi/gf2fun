"""Check pair counts and maximum quotient sets of height-two norms.

Use NumPy, SymPy and python-flint. With --cofactor PATH, test the signed
differences modulo the composite cofactor using a product polynomial.
"""

import argparse
import gzip
import hashlib
import json
import os
import subprocess
import sys
from collections import Counter, deque
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from check_1229_height_two_cubic_census import SECOND, circle_logs, model, require
from check_1229_height_two_norm_pairs import digest, labels, load_json, model_parameters
from check_1229_height_two_primary_orders import cofactor_exponents
from check_degree_1229 import COFACTOR, PRIMES
from check_factor_base import DATA
from flint import fmpz_mod_poly_ctx

RECORD = DATA / "degree-1229-height-two-pair-orders.json"
P, H = PRIMES[:2]


def bank_columns():
    geometry = model()
    linear = [
        np.frombuffer(gzip.decompress(p.read_bytes()), dtype="<u2").astype(np.int64)
        for p in (DATA / "degree-1229-height-two-radon-36871.bin.gz", SECOND)
    ]
    cubic = [circle_logs(z, p, geometry)[1] for z, p in zip(linear, (P, H))]
    return geometry, linear, cubic


def pairs_in_kernel(values, modulus):
    counts = Counter(values.tolist())
    differences = sum(n * (n - 1) // 2 for n in counts.values())
    sums = (sum(n * counts.get(-x % modulus, 0) for x, n in counts.items()) - counts[0]) // 2
    return differences, sums


def pair_census(first, second):
    both = first + P * ((second - first) * pow(P, -1, H) % H)
    sizes = [pairs_in_kernel(z, m) for z, m in ((first, P), (second, H), (both, P * H))]
    total = len(first) * (len(first) - 1) // 2
    return [[total - a - b + c, a - c, b - c, c] for a, b, c in zip(*sizes)]


def matching(first, second):
    """Find one positive row for each nonzero signed residue at P.

    Distinct absolute residues at H ensure that all quotients among the
    elements, their inverses and the identity pass both small-prime tests.
    """
    left = np.minimum(first, P - first)
    right = np.minimum(second, H - second)
    edges = [[] for _ in range((P + 1) // 2)]
    for i, (u, v) in enumerate(zip(left.tolist(), right.tolist())):
        if u and v:
            edges[u].append((v, i))
    opposite = [0] * ((H + 1) // 2)
    chosen = [-1] * len(edges)
    sys.setrecursionlimit(max(1000, len(edges) + 1))

    def augment(u, distance):
        for v, i in edges[u]:
            w = opposite[v]
            if not w or (distance[w] == distance[u] + 1 and augment(w, distance)):
                opposite[v], chosen[u] = u, i
                return True
        distance[u] = -1
        return False

    while True:
        free = [u for u in range(1, len(edges)) if chosen[u] < 0]
        if not free:
            break
        queue = deque(free)
        distance = [-1] * len(edges)
        for u in queue:
            distance[u] = 0
        while queue:
            u = queue.popleft()
            for v, _ in edges[u]:
                w = opposite[v]
                if w and distance[w] < 0:
                    distance[w] = distance[u] + 1
                    queue.append(w)

        require(sum(augment(u, distance) for u in free) > 0, "no full signed matching")
    rows = np.array(chosen[1:], dtype="<u4")
    for values, m in ((first, P), (second, H)):
        signed = np.r_[0, values[rows], (-values[rows]) % m]
        require(len(np.unique(signed)) == P, "matching failed signed-coordinate verification")
    return rows


def unit_separation(values):
    """Discriminant of the squares and product of the unsigned exponents."""
    product = 1
    squares = []
    for v in values:
        z = int(v) % COFACTOR
        product = product * z % COFACTOR
        squares.append(z * z % COFACTOR)
    require(len(set(squares)) == len(squares), "two cofactor exponents have equal squares")
    ring = fmpz_mod_poly_ctx(COFACTOR)

    def root_product(lo, hi):
        if hi == lo + 1:
            return ring([-squares[lo], 1])
        middle = (lo + hi) // 2
        return root_product(lo, middle) * root_product(middle, hi)

    polynomial = root_product(0, len(squares))
    print("Built the degree", len(squares), "cofactor product polynomial.", flush=True)
    derivative = polynomial.derivative()
    residues = derivative.multipoint_evaluate(squares)
    discriminant = 1
    for v in residues:
        discriminant = discriminant * int(v) % COFACTOR
    for name, value in (("exponent product", product), ("signed discriminant", discriminant)):
        print(name, value, "gcd", gcd(value, COFACTOR), flush=True)
    return [str(product), str(discriminant)]


def summarize(banks):
    linear, cubic = banks
    combined = [np.concatenate((a, b)) for a, b in zip(linear, cubic)]
    rows = [matching(*columns) for columns in banks]
    return {
        "bank_sizes": [len(z[0]) for z in banks],
        "primary_count_columns": ["full known part", "missing 36871", "missing 46703", "missing both"],
        "operation_order": ["quotient i<j", "product i<j"],
        "linear_pair_counts": pair_census(*linear),
        "cubic_pair_counts": pair_census(*cubic),
        "combined_pair_counts": pair_census(*combined),
        "signed_matching_size": P,
        "matching_indices_le32_sha256": [hashlib.sha256(x.tobytes()).hexdigest() for x in rows],
    }, rows


def check(args):
    geometry, linear, cubic = bank_columns()
    evidence, rows = summarize((linear, cubic))
    record = json.loads(RECORD.read_text())
    require(all(record.get(k) == v for k, v in evidence.items()), "primary counts or witness differs")
    if args.backend:
        cert = load_json("degree-1229-height-two-cubic-census.json")
        (field,) = [m for m in load_json("degree-1229-frobenius-models.json") if m["q"] == 1024]
        env = dict(os.environ, OMP_NUM_THREADS=str(args.jobs))
        with TemporaryDirectory() as tmp:
            if args.generator:
                work = Path(tmp)
                linear_file, cubic_file = work / "linear", work / "cubic"
                (work / "labels").write_bytes(labels())
                keys, _ = circle_logs(linear[0], P, geometry)
                np.asarray(keys, dtype="<u4").tofile(work / "keys")
                params = " ".join(map(str, model_parameters(field, [6, 246])))
                for flags in (
                    ["--coordinates", work / "labels", linear_file],
                    ["--cubics", work / "keys", cubic_file, work / "projected"],
                ):
                    subprocess.run(
                        [args.generator.resolve(), *flags], input=params, text=True, env=env, check=True
                    )
            else:
                linear_file, cubic_file = args.linear_coordinates, args.cubic_coordinates
            require(
                digest(linear_file) == cert["coordinates_sha256"]
                and digest(cubic_file) == cert["cubic_coordinates_sha256"],
                "wrong field coordinates",
            )
            params = " ".join(map(str, [int(field["modulus_hex"], 16), *PRIMES]))
            run = subprocess.run(
                [args.backend.resolve(), linear_file, cubic_file],
                input=params,
                text=True,
                env=env,
                check=True,
                capture_output=True,
            )
            length = 1 + 2 * (len(linear[0]) + len(cubic[0]))
            require(
                run.stdout.splitlines()
                == [f"prime {p} signed rows {length} equal pairs 0" for p in PRIMES[2:]],
                "nontrivial collision in a large prime component",
            )
            print(run.stdout, end="")
    if args.export:
        with args.export.open("w") as stream:
            stream.write("signed_residue_36871,linear_row,cubic_row\n")
            for i, (u, v) in enumerate(zip(*rows), 1):
                stream.write(f"{i},{u},{v}\n")
    print("Verified both maximum-size signed matchings at the small primes.", flush=True)
    if args.cofactor:
        logs = cofactor_exponents(args.cofactor)
        cubic_logs = circle_logs(logs, COFACTOR, geometry)[1].tolist()
        source = logs + cubic_logs
        if args.matchings_only:
            source = [logs[int(i)] for i in rows[0]] + [cubic_logs[int(i)] for i in rows[1]]
        key = "matching_cofactor_products" if args.matchings_only else "cofactor_products"
        result = unit_separation(source)
        require(all(gcd(int(v), COFACTOR) == 1 for v in result), "nonunit in signed projections")
        if key in record:
            require(result == record[key], "cofactor products differ")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("cofactor", "export", "backend", "generator", "linear-coordinates", "cubic-coordinates"):
        parser.add_argument("--" + arg, type=Path)
    parser.add_argument("--matchings-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=6)
    options = parser.parse_args()
    if (
        bool(options.linear_coordinates) != bool(options.cubic_coordinates)
        or bool(options.backend) != (bool(options.generator) ^ bool(options.linear_coordinates))
        or (options.generator and options.linear_coordinates)
        or options.jobs < 1
    ):
        parser.error(
            "the backend takes either a generator or both coordinate banks and a positive job count"
        )
    check(options)
