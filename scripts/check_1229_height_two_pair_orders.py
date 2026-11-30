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
from flint import ctx, fmpz_mod_poly_ctx

RECORD = DATA / "degree-1229-height-two-pair-orders.json"
P, H = PRIMES[:2]
# At most 208 ordered prime pairs involve a cofactor prime. Eleven signed
# sparse orbits miss one small prime, each eliminating another 26 pairings.
COFACTOR_FAILURE_BOUND = 319583 * 208 - 11 * 26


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


def unit_separation(values, orbit_report=None):
    """Test the signed Frobenius classes modulo every prime dividing C.

    Equal 2458th powers describe intentional overlaps of complete orbits.
    A second product handles ordinary signed differences inside those classes.
    """
    product = within = 1
    seen = {}
    extra = {}
    for i, v in enumerate(values):
        z = int(v) % COFACTOR
        product = product * z % COFACTOR
        key = pow(z, 2458, COFACTOR)
        if key in seen:
            group = extra.setdefault(key, [seen[key]])
            for j in group:
                other = int(values[j])
                within = within * (z - other) * (z + other) % COFACTOR
            group.append(i)
        else:
            seen[key] = i
    powers = list(seen)
    if orbit_report is not None:
        orbit_report.update(classes=len(powers), overlaps=sorted(extra.values()))
    maximum = max((len(g) for g in extra.values()), default=1)
    print("Signed Frobenius orbit classes", len(powers), "max", maximum, flush=True)
    ring = fmpz_mod_poly_ctx(COFACTOR)

    def root_product(lo, hi):
        if hi == lo + 1:
            return ring([-powers[lo], 1])
        middle = (lo + hi) // 2
        return root_product(lo, middle) * root_product(middle, hi)

    polynomial = root_product(0, len(powers))
    print("Built the degree", len(powers), "cofactor product polynomial.", flush=True)
    derivative = polynomial.derivative()
    residues = derivative.multipoint_evaluate(powers)
    first_derivative = 1
    for h in powers[1:]:
        first_derivative = first_derivative * (powers[0] - h) % COFACTOR
    require(first_derivative == int(residues[0]), "first derivative differs from its direct product")
    discriminant = 1
    for v in residues:
        discriminant = discriminant * int(v) % COFACTOR
    for name, value in (
        ("exponent product", product),
        ("signed discriminant", discriminant),
        ("within-orbit product", within),
    ):
        print(name, value, "gcd", gcd(value, COFACTOR), flush=True)
    return [str(product), str(discriminant), str(within)]


def orbit_classes(stdout):
    """Parse the full signed Frobenius overlaps at the two larger primes."""
    result = {}
    for prime in PRIMES[2:]:
        overlaps = []
        for line in stdout.splitlines():
            fields = line.split()
            if fields[:2] == ["orbit", str(prime)]:
                overlaps.append(list(map(int, fields[2:])))
        overlaps.sort()
        n = 874667 - sum(len(rows) - 1 for rows in overlaps)
        maximum = max((len(rows) for rows in overlaps), default=1)
        require(
            f"prime {prime} classes {n} max {maximum}" in stdout.splitlines(), "invalid Frobenius census"
        )
        result[str(prime)] = {"classes": n, "overlaps": overlaps}
    return result


def sparse_cover(bank, offset, groups):
    """Remove repeated large-prime orbits and count covering shift pairs."""
    size = len(bank[0])
    active = (bank[0] != 0) & (bank[1] != 0)
    for group in groups:
        for rows in group["overlaps"]:
            local = [i - offset for i in rows if offset <= i < offset + size]
            if local:
                active[local[1:]] = False
    per_shift = int(active.sum())
    hist = [np.bincount(z[active], minlength=p) for z, p in zip(bank, (P, H))]
    loads = [np.zeros(p, dtype=np.int64) for p in (P, H)]
    lookup = [np.arange(p, dtype=np.int64) for p in (P, H)]
    # The sparse roots have 256511 full-order signed orbits modulo P*H.
    # Count every original sparse conjugate for mixed small/cofactor failures.
    # The two larger known prime projections are disjoint from the sparse roots.
    distinct = 256511 * 2458
    target_count = 785535014
    # A signed pair of positive Frobenius cosets contains 1229 distinct
    # diagonal signed orbits modulo P*H. This capacity tightens the bound
    # for two conjugates of a single multiplier.
    representatives = []
    for modulus in (P, H):
        representative = np.zeros(modulus, dtype=np.int32)
        for digit in range(1, modulus):
            if representative[digit] == 0:
                orbit = [digit * pow(2, j, modulus) % modulus for j in range(1229)]
                representative[orbit] = digit
        representatives.append(representative)
    a, b = (z[active] for z in bank)
    positive = representatives[0][a] * np.int64(H) + representatives[1][b]
    negative = representatives[0][-a % P] * np.int64(H) + representatives[1][-b % H]
    cells = sorted(Counter(np.minimum(positive, negative).tolist()).values(), reverse=True)
    # Each multiplier has only 1228 nonzero shifts, even when its cell is full.
    full, tail = divmod(256511, 614)
    small_small = 2 * (614 * sum(cells[:full]) + tail * cells[full])
    conjugate_pairs = per_shift * 1228
    conjugate_bound = conjugate_pairs - small_small - COFACTOR_FAILURE_BOUND
    first = None
    for t in range(1, 1230):
        for j, p in enumerate((P, H)):
            loads[j] += hist[j][lookup[j]]
            lookup[j] = (lookup[j] * pow(2, -1, p)) % p
        count = per_shift * t
        a, b = [int(h.max()) for h in loads]
        lower = count**2 - count * (a + b) - 2 * distinct * a * b - target_count * 13 * (2 * (a + b) + 13)
        evidence = [t, count, a, b, lower]
        if lower > 0 and first is None:
            first = evidence
    require(first is not None, "no covering pair found by the count")
    return {
        "active_norms": per_shift,
        "shortest_certified_prefix": first,
        "conjugate_choices": [conjugate_pairs, small_small, conjugate_bound],
        "all_shifts": evidence,
    }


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
    if "cofactor_orbits" in record:
        joint = load_json("degree-1229-sparse-norm-prime-orbits.json")["large_prime_orbits"]
        for prime in PRIMES[2:]:
            shared = joint[str(prime)]
            require(
                shared["common_classes"] == 0
                and shared["sparse_classes"] == 319583
                and shared["overlaps"] == record["large_prime_orbits"][str(prime)]["overlaps"],
                "the sparse target and norm orbit counts disagree",
            )
        groups = [record["cofactor_orbits"], *record["large_prime_orbits"].values()]
        covers = [
            sparse_cover(bank, offset, groups) for bank, offset in ((linear, 0), (cubic, len(linear[0])))
        ]
        require(covers == record["sparse_covers"], "incorrect two-translate counts")
        if "exact_conjugate_covers" in record:
            cells = load_json("degree-1229-two-conjugate-small-cover.json")["families"]
            exact = []
            for kind, cover in zip(("linear", "cubic"), covers):
                total, upper, _ = cover["conjugate_choices"]
                excluded = cells[kind]["excluded_choices"]
                survivors = cells[kind]["surviving_choices"]
                require(
                    0 <= excluded <= upper and total - excluded == survivors,
                    "incorrect exact small-prime replay",
                )
                exact.append([total, excluded, survivors - COFACTOR_FAILURE_BOUND])
            require(exact == record["exact_conjugate_covers"], "incorrect exact covering lower bounds")
            require(
                all(group["overlaps"] == [[0, 1142]] for group in groups),
                "the combined covering argument requires disjoint admitted orbits",
            )
            minima = [cells[k]["survivors_per_shift_range"][0] for k in ("linear", "cubic")]
            shared = {
                "covering_choices_at_least": sum(total - excluded for total, excluded, _ in exact)
                - COFACTOR_FAILURE_BOUND,
                "multipliers_at_one_common_shift_at_least": [
                    m - COFACTOR_FAILURE_BOUND // 1228 for m in minima
                ],
                "shifts_covering_in_both_families_at_least": 1228 - COFACTOR_FAILURE_BOUND // min(minima),
            }
            require(shared == record["combined_conjugate_cover"], "incorrect common-shift bounds")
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
            if "large_prime_orbits" in record:
                run = subprocess.run(
                    [args.backend.resolve(), "--orbits", linear_file, cubic_file],
                    input=params,
                    text=True,
                    env=env,
                    check=True,
                    capture_output=True,
                )
                require(
                    orbit_classes(run.stdout) == record["large_prime_orbits"],
                    "incorrect large-prime orbits",
                )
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
        orbits = {}
        ctx.threads = args.jobs
        result = unit_separation(source, orbits)
        orbit_key = "matching_cofactor_orbits" if args.matchings_only else "cofactor_orbits"
        if orbit_key in record:
            require(orbits == record[orbit_key], "incorrect cofactor orbit overlaps")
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
