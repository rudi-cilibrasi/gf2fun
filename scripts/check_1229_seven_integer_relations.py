"""Verify the seven specified field elements, their exact projected minima and the full-field height bound.

Build with c++ -O3 -march=native -fopenmp -std=c++17 scripts/check_1229_seven_integer_relations.cpp -lntl -o /tmp/seven-relations.
Run with uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_seven_integer_relations.py /tmp/seven-relations.
Choose the thread count using OMP_NUM_THREADS. The certified sweep uses about 15 GiB.
"""

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from math import gcd, prod
from pathlib import Path
import subprocess

from flint import fmpz, fmpz_mat

from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, irreducible, modulus, polynomial
from period_coordinate import CANDIDATES, mask_of


ELLIPTIC_LOG = 10174024755783800499442421310699
SEVEN_MINIMA = [14960, 16489, 18480, 19016, 20511, 20552, 21343]


def get_field():
    def read(stem):
        return json.loads((DATA / f"degree-1229-{stem}.json").read_text())

    (model,) = (r for r in read("frobenius-models") if r["q"] == 1024)
    initial, other, elliptic = (
        read(s)
        for s in (
            "three-prime-logarithms",
            "additional-three-prime-logarithms",
            "elliptic-short-quotients",
        )
    )
    f = polynomial(int(model["modulus_hex"], 16))
    if (
        int(model["modulus_hex"], 16) != int(read("q1024-certificate")["modulus_hex"], 16)
        or f.degree() != N
        or not irreducible(f)
        or not all(fmpz(p).is_prime() for p in PRIMES)
    ):
        raise ArithmeticError("incorrect field model or known-prime factors")
    g = polynomial(2)
    m = prod(PRIMES[:3])
    if (
        initial["modulus"] != m
        or other["modulus"] != m
        or any(g.pow_mod(GROUP // p, f) == 1 for p in PRIMES)
    ):
        raise ArithmeticError("incorrect projected generator")
    roots = [g]
    logs = [1]
    records = [
        (
            CANDIDATES[name],
            model["sparse_root_hex"][name],
            initial["roots"][name]["logarithm_modulo_product"],
        )
        for name in ("product", "seroussi")
    ]
    records.extend(
        (r["taps"], r["root_hex"], r["logarithm_modulo_product"]) for r in other["roots"]
    )
    if tuple(elliptic["taps"]) != (136, 683, 819):
        raise ArithmeticError("unexpected elliptic-support orientation")
    records.append((elliptic["taps"], elliptic["root"], ELLIPTIC_LOG))
    if tuple(tuple(t) for t, _, _ in records[2:5]) != (
        (77, 646, 861),
        (166, 249, 332),
        (332, 726, 1089),
    ):
        raise ArithmeticError("unexpected order of archived seventh-power inputs")
    base = g.pow_mod(GROUP // m, f)
    for taps, hexadecimal, log in records:
        r = polynomial(int(hexadecimal, 16))
        if modulus(N, taps).compose_mod(r, f) != 0 or r.pow_mod(GROUP // m, f) != base.pow_mod(
            log, f
        ):
            raise ArithmeticError(f"incorrect field embedding or projected logarithm for {taps}")
        roots.append(r)
        logs.append(log)
    if roots[4].pow_mod(7, f) != roots[5].pow_mod(1 << other["seventh_power_frobenius"], f):
        raise ArithmeticError("the fixed seventh-power orientations disagree")
    return f, roots, logs, m


def check_reduction(basis):
    """Exact Gram--Schmidt check with FLINT's relaxed size bound."""
    previous, squared = [], []
    for row in basis:
        v = list(map(Fraction, row))
        mu = Fraction(0)
        for ortho, size in zip(previous, squared):
            mu = sum(x * y for x, y in zip(row, ortho)) / size
            if abs(mu) > Fraction(51, 100):
                raise ArithmeticError("LLL size bound fails")
            v = [x - mu * y for x, y in zip(v, ortho)]
        size = sum(x * x for x in v)
        if squared and size < (Fraction(99, 100) - mu * mu) * squared[-1]:
            raise ArithmeticError("LLL Lovasz bound fails")
        previous.append(v)
        squared.append(size)


def projected_lattice(logs, m, archived=None):
    n = len(logs)
    rows = [[0] * n for _ in range(n)]
    rows[0][0] = m
    for j in range(1, n):
        rows[j][0], rows[j][j] = -logs[j], 1
    reduced = fmpz_mat(rows).lll()
    if archived is not None:
        stored = fmpz_mat(archived)
        change = stored * reduced.inv()
        if abs(change.det()) != 1 or any(t.denominator != 1 for t in change.entries()):
            raise ArithmeticError("archived basis differs from the LLL lattice")
        reduced = stored
    basis = [[int(v) for v in row] for row in reduced.tolist()]
    if abs(reduced.det()) != m or any(sum(v * w for v, w in zip(row, logs)) % m for row in basis):
        raise ArithmeticError("incorrect projected lattice")
    check_reduction(basis)
    inverse = reduced.inv() * m
    bounds = [sum(abs(int(inverse[i, j])) for i in range(n)) for j in range(n)]
    return basis, bounds


def verify_minima(basis, bounds, m):
    height = max(max(map(abs, row)) for row in basis)
    ranges = [range(-(height * s // m), height * s // m + 1) for s in bounds]
    columns = list(zip(*basis))
    small = []
    for r in product(*ranges):
        if not any(r) or next(t for t in r if t) < 0:
            continue
        w = tuple(sum(a * b for a, b in zip(r, col)) for col in columns)
        norm = max(map(abs, w))
        if norm <= height:
            small.append((norm, w))
    independent, minima = [], []
    for norm, w in sorted(small):
        if fmpz_mat([*independent, w]).rank() > len(independent):
            independent.append(w)
            minima.append(norm)
    if (
        minima != SEVEN_MINIMA
        or abs(fmpz_mat(independent).det()) != m
        or sum(norm == minima[0] for norm, _ in small) != 1
    ):
        raise ArithmeticError("projected minima or shortest-vector multiplicity changed")
    print("Projected successive minima:", *minima, flush=True)
    print("Unique shortest vector up to sign:", independent[0], flush=True)
    return independent


def field_product(f, terms):
    out = polynomial(1)
    for value, exponent in terms:
        out = out * value.pow_mod(exponent % GROUP, f) % f
    return out


def balance(dims):
    best = None
    for k, bound in enumerate(dims):
        others = [j for j in range(len(dims)) if j != k]
        for left in combinations(others, 3):
            right = tuple(j for j in others if j not in left)
            lhs, rhs = (prod(2 * dims[j] + 1 for j in side) for side in (left, right))
            for radix in range(1, bound + 2):
                sizes = (lhs * radix, rhs * (bound // radix + 1))
                row = (max(sizes), sum(sizes), k, left, right, radix)
                if best is None or row < best:
                    best = row
    return best[2:]


def reorder(axes):
    # Split the four dimensions into two similarly sized lists of original-field values.
    pairs = combinations(range(4), 2)

    def quality(pair):
        a = prod(axes[j][0] for j in pair)
        b = prod(axes[j][0] for j in range(4) if j not in pair)
        return max(a, b), a

    left = min(pairs, key=quality)
    return [axes[j] for j in (*left, *(j for j in range(4) if j not in left))]


def compare(backend, f, grids):
    text = [str(mask_of(f))]
    sizes = []
    for offset, axes in grids:
        text.append(str(mask_of(offset)))
        sizes.append(prod(a[0] for a in axes))
        for count, step, expected in axes:
            text.append(f"{count} {mask_of(step)}")
        text.append(" ".join(str(a[2]) for a in axes))
    out = subprocess.run(
        [backend.resolve()],
        input="\n".join(text) + "\n",
        text=True,
        check=True,
        capture_output=True,
    ).stdout.split()
    report = list(map(int, out))
    if len(report) != 5 or report[:2] != sizes or report[4] != 1:
        raise ArithmeticError(f"incorrect grid result {report}")
    return report


def control(backend, f, g):
    counts = (5, 7, 9, 13, 6, 8, 3, 4)
    steps = [g.pow_mod(17**j, f) for j in range(8)]
    axes = [(n, step, n - 1) for n, step in zip(counts, steps)]
    offset = field_product(
        f, [(step, (1 if j < 4 else -1) * (counts[j] - 1)) for j, step in enumerate(steps)]
    )
    if compare(backend, f, [(polynomial(1), axes[:4]), (offset, axes[4:])])[-2:] != [1, 1]:
        raise ArithmeticError("the planted corner was not isolated")
    # 1, X and X^2 have the same fingerprint. Only 1 is the prescribed field match.
    one = polynomial(1)
    short = [(3, g, 0), *[(1, g, 0)] * 3]
    if compare(backend, f, [(one, short), (one, [(1, g, 0)] * 4)]) != [3, 1, 1, 3, 1]:
        raise ArithmeticError("duplicate fingerprint handling fails")


def sweep(backend, f, roots, basis, sums, m, bits):
    bounds = [(1 << bits) * s // m for s in sums]
    k, left, right, radix = balance(bounds)
    values = [field_product(f, zip(roots, row)) for row in basis]
    lhs = [(2 * bounds[j] + 1, values[j], bounds[j]) for j in left] + [(radix, values[k], 0)]
    rhs = [(2 * bounds[j] + 1, values[j].pow_mod(GROUP - 1, f), bounds[j]) for j in right]
    rhs.append((bounds[k] // radix + 1, values[k].pow_mod(GROUP - radix, f), 0))
    start_left = field_product(f, ((values[j], -bounds[j]) for j in left))
    start_right = field_product(f, ((values[j], bounds[j]) for j in right))
    grids = [(start_left, reorder(lhs)), (start_right, reorder(rhs))]
    print(
        "Search:",
        bits,
        bounds,
        k,
        left,
        right,
        radix,
        [prod(a[0] for a in axes) for _, axes in grids],
        flush=True,
    )
    report = compare(backend, f, grids)
    print(
        "Verified grid sizes, shared keys, equal fingerprint pairs and exact matches:",
        *report,
        flush=True,
    )
    return bounds, k, left, right, radix, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--bits", default=21, type=int, choices=range(16, 22))
    parser.add_argument(
        "--only", choices=("field", "known", "cofactor"), help="replay just one component"
    )
    args = parser.parse_args()
    receipt = json.loads((DATA / "degree-1229-seven-integer-relations.json").read_text())
    f, roots, logs, m = get_field()
    if (
        logs != receipt["logs"]
        or m != receipt["modulus"]
        or KNOWN != m * PRIMES[3]
        or GROUP != KNOWN * COFACTOR
        or gcd(KNOWN, COFACTOR) != 1
    ):
        raise ArithmeticError("incorrect order decomposition or fixed logarithms")
    basis, sums = projected_lattice(logs, m, receipt["lattice_basis"])
    independent = verify_minima(basis, sums, m)
    if [list(w) for w in independent] != receipt["minimum_vectors"] or SEVEN_MINIMA != receipt[
        "maximum_norm_minima"
    ]:
        raise ArithmeticError("incorrect successive-minimum witnesses")
    control(args.backend, f, roots[0])
    for name, exponent in [("field", 1), ("known", COFACTOR), ("cofactor", PRIMES[3])]:
        if args.only not in (None, name):
            continue
        print("Component:", name, flush=True)
        values = [r.pow_mod(exponent, f) for r in roots]
        bounds, k, left, right, radix, report = sweep(
            args.backend, f, values, basis, sums, m, args.bits
        )
        if (1 << args.bits) == receipt["height"]:
            if (
                bounds != receipt["coefficient_bounds"]
                or k != receipt["split_axis"]
                or list(left) != receipt["left_axes"]
                or list(right) != receipt["right_axes"]
                or radix != receipt["radix"]
                or report[:2] != receipt["grid_sizes"]
                or report[2:] != receipt["shared_keys_pairs_and_matches"][name]
            ):
                raise ArithmeticError("bounded meet-in-the-middle receipt changed")
            height = min((m * (b + 1) - 1) // s for b, s in zip(bounds, sums))
            if height != receipt["maximal_height_with_same_bounds"]:
                raise ArithmeticError("incorrect exact height at the coefficient cutoff")
            print("Verified maximum-norm interval through", height, flush=True)


if __name__ == "__main__":
    main()
