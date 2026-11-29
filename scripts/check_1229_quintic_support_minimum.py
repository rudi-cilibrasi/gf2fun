"""Verify minimum terminal support for two specified Seroussi quintic equations."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import gzip
from itertools import product
import json
from math import gcd
from pathlib import Path

from check_1229_hermitian_descent import Q, binary_factors, coefficient_norm, element, matrix, numerator, pencil, relative_factor
from check_1229_octic_norms import fixed_masks
from check_1229_quadratic_source_counts import field_tables
from check_1229_seroussi_quintic_pencil import ARCHIVE, reconstruct, require
from check_degree_1229 import COFACTOR
from check_factor_base import DATA
from find_1229_hermitian_descent import divisibility_space, rank_two_plane


WITNESS = DATA / "degree-1229-quintic-support-minimum.json.gz"


def rows_for_cubic(mask):
    target = relative_factor(mask)
    basis = divisibility_space(target)
    require(len(basis) == 3, "wrong dimension for the cubic")
    rows = []
    for coordinates in rank_two_plane(basis, field_tables()):
        h = matrix([element(v) for v in coordinates])
        if not any(h[i][i] * h[j][j] != h[i][j] * h[j][i] for i in range(3) for j in range(i)):
            continue
        compact, rem = divmod(numerator(h), target)
        require(rem.is_zero(), "matrix misses the cubic")
        if compact.is_zero():
            continue
        factors = compact.factor()[1]
        if any(f.degree() > 2 for f, _ in factors):
            continue
        signed = Counter()
        for f, multiplicity in factors:
            if f.degree() == 2:
                for m, e in binary_factors(coefficient_norm(f)).items():
                    signed[m] -= Q * multiplicity * e
        for f in pencil(h):
            if f.degree() == 2 and not f[1].is_zero() and int((f[0] * f[2] / f[1]**2).trace()):
                signed.update(binary_factors(coefficient_norm(f)))
        require(all(m.bit_length() in (9, 41) for m in signed), "unexpected quadratic norm")
        rows.append((coordinates, {m: n for m, n in signed.items() if n}))
    require(rows, "cubic has no eligible substitution")
    return rows


def optimize(base, choices):
    """Only unknown masks appearing in different cubic groups can couple two decisions."""
    owner = {}
    shared = defaultdict(set)
    for i, options in enumerate(choices):
        for m in set().union(*options):
            if m in owner:
                shared[m].update((owner[m], i))
            else:
                owner[m] = i

    graph = [set() for _ in choices]
    incident = [set() for _ in choices]
    for m, nodes in shared.items():
        for i in nodes:
            graph[i].update(nodes - {i})
            incident[i].add(m)

    costs, retained = [], []
    for i, options in enumerate(choices):
        private = [sum(int(base.get(m, 0) + v != 0) - int(m in base)
                       for m, v in option.items() if m not in shared) for option in options]
        cheapest = min(range(len(options)), key=private.__getitem__)
        costs.append(private)
        # Changing a choice can change the total support by at most one per affected shared mask.
        retained.append([j for j, option in enumerate(options)
                         if private[j] - private[cheapest]
                         <= len(incident[i].intersection(option.keys() | options[cheapest].keys()))])

    pending = set(range(len(choices)))
    components = Counter()
    minimum = len(base)
    while pending:
        stack = [pending.pop()]
        group = set(stack)
        while stack:
            neighbors = graph[stack.pop()] & pending
            pending.difference_update(neighbors)
            group.update(neighbors)
            stack.extend(neighbors)
        nodes = sorted(group)
        components[len(nodes)] += 1
        masks = set().union(*(incident[i] for i in nodes))

        def contribution(selection):
            private = sum(costs[i][j] for i, j in zip(nodes, selection))
            result = Counter({m: base[m] for m in masks if m in base})
            for i, j in zip(nodes, selection):
                row = choices[i][j]
                result.update({m: row[m] for m in incident[i] if m in row})
            return private + sum(v != 0 for v in result.values()) - len(masks & base.keys())

        minimum += min(map(contribution, product(*(retained[i] for i in nodes))))
    return minimum, len(owner), len(shared), dict(components)


def starting_equation(name, backend):
    parent = json.loads(ARCHIVE.read_text())
    if name == "direct":
        source, receipt = reconstruct(parent, cubic_sources=True)
        require(json.loads(json.dumps(receipt)) == parent["cubic_source_receipt"], "incorrect direct equation")
        fixed = Counter({p: Q*v for p, v in source.items() if p.bit_length() != 61})
        archive = WITNESS
    else:
        from check_1229_factor_base_orders import read_table
        from check_1229_quintic_mixed_frontier import WITNESS as mixed, initial, quartic
        from check_factor_base import polynomial

        with gzip.open(mixed, "rt") as stream:
            setup = json.load(stream)
        modulus, _ = read_table()
        source = initial(setup["with_quartic"], parent, polynomial(modulus))
        fourth, = (p for p in source if p.bit_length() == 81)
        fixed = Counter({p: Q*v for p, v in source.items() if p.bit_length() not in (61, 81)})
        children = quartic(fourth, setup["quartic_indices"][0], backend, modulus)
        fixed.update({p: source[fourth]*v for p, v in children.items()})
        archive = DATA / "degree-1229-quintic-mixed-support-minimum.json.gz"
    with gzip.open(archive, "rt") as stream:
        selected = json.load(stream)["hermitian"]
    demands = {p: v for p, v in source.items() if p.bit_length() == 61}
    require(len(demands) == len(selected) and all(gcd(v, COFACTOR) == 1 for v in demands.values()),
            "incorrect cubic incidence")
    return demands, fixed, selected


def check_start(name, start, known, batches):
    demands, fixed, selected = start
    base = {p: v for p, v in fixed.items() if v and p not in known}
    require(all(m.bit_length() in (9, 41) for m in base), "unexpected initial factors")
    chosen = Counter(base)
    choices = []
    largest = 0
    for mask, winner, options in zip(sorted(demands), selected, batches, strict=True):
        require(sum(h == winner for h, _ in options) == 1, "selected matrix absent")
        rows = []
        for coordinates, terms in options:
            unknown = {p: demands[mask] * e for p, e in terms.items() if e and p not in known}
            largest = max(largest, max(map(abs, unknown.values()), default=0))
            rows.append(unknown)
            if coordinates == winner:
                chosen.update(unknown)
        choices.append(rows)
    count = sum(map(len, choices))
    minimum, labels, shared, components = optimize(base, choices)
    expected = (2618, 170168, 1349600, 39, {1: 276, 2: 18, 3: 9, 4: 1}) if name == "direct" else (
        2377, 156408, 1225909, 14, {1: 287, 2: 10, 3: 2})
    require((count, minimum, labels, shared, components) == expected, "finite minimum differs")
    require(sum(v != 0 for v in chosen.values()) == minimum, "selected matrices miss the minimum")
    # A single row per cubic cannot wrap at any of the remaining primes.
    limit = max(map(abs, base.values()), default=0) + largest*len(demands)
    require(limit < 2**40, "integer exponent bound exceeded")
    print(f"{name}: {count:,} choices, {shared} cross-group masks, minimum {minimum:,}.", flush=True)
    return set(demands), set(base), choices


def check_joint(first, second):
    a, b = first[0], second[0]
    require(len(a) == 343 and len(b) == 313 and a.isdisjoint(b), "the two cubic sets overlap")
    base = first[1] | second[1]
    rows = [row for groups in (first[2], second[2]) for choices in groups for row in choices]
    incidence = Counter(m for row in rows for m in row)
    private = [sum(incidence[m] == 1 and m not in base for m in row) for row in rows]
    nonprivate = max(len(row)-n for row, n in zip(rows, private, strict=True))
    bound = max(max(map(abs, row.values())) for row in rows)
    require(bound < 2**40 and (len(rows), len(incidence), min(private), nonprivate) ==
            (4995, 2575462, 483, 2), "joint private-mask certificate differs")
    print("All 4,995 rows have at least 483 private unknowns and at most two other unknowns.")
    print("The minimum over normalized linear combinations of both systems is 156,408.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--starting-equation", choices=("direct", "mixed", "both"), default="direct")
    parser.add_argument("--backend", type=Path, help="compiled scripts/degree_1229_dyadic.cpp for the mixed quartic")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    require(args.jobs >= 1, "worker count must be positive")
    if args.starting_equation != "direct" and args.backend is None:
        parser.error("the mixed starting equation requires --backend")
    names = ("direct", "mixed") if args.starting_equation == "both" else (args.starting_equation,)
    known = fixed_masks()
    checked = []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for name in names:
            start = starting_equation(name, args.backend)
            batches = pool.map(rows_for_cubic, sorted(start[0]))
            checked.append(check_start(name, start, known, batches))
    if len(checked) == 2:
        check_joint(*checked)


if __name__ == "__main__":
    main()
