"""Verify full logarithms for quaternary factors and residual products of the two degree-1229 sparse roots.

Default replay uses the full-field witness alone. With --backend, reconstruct its
catalogue from the published initial powers and circle descriptors. To build an
extension using another available log table, pass --extensions and --export.
"""
import argparse
import hashlib
import json
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path

from check_1229_quartic_norm_logs import supplements
from check_1229_quaternary_fibre_logs import (
    C, DATA, DEGREE, DIGITS, GROUP, NORM, PRIMES, RECEIPT, RING, ROOTS, Constants,
    absolute_value, degree, polynomial, require, run_backend, solve, unpack, unpack_factors,
)
from check_1229_quaternary_models import verify
from period_coordinate import mask_of


FULL = DATA / "degree-1229-quaternary-full-fibres-9.json"


def catalogue_summary(values):
    digest = hashlib.sha256()
    for p, e in sorted(values.items()):
        digest.update(f"{p:x},{e}\n".encode())
    indices = Counter(str(gcd(e, GROUP)) for e in values.values())
    return {"size": len(values), "indices": dict(sorted(indices.items())), "sha256": digest.hexdigest()}


def extra_incidences(masks):
    """Find previously initial places encountered by the restricted derivation."""
    if not masks:
        return {}
    model = next(r for r in json.loads((DATA/"degree-1229-quaternary-models.json").read_text())
                 if r["id"] == 21149)
    g = unpack(int(model["relative_modulus_packed_hex"], 16))
    factors = {p: unpack(p) for p in masks}
    hits = defaultdict(list)
    for typ, name in enumerate(ROOTS):
        root = polynomial(int(model["sparse_root_hex"][name], 16))
        r = RING([DIGITS[int(c)] for c in root]) % g
        initial = r
        for j in range(DEGREE):
            for p, f in factors.items():
                if (r % f).is_zero():
                    hits[p].append([typ, j])
            r = (r*r) % g
        require(r == initial, "incomplete auxiliary sparse orbit")
    return hits


def generate(extensions, backend, jobs):
    prior = json.loads(RECEIPT.read_text())
    initial, circle_rows = {}, []
    for m in extensions:
        field = Constants(m)
        targets = field.load(initial, supplements(m))
        for spec in prior["circles"]:
            if spec[0] == m:
                circle_rows.append(field.circle(spec, targets, initial[4]+initial[5], GROUP))
    denominator = initial[4]+initial[5]
    logs = initial.copy()
    lines = run_backend(backend, "pullbacks", "".join(f"{p}\n" for p in initial), jobs)
    rows, sources = [], set()
    for line in lines:
        source, *raw = map(int, line.split())
        require(source in initial and source not in sources, "unexpected pullback source")
        sources.add(source)
        rhs = (degree(source)*denominator + pow(512, -1, GROUP)*initial[source]) % GROUP
        rows.append((rhs, unpack_factors(raw)))
    require(sources == set(initial), "incomplete pullback list")
    pulled = solve(rows, logs, GROUP)
    circles = solve(circle_rows, logs, GROUP)
    added = pulled | circles
    actual = []
    for entry in prior["actual"]:
        p = int(entry["mask"], 16)
        if p in added:
            require(added[p] % C == int(entry["exponent"]), "old and new components differ")
            actual.append(dict(mask=hex(p), exponent=str(added[p]), locations=entry["locations"]))
    # The prior two-extension catalogue labels places of degrees dividing 9 or
    # 10 as initial, so its list of newly solved sparse factors excludes them.
    overlap = {p for p in added if 9 % degree(p) == 0 or 10 % degree(p) == 0}
    for p, locations in extra_incidences(overlap).items():
        actual.append(dict(mask=hex(p), exponent=str(added[p]), locations=locations))
    actual.sort(key=lambda row: int(row["mask"], 16))
    equations = []
    for row in prior["equations"]:
        factors = row["factors"]
        known = [p for p, _ in factors if int(p, 16) in logs]
        offset = sum(m*logs[int(p, 16)] for p, m in factors if p in known) % GROUP
        equations.append(dict(root=ROOTS[row["type"]], j=row["j"], offset=str(offset),
                              factors=factors, known=known))
    return {"extensions": list(extensions),
            "catalogue": {name: catalogue_summary(table)
                          for name, table in (("initial", initial), ("pullback", pulled),
                                              ("circles", circles), ("combined", logs))},
            "actual": actual, "equations": equations}


def subset_sums(entries, modulus):
    values = [0]
    for entry in entries:
        values += [(x+entry) % modulus for x in values]
    return values


def subset_powers(entries, a, p, field):
    powers = [polynomial(1)]
    for entry in entries:
        add = a.pow_mod(entry % p, field)
        powers += [v*add % field for v in powers]
    return [mask_of(v) for v in powers]


def substitution_checks(offsets, roots, a, field):
    sides = [offsets[name] for name in ROOTS]
    primitive_pairs = [sum(gcd(s-t, GROUP) == 1 for s, t in combinations([0, *entries], 2))
                       for entries in sides]

    # Each nonzero ternary difference has a last nonzero digit. Up to sign it is +1.
    signed = [0]
    product_mod_c = 1
    for e in sides[0] + sides[1]:
        plus = [(t+e) % C for t in signed]
        for t in plus:
            product_mod_c = product_mod_c*t % C
        signed += plus + [(-t) % C for t in plus]
    difference_gcd = gcd(product_mod_c, C)

    offsets_all = subset_sums(sides[0] + sides[1], GROUP)
    loads, failed = [], set()
    side_failed = [set(), set()]
    initial = (roots["product"]*roots["seroussi"] % field).pow_mod(6, field)
    for p in PRIMES:
        kernel = a.pow_mod(GROUP//p, field)
        loads.append(max(Counter(t % p for t in offsets_all).values()))
        desired = initial.pow_mod(GROUP//p, field)
        left = subset_powers(sides[0], kernel, p, field)
        # Compare a^left with desired/a^right in the subgroup of prime order.
        right = subset_powers([-t for t in sides[1]], kernel, p, field)
        individual = [roots[name].pow_mod(6*(GROUP//p), field) for name in ROOTS]
        left_target = mask_of(individual[0])
        right_target = mask_of(individual[1].pow_mod(p-1, field))
        side_failed[0].update(i for i, value in enumerate(left) if value == left_target)
        side_failed[1].update(j for j, value in enumerate(right) if value == right_target)
        locations = defaultdict(list)
        for i, value in enumerate(left):
            locations[value].append(i)
        for j, inverse in enumerate(right):
            key = mask_of(polynomial(inverse)*desired % field)
            failed.update((i, j) for i in locations.get(key, ()))
    return primitive_pairs, difference_gcd, len(offsets_all), loads, len(failed), list(map(len, side_failed))


def direct(witness):
    models = json.loads((DATA/"degree-1229-quaternary-models.json").read_text())
    model = next(row for row in models if row["id"] == 21149)
    previous = next(row for row in json.loads((DATA/"degree-1229-frobenius-models.json").read_text())
                    if row["q"] == 1024)
    field, _ = verify(model, previous)
    omega = polynomial(int(model["constant_generator_hex"], 16))
    g = unpack(int(model["relative_modulus_packed_hex"], 16))
    a = polynomial(2).pow_mod(NORM, field)

    locations = {}
    all_factors = RING.one()
    seen = set()
    for entry in witness["actual"]:
        p, e = int(entry["mask"], 16), int(entry["exponent"])
        f = unpack(p)
        require(p not in seen and f.is_monic() and f.is_irreducible(), "bad factor")
        seen.add(p)
        all_factors *= f
        require(0 <= e < GROUP and gcd(e, GROUP) == 1 and a.pow_mod(e, field) ==
                absolute_value(p, omega, field).pow_mod(NORM, field), "incorrect full factor log")
        for typ, j in entry["locations"]:
            require(typ in (0, 1) and 0 <= j < DEGREE, "invalid factor location")
            key = (typ, j)
            locations[key] = locations.get(key, RING.one())*f

    equations = {(e["root"], e["j"]): e for e in witness["equations"]}
    require(len(equations) == len(witness["equations"]) == 12 and
            all(name in ROOTS and 0 <= j < DEGREE for name, j in equations), "invalid equation list")
    offsets, roots = {}, {}
    for typ, name in enumerate(ROOTS):
        root = roots[name] = polynomial(int(model["sparse_root_hex"][name], 16))
        r = RING([DIGITS[int(c)] for c in root]) % g
        first = r
        offsets[name] = []
        for j in range(DEGREE):
            require(r.gcd(all_factors) == locations.get((typ, j), RING.one()),
                    "incomplete or incorrect list of sparse factor incidences")
            row = equations.get((name, j))
            if row is not None:
                factors = {int(p, 16): m for p, m in row["factors"]}
                known = {int(p, 16) for p in row["known"]}
                require(len(factors) == len(row["factors"]) and len(known) == len(row["known"])
                        and known <= factors.keys(), "invalid factor partition")
                full, solved, remainder = RING.one(), polynomial(1), polynomial(1)
                for p, m in factors.items():
                    f = unpack(p)
                    require(m > 0 and f.is_monic() and f.is_irreducible(), "invalid prime factor")
                    full *= f**m
                    value = absolute_value(p, omega, field).pow_mod(m, field)
                    if p in known:
                        solved = solved*value % field
                    else:
                        remainder = remainder*value % field
                require(full == r.monic(), "incorrect complete sparse factorization")
                e = int(row["offset"])
                require(0 <= e < GROUP and a.pow_mod(e, field) == solved.pow_mod(NORM, field),
                        "false full offset")
                rhs = a.pow_mod(e, field)*remainder.pow_mod(NORM, field) % field
                require(rhs == root.pow_mod(1 << ((j+1) % DEGREE), field), "incorrect whole-root equation")
                offsets[name].append(e*pow(2, -(j+1), GROUP) % GROUP)
            r = (r*r) % g
        require(r == first and len(offsets[name]) == 6, "incomplete root orbit or offset list")
    if witness["extensions"] == [9]:
        require(Counter(map(degree, seen)) == {2: 3, 4: 5, 6: 26} and len(locations) == 518
                and sum(len(entry["locations"]) for entry in witness["actual"]) == 562,
                "incorrect degree-nine census")
    pairs, diff, size, loads, failures, side_failures = substitution_checks(offsets, roots, a, field)
    if witness["extensions"] == [9]:
        require((pairs, diff, size, loads, failures, side_failures) == ([21, 21], 1, 4096, [3, 2, 1, 1], 0, [0, 0]),
                "the degree-nine substitution test disagrees")
    print(f"Checked {len(seen)} full factor logarithms at {len(locations)} distinct sparse conjugates, "
          f"{len(equations)} exact offsets and {pairs} primitive pairs of normalized elements.")
    print(f"{size} mixed binary choices, cofactor difference gcd {diff}, small-prime maximum loads {loads}, "
          f"{failures} choices fail any of the four known-prime tests. Single-root failure counts {side_failures}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", type=Path, default=FULL)
    parser.add_argument("--backend", type=Path, help="rebuild the catalogue with check_1229_quaternary_fibre_logs.cpp")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--extensions", type=int, nargs="+", choices=(9, 10),
                        help="constant extension degrees for --export (default 9)")
    parser.add_argument("--export", type=Path, help="write a newly reconstructed witness")
    args = parser.parse_args()
    if args.export and not args.backend or args.extensions and not args.export or args.jobs < 1:
        parser.error("--export requires --backend, --extensions requires --export, and --jobs must be positive")
    if args.export:
        witness = generate(sorted(set(args.extensions or [9])), args.backend.resolve(), args.jobs)
    else:
        witness = json.loads(args.witness.read_text())
        if args.backend:
            require(generate(witness["extensions"], args.backend.resolve(), args.jobs) == witness,
                    "full catalogue or witness differs")
    direct(witness)
    if args.export:
        args.export.write_text(json.dumps(witness, indent=2) + "\n")


if __name__ == "__main__":
    main()
