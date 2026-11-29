"""Lift the two isogeny pullbacks, real linear pencils, and prescribed Seroussi poles.

Pass the compiled degree_1229_terminal_census.cpp as the positional argument.
The default uses full factor-base logs. --cofactor replays the published
projection. --powers takes the compiled census_1229_factor_base.cpp.
"""

import argparse
import hashlib
import json
from collections import Counter, defaultdict
from math import gcd, prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_1229_complete_factor_base_logs import component, full_logarithms, native_powers
from check_1229_factor_base_orders import CIRCLE_LOGS, ISOGENY_LOGS, read_logs, read_table
from check_1229_isogeny_logs import pullback
from check_1229_octic_norms import fixed_masks
from check_1229_real_projective_logs import ARCHIVE, digest, encode
from check_1229_sieved_quotients import require
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def derive_pullbacks(base, group_order):
    """Use the archived irreducible masks to select the two pullback waves."""
    projected = dict(read_logs(ISOGENY_LOGS))
    inverse_q = pow(1024, -1, group_order)
    denominator = base[2] + 2*base[3]
    waves = []
    frontier = base
    for _ in range(2):
        new = {}
        for parent, exponent in frontier.items():
            target = pullback(parent)
            if target in projected:
                degree = parent.bit_length() - 1
                require(target not in new, "duplicate pullback")
                new[target] = (exponent*inverse_q + degree*denominator) % group_order
        waves.append(new)
        frontier = new
    first, second = waves
    result = first | second
    require((len(first), len(second), len(result)) == (21034, 16717, 37751)
            and result.keys() == projected.keys()
            and all(v % COFACTOR == projected[p] for p, v in result.items()),
            "isogeny pullbacks differ from the projected archive")
    return result


def derive_pencils(base, backend, group_order):
    with TemporaryDirectory() as work:
        path = Path(work) / "factor-base.txt"
        with path.open("w") as out:
            print(group_order, file=out)
            for mask, exponent in sorted(base.items()):
                print(mask, exponent, file=out)
        proc = subprocess.run([str(backend.resolve()), "real-logs", str(path)],
                              text=True, check=True, stdout=subprocess.PIPE)

    archive = json.loads(ARCHIVE.read_text())
    orbits, singles, pairs = {}, {}, {}
    seen = set()
    multiplicities = Counter()
    for line in proc.stdout.splitlines():
        a, b, d, length, n, *terms = map(int, line.split())
        require((a, b, d) not in orbits and length > 0 and 10 % length == 0
                and n in (0, 1, 2) and len(terms) == 2*n + 1,
                "invalid real-projective orbit")
        raw = terms[-1]
        masks = tuple(terms[:-1:2])
        mult = terms[1:-1:2]
        require(0 <= raw < group_order and tuple(sorted(set(masks))) == masks
                and seen.isdisjoint(masks), "repeated norm mask or invalid logarithm")
        seen.update(masks)
        orbits[a, b, d] = (length, line.rsplit(" ", 1)[0] + " " + str(raw % COFACTOR))
        multiplicities[n] += 1
        if n == 0:
            require(raw == 0, "fully known row has nonzero residual")
        else:
            require(len(set(mult)) == 1 and mult[0] in (2, 4, 10, 20),
                    "unexpected compact factor multiplicities")
            log = raw * pow(mult[0], -1, group_order) % group_order
            (singles if n == 1 else pairs)[masks] = log

    require(multiplicities == {0: 11328, 1: 87924, 2: 5716}
            and len(orbits) == archive["coefficient_orbits"]
            and sum(length for length, _ in orbits.values()) == 1024**2,
            "incomplete projective census")
    census = "".join(orbits[key][1] + "\n" for key in sorted(orbits))
    require(digest(census) == archive["census_sha256"], "projected census differs")
    for values, key in ((singles, "single_logs_sha256"), (pairs, "pair_logs_sha256")):
        require(digest(encode({p: e % COFACTOR for p, e in values.items()})) == archive[key],
                "projected pencil logarithms differ")
    return {p: e for (p,), e in singles.items()}, pairs


def propagation(base, backend, group_order):
    """Propagate a mask-to-exponent dictionary modulo any C | group_order | G."""
    require(group_order >= COFACTOR and group_order % COFACTOR == 0 and GROUP % group_order == 0,
            "group order must be a divisor of G and a multiple of C")
    _, projected = read_table()
    require(base.keys() == projected.keys() and base[2] == 1
            and all(0 <= e < group_order and e % COFACTOR == projected[p] for p, e in base.items()),
            "the supplied base disagrees with its normalization or projection")
    pullbacks = derive_pullbacks(base, group_order)
    singles, pairs = derive_pencils(base, backend, group_order)
    individual = base | pullbacks | singles
    require(len(individual) == len(base) + len(pullbacks) + len(singles) == 178163,
            "unexpected intersection among individual tables")
    fixed = fixed_masks()
    additional = singles.keys() - fixed
    require(Counter(p.bit_length() - 1 for p in additional) == {30: 23190, 50: 20922, 60: 17015}
            and all(p not in individual and p not in fixed for pair in pairs for p in pair),
            "the real pencils differ from the archived catalogue comparison")

    poles = json.loads((DATA / "degree-1229-seroussi-prescribed-poles.json").read_text())
    pole_logs = {int(p, 16): int(e) for p, e in poles["pole_logs"].items()}
    by_parent = defaultdict(list)
    for parent, _, pole, _ in poles["rows"]:
        by_parent[int(parent, 16)].append(int(pole, 16))
    require(len(pole_logs) == 214 and pole_logs.keys() <= additional
            and all(singles[p] % COFACTOR == e for p, e in pole_logs.items())
            and {p for members in by_parent.values() for p in members} == pole_logs.keys()
            and Counter(map(len, by_parent.values())) == {1: 205, 2: 5},
            "prescribed Seroussi poles differ")
    denominator = 50*1024*(base[2] + 2*base[3])
    multipliers = {p: (singles[p] + denominator) % group_order for p in pole_logs}
    # The two equations are P^q = H1^(50q) U_i R_i, hence R1/R2 = U2/U1.
    ratios = {}
    for members in by_parent.values():
        if len(members) == 2:
            first, second = members
            ratios[first, second] = (singles[second] - singles[first]) % group_order
    require(len(ratios) == 5, "missing same-parent quotient")
    if group_order == GROUP:
        expected = json.loads(ARCHIVE.read_text())["single_failures"]
        failures = {hex(p): sum(1 << i for i, prime in enumerate(PRIMES) if e % prime == 0)
                    for p, e in singles.items() if gcd(e, GROUP) != 1}
        require(failures == expected and all(gcd(e, GROUP) == 1 for e in pairs.values())
                and all(gcd(e, GROUP) == 1 for e in (*multipliers.values(), *ratios.values())),
                "full logarithms contradict the exact orders")
    return individual, pairs, multipliers, ratios


def field_rows(field_mask, individual, pairs, multipliers, ratios):
    yield from individual.items()
    for (first, second), e in pairs.items():
        yield mask_of(polynomial(first)*polynomial(second)), e
    field = polynomial(field_mask)
    scale = polynomial(10).pow_mod(50*1024, field)
    for pole, e in multipliers.items():
        yield mask_of(polynomial(pole)*scale % field), e
    for (first, second), e in ratios.items():
        common, inverse, _ = polynomial(first).xgcd(field)
        require(common == 1, "zero denominator in prescribed-pole ratio")
        yield mask_of(polynomial(second)*inverse % field), e


def check_partial_circles(individual, full_circle_file=None):
    projected = dict(read_logs(CIRCLE_LOGS))
    shared = projected.keys() & individual.keys()
    extra = projected.keys() - shared
    require(len(projected) == 600 and len(shared) == 596
            and extra == {0x11BBB, 0x133C5, 0x17C85, 0x1E947D5}
            and max(individual.keys() | extra).bit_length() - 1 == 500
            and all(individual[p] % COFACTOR == projected[p] for p in shared),
            "partial-circle overlap differs")
    if full_circle_file is not None:
        rows = list(read_logs(full_circle_file))
        full = dict(rows)
        require(len(rows) == len(full) == 600 and full.keys() == projected.keys()
                and all(0 <= e < GROUP and e % COFACTOR == projected[p] for p, e in full.items())
                and all(individual[p] == full[p] for p in shared)
                and all(gcd(full[p], GROUP) == 1 for p in extra),
                "full partial-circle intersection or primitivity differs")


def check_tables(tables, order, export):
    """Hash the same numeric-key-sorted ASCII bytes that --export writes."""
    if export:
        export.mkdir(parents=True, exist_ok=True)
    observed = {}
    for name, values in tables.items():
        digest = hashlib.sha256()
        path = export / (name + ".txt") if export else None
        stream = path.open("wb") if path else None
        try:
            for key, exponent in sorted(values.items()):
                key = key if isinstance(key, tuple) else (key,)
                row = (" ".join(map(str, (*key, exponent))) + "\n").encode("ascii")
                digest.update(row)
                if stream:
                    stream.write(row)
        finally:
            if stream:
                stream.close()
        observed[name] = {"rows": len(values), "sha256": digest.hexdigest()}
    if order == GROUP:
        receipt = json.loads((DATA / "degree-1229-complete-real-secants.json").read_text())
        require(receipt["tables"] == observed, "full exponent table digest mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    projections = parser.add_mutually_exclusive_group()
    projections.add_argument("--cofactor", action="store_true", help="replay the original cofactor projection")
    projections.add_argument("--with-small-primes", action="store_true",
                             help="use the cofactor and first three certified prime components")
    parser.add_argument("--powers", type=Path, help="check every output independently in the model field")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--export", type=Path, help="directory for full decimal mask and exponent tables")
    parser.add_argument("--partial-circle-logs", type=Path,
                        help="also compare the full exponent export of check_1229_partial_circles.py")
    args = parser.parse_args()
    if args.partial_circle_logs and (args.cofactor or args.with_small_primes):
        parser.error("--partial-circle-logs requires full exponents")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    field, projected = read_table()
    if args.cofactor:
        order, base = COFACTOR, projected
    elif args.with_small_primes:
        small = prod(PRIMES[:3])
        logs = component(DATA / "degree-1229-q1024-small-logs.bin.gz", b"G2S1", 13, small)
        require(logs.keys() == projected.keys(), "incomplete small-prime archive")
        inv = pow(COFACTOR, -1, small)
        order = COFACTOR*small
        base = {p: e + COFACTOR*((logs[p] - e)*inv % small) for p, e in projected.items()}
    else:
        order, base = GROUP, full_logarithms()

    individual, pairs, multipliers, ratios = propagation(base, args.backend, order)
    if args.powers:
        native_powers(args.powers, field, field_rows(field, individual, pairs, multipliers, ratios),
                      args.jobs, group_order=order)
    if order == GROUP:
        counts = Counter(gcd(e, order) for e in individual.values())
        require(counts == {1: 178153, 36871: 6, 46703: 4}, "individual order census differs")
        check_partial_circles(individual, args.partial_circle_logs)
        print("Individual order indices and counts:", sorted(counts.items()))
    if order == GROUP or args.export:
        tables = {"individual": individual, "pairs": pairs,
                  "seroussi-multipliers": multipliers, "seroussi-ratios": ratios}
        check_tables(tables, order, args.export)
    print(f"Verified modulo the {order.bit_length()}-bit divisor of the group order: "
          f"{len(individual):,} individual logarithms, {len(pairs):,} pair products, "
          f"{len(multipliers)} prescribed-pole multipliers, and {len(ratios)} residual ratios.")


if __name__ == "__main__":
    main()
