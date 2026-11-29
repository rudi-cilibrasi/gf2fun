"""Check degree-1229 polynomial identities, reconstruct targets, and verify period-coordinate logs."""

import argparse
import csv
import json
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import lcm
from pathlib import Path

from check_1229_wheel import EXTENDED_BOUND
from check_1229_direct_moment import LOCAL_INDEX_FLOOR, LOCAL_WEIGHTS
from check_degree_1229 import KNOWN, check_known_order
from check_factor_base import DATA, irreducible, irreducible_counts, modulus, moment_bound, polynomial
from find_factor_base_logs import insert, recover
from period_coordinate import CANDIDATES, DEGREE, coordinate, frobenius_indices, mask_of, period_polynomial


ORDER = (1 << DEGREE) - 1
RELATIONS = DATA / "degree-1229-period-relations.jsonl"
TARGETS = DATA / "degree-1229-period-targets.csv"
COMPACT_TARGETS = DATA / "degree-1229-period-compact.csv"
WHEEL_TARGETS = DATA / "degree-1229-period-wheel.csv"
LOCAL_TARGETS = DATA / "degree-1229-period-local.csv"
INDEX_FLOOR = 86483186594349058
ORIGINAL_MOMENT = (INDEX_FLOOR, 129, 3)
WHEEL_MOMENT = (EXTENDED_BOUND + 1, 136, 3)
LOCAL_MOMENT = (LOCAL_INDEX_FLOOR, len(LOCAL_WEIGHTS)-1)
LOCAL_REMOVED = {
    8357, 8381, 8825, 9045, 9733, 9773, 9905, 10265, 10373, 10413,
    10445, 10505, 10805, 10829, 10857, 11237, 11545, 12037, 12041, 12133,
    12197, 12481, 12549, 12597, 13377, 13637, 13801, 13905, 14305, 14365,
    14845, 15061, 15205, 15545, 15881, 15937, 16069, 16121, 16189, 16225,
}
LOCAL_SCORE = Fraction(572269512369724804232324847705287675346949175881254959,
                       466305718300960084641691245682573129005818236108800)


def period_score(counts, moment):
    weights = LOCAL_WEIGHTS if moment == LOCAL_MOMENT else None
    return moment_bound(counts, *moment, weights=weights)


@lru_cache(maxsize=1)
def check_local_floor():
    from check_1229_small_factor_floor import verify_archive
    if verify_archive()+1 != LOCAL_INDEX_FLOOR:
        raise ArithmeticError("the local index floor disagrees with the moment certificate")


def small_irreducibles(limit=16):
    masks = {p for p in range(2, 1 << (limit+1)) if irreducible(polynomial(p))}
    if Counter(p.bit_length()-1 for p in masks) != irreducible_counts(limit):
        raise ArithmeticError("incomplete enumeration of small irreducibles")
    return masks


def read_relations(masks, n=DEGREE, path=RELATIONS):
    """Each triple (m,b,e) contributes B_b(D_m(a))^e to a product equal to one."""
    p = 2*n + 1
    order = (1 << n) - 1
    indices = frobenius_indices(n)
    psi = period_polynomial(n)
    x = polynomial(2)
    dickson = [polynomial(0), x]
    for _ in range(2, n+1):
        dickson.append((x*dickson[-1] + dickson[-2]) % psi)

    @lru_cache(maxsize=32768)
    def value(m, b):
        if min(m, p-m) == 1:
            return polynomial(b)
        return polynomial(b).compose_mod(dickson[min(m, p-m)], psi)

    pivots = {}
    with path.open() as rows:
        for line, raw in enumerate(rows, 1):
            left = right = polynomial(1)
            row = Counter()
            for m, b, e in json.loads(raw):
                if m not in indices or b not in masks or not isinstance(e, int) or e == 0:
                    raise ValueError(f"invalid term on relation line {line}")
                v = value(m, b)
                if abs(e) > 1:
                    v = v.pow_mod(abs(e), psi)
                if e > 0:
                    left = left * v % psi
                else:
                    right = right * v % psi
                row[b] += e << indices[m]
            if left != right:
                raise ValueError(f"polynomial identity failed on relation line {line}")
            if not insert(row, pivots, order, fixed_x=False):
                raise ValueError(f"no new unit pivot on relation line {line}")
    return pivots


def closure(pivots, supplied):
    have = set(supplied)
    for p, row in sorted(pivots.items()):
        if row.keys() - {p} <= have:
            have.add(p)
    return have


def extend_dickson(small, pivots):
    """Factor B(D_m) in F_2[T], keeping relations supported through degree 32."""
    masks = set(small)
    x = polynomial(2)
    dickson = [x*0, x]
    for _ in range(2, 8):
        dickson.append(x*dickson[-1] + dickson[-2])
    indices = frobenius_indices(DEGREE)
    for m in (3, 5, 7):
        for p in sorted(small):
            composed = polynomial(p)(dickson[m])
            factors = composed.factor()[1]
            if any(f.degree() > 32 for f, _ in factors):
                continue
            product = polynomial(1)
            row = {}
            for f, e in factors:
                q = mask_of(f)
                if q not in masks and not irreducible(f):
                    raise ArithmeticError("a higher-degree factor is reducible")
                masks.add(q)
                row[q] = e
                product *= f**e
            if product != composed:
                raise ArithmeticError("incorrect Dickson factorization")
            row[p] = row.get(p, 0) - (1 << indices[m])
            insert(row, pivots, ORDER, fixed_x=False)
    return masks


def select_targets(masks, pivots):
    """Supply free low columns and choose degree-16 inputs by newly available moment weight."""
    low = {p for p in masks if p < 1 << 16}
    targets = low - pivots.keys()
    have = closure(pivots, targets)
    if not low <= have:
        raise ArithmeticError("the low-degree pivots did not close")
    deps = {}
    for p in sorted(masks-have):
        if p in pivots:
            missing = pivots[p].keys() - {p} - have
            if missing <= deps.keys():
                deps[p] = set().union(*(deps[q] for q in missing))
        elif p < 1 << 17:
            deps[p] = {p}
    base = moment_bound({}, INDEX_FLOOR, 129, 3)
    weights = {d: moment_bound({d: 1}, INDEX_FLOOR, 129, 3) - base
               for d in {p.bit_length()-1 for p in masks}}
    scale = lcm(base.denominator, *(w.denominator for w in weights.values()))
    gain = {d: int(scale*w) for d, w in weights.items()}
    score = int(scale*base) + sum(gain[p.bit_length()-1] for p in have)
    while score <= (DEGREE-2)*scale:
        rewards = Counter()
        for p, missing in deps.items():
            if len(missing) == 1:
                rewards[next(iter(missing))] += gain[p.bit_length()-1]
        chosen = min(rewards, key=lambda p: (-rewards[p], p))
        score += rewards[chosen]
        targets.add(chosen)
        for p in list(deps):
            deps[p].discard(chosen)
            if not deps[p]:
                have.add(p)
                del deps[p]
    if closure(pivots, targets) != have:
        raise ArithmeticError("target selection disagrees with direct triangular substitution")
    return targets, have


def write_targets(targets):
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("mask", "degree"))
    out.writerows((p, p.bit_length()-1) for p in sorted(targets))


def read_compact_targets(masks, pivots, path=COMPACT_TARGETS):
    """Replay the alternative certificate using the same triangular identities."""
    with path.open(newline="") as source:
        rows = csv.reader(source)
        if next(rows, []) != ["mask", "degree"]:
            raise ValueError("expected a compact target table with columns mask,degree")
        targets = set()
        for mask, degree in rows:
            p = int(mask)
            if p not in masks or p in pivots or p in targets or int(degree) != p.bit_length()-1:
                raise ValueError(f"invalid or repeated compact target {p}")
            targets.add(p)
    return targets, closure(pivots, targets)


def check_local_minimality(targets, covered, pivots, counts, score):
    """Compute all single-deletion losses in the verified triangular system."""
    baseline = period_score({}, LOCAL_MOMENT)
    gains = {d: period_score({d: 1}, LOCAL_MOMENT)-baseline for d in counts}
    scale = lcm(*(gain.denominator for gain in gains.values()))
    scaled = {d: int(scale*gain) for d,gain in gains.items()}
    losses = dict.fromkeys(targets, 0)
    dependencies = {}
    for p in sorted(covered):
        if p in targets:
            sources = {p}
        else:
            sources = set().union(*(dependencies[q] for q in pivots[p] if q != p))
        dependencies[p] = sources
        for q in sources:
            losses[q] += scaled[p.bit_length()-1]
    least = min(losses.values())
    best = score - Fraction(least, scale)
    if best >= DEGREE-2 or {p for p in targets if losses[p] == least} != {13941, 16061}:
        raise ArithmeticError("incorrect score after a further deletion")
    return best


def checked_period_logs(name, paths, pivots, masks, f, a, projection):
    """Check submitted and derived powers directly in the specified period field."""
    r = polynomial(2)
    order = (1 << f.degree())-1
    if projection < 1 or order % projection:
        raise ValueError("projection must divide the field group order")
    group_exponent = order // projection
    base = r.pow_mod(projection, f)
    logs = {}

    def check_log(p, e):
        if p not in masks or not 0 <= e < group_exponent:
            raise ValueError(f"out-of-range mask or exponent for {p}")
        value = polynomial(p).compose_mod(a, f)
        if base.pow_mod(e, f) != value.pow_mod(projection, f):
            raise ValueError(f"incorrect {name} period-coordinate logarithm for mask {p}")
        logs[p] = e

    for path in paths:
        with path.open(newline="") as source:
            reader = csv.DictReader(source)
            if reader.fieldnames != ["mask", "exponent"]:
                raise ValueError(f"expected the columns mask,exponent in {path}")
            for row in reader:
                if None in row:
                    raise ValueError(f"extra CSV column in {path}")
                check_log(int(row["mask"]), int(row["exponent"]))
    given = len(logs)
    for p, row in sorted(pivots.items()):
        if p not in logs and row.keys()-{p} <= logs.keys():
            e = -sum(c * logs[q] for q, c in row.items() if q != p) % group_exponent
            check_log(p, e)
    return logs, given


def verify_submissions(name, paths, pivots, masks, moment=ORIGINAL_MOMENT, projected=False, taps=None):
    taps = CANDIDATES[name] if taps is None else taps
    f = modulus(DEGREE, taps)
    a = coordinate(f)
    check_known_order(f)
    projection = KNOWN if projected else 1
    logs, given = checked_period_logs(name, paths, pivots, masks, f, a, projection)
    counts = Counter(p.bit_length()-1 for p in logs)
    kind = "projected logarithms" if projected else "logarithms"
    print(f"{name}: {given} supplied and {len(logs)-given} derived {kind} checked.")
    actual = period_score(counts, moment)
    print(f"Actual moment score from the verified values: {actual}.")
    if actual > DEGREE-2:
        if moment == LOCAL_MOMENT:
            check_local_floor()
        else:
            from batch_degree_1229 import verify_published
            from check_1229_wheel import verify_extension
            from check_degree_1229 import check as check_order
            check_order(10**10, taps)
            bound = verify_published()
            if moment == WHEEL_MOMENT:
                bound = verify_extension()
            if bound + 1 != moment[0]:
                raise ArithmeticError("the index hypothesis failed")
        print(f"Full order proved for the {name} candidate.")


def example89():
    n = 89
    order = (1 << n) - 1
    f = modulus(n, (3, 5, 6))
    a = coordinate(f)
    r = polynomial(2)
    anchor = 237608358309219314788467309
    if r.pow_mod(anchor, f) != a:
        raise ArithmeticError("the supplied degree-89 period logarithm failed")
    pivots = read_relations(small_irreducibles(10), n, DATA / "degree-89-period-relations.jsonl")
    powers = recover(pivots, order)
    needed = small_irreducibles(8)
    if not needed <= powers.keys():
        raise ArithmeticError("the degree-89 identities did not cover all requested irreducibles")
    for p in needed:
        v = polynomial(p).compose_mod(a, f)
        if a.pow_mod(powers[p], f) != v or r.pow_mod(anchor*powers[p] % order, f) != v:
            raise ArithmeticError(f"degree-89 exponentiation failed for mask {p}")
    counts = Counter(p.bit_length()-1 for p in needed)
    score = moment_bound(counts, 1024, 30)
    if any(order % d == 0 for d in range(2, 1024)) or score <= n-2:
        raise ArithmeticError("the degree-89 proper-index exclusion failed")
    print(f"Degree 89: {len(pivots)} identities and one supplied logarithm establish "
          f"all {len(needed)} powers through degree eight. Moment score {score} > 87.")
    print("Full order proved for the degree-89 Gauss period and the sparse root.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list-targets", action="store_true", help="emit the target CSV")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--compact", action="store_true", help="check the 3,399-target list")
    selection.add_argument("--wheel", action="store_true", help="use the sieved index bound and 3,380 targets")
    selection.add_argument("--local-floor", action="store_true", help="use the nine-window index bound and 3,340 targets")
    parser.add_argument("--example-89", action="store_true", help="replay the complete one-logarithm example")
    candidate = parser.add_mutually_exclusive_group()
    candidate.add_argument("--candidate", choices=CANDIDATES, help="named modulus used for submitted exponents")
    candidate.add_argument("--taps", nargs=3, type=int, metavar=("A", "B", "C"),
                           help="use X^1229+X^C+X^B+X^A+1 as the sparse modulus")
    parser.add_argument("--logs", nargs="+", type=Path, help="verify supplied powers of the sparse root")
    parser.add_argument("--projected", action="store_true", help="verify logarithms after raising both sides to the known part of the order")
    args = parser.parse_args()
    if args.example_89:
        if any((args.list_targets, args.compact, args.wheel, args.local_floor, args.logs,
                args.candidate, args.taps, args.projected)):
            parser.error("--example-89 is a standalone certificate")
        example89()
        sys.exit(0)
    if args.taps and not 0 < args.taps[0] < args.taps[1] < args.taps[2] < DEGREE:
        parser.error("expected 0 < A < B < C < 1229")
    if bool(args.logs) != bool(args.candidate or args.taps) or (args.list_targets and args.logs):
        parser.error("log submissions require --candidate or --taps and at least one CSV")
    if args.projected and not args.logs:
        parser.error("--projected requires --logs and a candidate")
    small = small_irreducibles()
    pivots = read_relations(small)
    raw_count = len(pivots)
    masks = extend_dickson(small, pivots)
    target_path = WHEEL_TARGETS if args.wheel else COMPACT_TARGETS if args.compact else TARGETS
    moment = WHEEL_MOMENT if args.wheel else ORIGINAL_MOMENT
    if args.local_floor:
        target_path, moment = LOCAL_TARGETS, LOCAL_MOMENT
        wheel, _ = read_compact_targets(masks, pivots, WHEEL_TARGETS)
        if len(wheel) != 3380 or len(LOCAL_REMOVED) != 40 or not LOCAL_REMOVED <= wheel:
            raise ArithmeticError("the forty deletions do not match the wheel target archive")
        targets = wheel - LOCAL_REMOVED
        covered = closure(pivots, targets)
        if len(covered) != 6660 or any(p.bit_length() != 14 for p in LOCAL_REMOVED):
            raise ArithmeticError("incorrect local closure or deletion degree")
    elif target_path == TARGETS:
        targets, covered = select_targets(masks, pivots)
    else:
        targets, covered = read_compact_targets(masks, pivots, target_path)
    counts = Counter(p.bit_length()-1 for p in covered)
    score = period_score(counts, moment)
    if args.local_floor and score != LOCAL_SCORE:
        raise ArithmeticError("the local score disagrees with the archived rational bound")
    if score <= DEGREE-2:
        raise ArithmeticError("covered degree counts fall short of the character bound")
    if args.list_targets:
        write_targets(targets)
    else:
        with target_path.open(newline="") as source:
            rows = list(csv.reader(source))
        if rows != [["mask", "degree"]] + [[str(p), str(p.bit_length()-1)] for p in sorted(targets)]:
            raise ArithmeticError("the published target list differs from reconstruction")
        if args.local_floor:
            check_local_floor()
            runner_up = check_local_minimality(targets, covered, pivots, counts, score)
            print(f"Best score after any additional single deletion: {runner_up} < {DEGREE-2}.")
        print(f"{raw_count} listed identities and {len(pivots)-raw_count} further unit pivots verified. "
              f"{len(targets)} inputs imply {len(covered)} polynomial logarithms.")
        print(f"Their conditional moment score is {score} > {DEGREE-2}.")
        if args.logs:
            name = args.candidate or "taps " + ",".join(map(str, args.taps))
            verify_submissions(name, args.logs, pivots, masks, moment, args.projected, args.taps)
