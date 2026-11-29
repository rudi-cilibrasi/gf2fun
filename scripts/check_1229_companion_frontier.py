"""Verify directed reductions from the next degree-48 companion frontier."""
import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from math import gcd
from pathlib import Path

from check_1229_companion_closures import factor_row
from check_1229_cubic_constant_covers import GROUP
from check_1229_cubic_constant_descent import actual_targets, field_context
from check_factor_base import DATA, polynomial


def verify_rows(group):
    mask, rows = group
    modulus = polynomial(mask)
    field, ring = field_context(24, 0x100001B)
    return [dict(factor_row(row, field, ring, modulus)) for row in rows]


def check(path, workers, closures):
    frontier = json.loads(path.read_text())
    rows = frontier["rows"]
    model, = (row for row in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
              if row["q"] == 256)
    mask = int(model["modulus_hex"], 16)
    workers = min(max(1, workers), len(rows))
    stride = (len(rows) + workers - 1) // workers
    groups = [(mask, rows[i:i+stride]) for i in range(0, len(rows), stride)]
    if workers == 1:
        terms = verify_rows(groups[0])
    else:
        with ProcessPoolExecutor(workers) as pool:
            terms = [t for group in pool.map(verify_rows, groups) for t in group]
    known = set()
    used = set()
    for label, i in frontier["known"]:
        h = int(label, 16)
        if terms[i].keys() - known != {h} or gcd(terms[i][h], GROUP) != 1 or h in known:
            raise ArithmeticError("invalid auxiliary substitution")
        known.add(h)
        used.add(i)
    model_root = polynomial(int(model["sparse_root_hex"]["seroussi"], 16))
    actual, _ = actual_targets(polynomial(mask), model_root)
    old = json.loads((DATA / "degree-1229-cubic-constant-covers.json").read_text())
    new = json.loads(closures.read_text())
    published = {int(h,16) for h in new["indices"]}
    at_snapshot = {int(h,16) for h in frontier.get("closed",new["indices"])}
    if not at_snapshot <= published:
        raise ArithmeticError("the snapshot cites an uncertified Seroussi reduction")
    resolved = {int(row["target"], 16) for row in old} | at_snapshot | {0x11CCADF5E544B}
    unresolved = {m for m in actual if m.bit_length() == 49} - resolved
    targets = frontier["targets"]
    if len(targets) != len(unresolved) or {int(row["target"],16) for row in targets} != unresolved:
        raise ArithmeticError("incorrect set of remaining Seroussi inputs")
    scanned = {int(k, 16) for k in frontier["scanned"]}
    fresh = set()
    one_seed = 0
    two_seed = 0
    for row in targets:
        root = int(row["target"], 16)
        if actual[root] != row["index"] or root in known:
            raise ArithmeticError("invalid Seroussi target")
        component = {root}
        for child, parent, i in row["tree"]:
            a, b = int(child, 16), int(parent, 16)
            if a in component or b not in component or a == b:
                raise ArithmeticError("invalid companion spanning tree")
            if terms[i].keys() - known != {a, b} or gcd(terms[i][a]*terms[i][b], GROUP) != 1:
                raise ArithmeticError("invalid two-variable transfer")
            component.add(a)
            used.add(i)
        next_labels = {int(h,16) for h in row["unsearched"]}
        if component - scanned != next_labels or len(component) != row["component_size"]:
            raise ArithmeticError("the recorded frontier disagrees with its component")
        fresh.update(next_labels)
        if next_labels:
            one_seed += 1
        else:
            pair = row["two_seed"]
            h = int(pair["member"], 16)
            auxiliaries = {int(k, 16) for k in pair["labels"]}
            i = pair["row"]
            if (h not in component or len(auxiliaries) != 2 or auxiliaries & (component | scanned)
                    or pair["already_scanned"] != 0 or terms[i].keys() - known != auxiliaries | {h}
                    or gcd(terms[i][h], GROUP) != 1):
                raise ArithmeticError("invalid two-anchor transfer")
            two_seed += 1
            used.add(i)
    if used != set(range(len(rows))):
        raise ArithmeticError("unused or missing frontier identity")
    print(f"Verified {len(rows)} original-field identities and {len(known)} auxiliary substitutions.")
    print(f"{len(fresh)} unscanned single anchors cover {one_seed} Seroussi factors. "
          f"The other {two_seed} have two-anchor transfers.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path,
                        default=DATA / "degree-1229-companion-next-frontier.json")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--closures", type=Path, default=DATA / "degree-1229-companion-closures.json")
    args = parser.parse_args()
    check(args.certificate, args.workers, args.closures)
