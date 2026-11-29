"""Reconstruct the Seroussi degree-fifty frontier with shared source poles.

The --anchored input is anchored.bin from check_1229_real_quintic_frontier.py,
--signed is complete.txt from check_1229_split_cubic_sources.py, and --individual
is individual.txt from check_1229_complete_real_secants.py. The two executables
are built from degree_1229_dyadic.cpp and check_1229_seroussi_prescribed_poles.cpp.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import gzip
import hashlib
import json
from math import gcd
from pathlib import Path

from check_1229_factor_base_orders import read_table
from check_1229_octic_norms import fixed_masks
from check_1229_pole_subset_orders import targets
from check_1229_real_quintic_frontier import FACTOR, INDEX, Q, checked_bytes, metadata, ordinary_batch, signed_digest
from check_1229_seroussi_cubic_halves import check_full_product
from check_1229_seroussi_prescribed_poles import check_pencils
from check_1229_sieved_quotients import require
from check_degree_1229 import GROUP
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def indexed_parents(path):
    contents = checked_bytes(path.read_bytes(), metadata("split-cubic-sources")["complete"]["signed_sha256"])
    parents = {}
    for line in contents.splitlines():
        mask, weight = line.split()
        p, w = int(mask, 16), int(weight)
        if p.bit_length() == 101:
            require(w % Q == 0 and p not in parents, "invalid parent coefficient")
            parents[p] = w // Q
    raw = gzip.decompress((DATA / "degree-1229-real-quintic-halvings.bin.gz").read_bytes())
    checked_bytes(raw, metadata("real-quintic-frontier")["index_sha256"])
    indices = dict(zip(sorted(parents), (j for j, in INDEX.iter_unpack(raw)), strict=True))
    require(len(indices) == 5139, "incomplete degree-100 frontier")
    return parents, indices


def batches(call, records, workers):
    chunks = [records[i:i+8] for i in range(0, len(records), 8)]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        yield from pool.map(call, chunks)


def numerical_multipliers(terms, path, cert, model, dyadic):
    expected = metadata("complete-real-secants")["tables"]["individual"]["sha256"]
    with path.open("rb") as src:
        require(hashlib.file_digest(src, "sha256").hexdigest() == expected,
                "incorrect full-logarithm export")
        src.seek(0)
        logs = dict(tuple(map(int, line.split())) for line in src)
    known = terms.keys() & logs.keys()
    require(len(known) == 211 and {2, 3} <= known and not (terms.keys() - known) & fixed_masks(),
            "unexpected numerical factors")
    field = polynomial(model)
    component = sum(terms[m]*logs[m] for m in known) % GROUP
    value = polynomial(1)
    for m in known:
        value = value*polynomial(m).pow_mod(terms[m] % GROUP, field) % field
    row = metadata("sieved-quotients")["roots"]["seroussi"]
    x = polynomial(2)
    quotient_log = 0
    quotient = polynomial(1)
    for key, sign in (("numerator_small", 1), ("denominator_small", -1)):
        p = polynomial(int(row[key], 16))
        quotient_log += sign*sum(mult*logs[mask_of(factor)] for factor, mult in p.factor()[1])
        quotient = quotient*(p if sign == 1 else p.xgcd(field)[1]) % field
    whole = (component + Q**3*quotient_log) % GROUP
    require(x.pow_mod(component, field) == value and
            x.pow_mod(whole, field) == value*quotient.pow_mod(Q**3, field) % field and
            (str(component), str(whole)) == (cert["component_log"], cert["whole_log"]),
            "full numerical multiplier differs")
    require(gcd(component, GROUP) == cert["component_index"] and gcd(whole, GROUP) == cert["whole_index"],
            "incorrect multiplier indices")
    # Rebuild the 2057 degree-300 siblings and check their product with the distinguished
    # component against the actual sparse root in its common field coordinate.
    targets(field, dyadic, metadata("real-quintic-frontier")["denominator_power"])


def replay(args):
    with gzip.open(DATA / "degree-1229-cross-parent-poles.json.gz", "rt") as src:
        cert = json.load(src)
    previous = metadata("real-quintic-frontier")["prescribed"]
    terms = dict(FACTOR.iter_unpack(checked_bytes(args.anchored.read_bytes(), previous["signed_sha256"])))
    weights, indices = indexed_parents(args.signed)
    model, _ = read_table()
    prior = metadata("seroussi-cubic-pencil")
    constants = int(prior["field_modulus"], 16)
    verify = partial(check_pencils, args.poles.resolve(), model, constants)
    anchors = {}
    for entry in metadata("seroussi-prescribed-poles")["rows"]:
        row = tuple(int(v, 16) for v in entry)
        anchors.setdefault(row[0], row)
    anchor_rows = list(anchors.values())
    anchor_sources = {}
    for row, edges in zip(anchor_rows, (e for batch in batches(verify, anchor_rows, args.workers) for e in batch),
                          strict=True):
        anchor_sources[row[0]] = {m for m, v in edges.items() if v == (1, 0)}

    rows = [tuple(int(s, 16) for s in entry) for entry in cert["rows"]]
    mutable = {p for p, _, _, _, _ in rows}
    used = {m for _, _, m, _, _ in rows}
    require(len(mutable) == len(used) == len(rows) and mutable.isdisjoint(anchors), "repeated parent or pole")
    saving = 0
    for p, _, m, _, anchor in rows:
        require(p in weights and m in anchor_sources[anchor] and terms[m] == weights[anchor],
                "the retained line does not supply the indicated pole with the stated weight")
        saving += 1 + (weights[p] == -weights[anchor])

    changes = Counter()
    ordinary = partial(ordinary_batch, backend=args.dyadic, model=model)
    for bundle in batches(ordinary, [(p, indices[p]) for p in sorted(mutable)], args.workers):
        for parent, edges in bundle.items():
            require(used.isdisjoint(edges), "a designated retained pole lies on a removed line")
            for m, v in edges.items():
                changes[m] -= weights[parent]*v
    new_rows = [entry[:4] for entry in rows]
    checked = (e for batch in batches(verify, new_rows, args.workers) for e in batch)
    for (p, _, m, _), edges in zip(new_rows, checked, strict=True):
        require(edges.keys() & used == {m}, "unexpected additional designated pole")
        for mask, (source, compact) in edges.items():
            changes[mask] += weights[p]*(source-Q*compact)

    for m, delta in changes.items():
        value = terms.get(m, 0) + delta
        if value:
            terms[m] = value
        else:
            terms.pop(m, None)
    require(saving == cert["designated_saving"] and len(terms) - 211 == cert["unknown"]
            and signed_digest(terms, args.export) == cert["signed_sha256"],
            "signed cross-parent frontier differs")
    numerical_multipliers(terms, args.individual, cert, model, args.dyadic)
    if args.full_product:
        check_full_product(terms, int(prior["child"], 16), polynomial(model))
    print(f"{len(rows):,} changed parents; {cert['unknown']:,} unresolved degree-50 masks, "
          f"a decrease of {previous['unresolved_degree_50']-cert['unknown']:,}. "
          "Full numerical multipliers and the Seroussi root identity agree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("anchored", "signed", "individual", "poles", "dyadic"):
        parser.add_argument("--" + arg, type=Path, required=True)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--full-product", action="store_true", help="multiply all final signed factors with FLINT")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    replay(args)
