"""Check two degree-50 expansions of a degree-300 factor in Seroussi's pentanomial.

Supply complete.txt from check_1229_split_cubic_sources.py and individual-logs.txt
from check_1229_real_projective_logs.py. Compile degree_1229_dyadic.cpp and
check_1229_seroussi_prescribed_poles.cpp with NTL for the two native backends.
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
from struct import Struct

from check_1229_dyadic import native_rows
from check_1229_factor_base_orders import read_table
from check_1229_octic_norms import fixed_masks
from check_1229_seroussi_cubic_halves import check_full_product
from check_1229_seroussi_prescribed_poles import check_pencils
from check_1229_sieved_quotients import require
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial


Q = 1024
INDEX = Struct("<H")
FACTOR = Struct("<Qi")


def metadata(name):
    return json.loads((DATA / f"degree-1229-{name}.json").read_text())


def checked_bytes(content, digest):
    require(hashlib.sha256(content).hexdigest() == digest, "input digest mismatch")
    return content


def ordinary_batch(jobs, backend, model):
    terms = {parent: {} for parent, _ in jobs}
    for parent, child, source, compact in native_rows(backend, "expand-lines", model, jobs):
        require(child.bit_length() == 51 and (source, compact) in [(1, 0), (0, 1)]
                and child not in terms[parent], "unexpected ordinary child")
        terms[parent][child] = source - Q*compact
    require(all(Counter(row.values()) == {1: 1025, -Q: 4} for row in terms.values()),
            "incomplete ordinary halving")
    return terms


def signed_digest(terms, destination):
    digest = hashlib.sha256()
    output = destination.open("wb") if destination else None
    try:
        block = bytearray()
        for mask in sorted(terms):
            block.extend(FACTOR.pack(mask, terms[mask]))
            if len(block) >= 65536:
                digest.update(block)
                if output:
                    output.write(block)
                block.clear()
        digest.update(block)
        if output:
            output.write(block)
    finally:
        if output:
            output.close()
    return digest.hexdigest()


def check_known_product(terms, logs, field, record):
    degree_fifty = {m: e for m, e in terms.items() if m > 3}
    require(Counter(degree_fifty.values()) == {int(w): n for w, n in record["numerical_weights"].items()},
            "incorrect signed weights for numerical poles")
    exponent = sum(w*logs[m] for m, w in terms.items()) % COFACTOR
    require(exponent == int(record["projected_logarithm"]) and gcd(exponent, COFACTOR) == 1,
            "incorrect projected order")
    positive, negative = polynomial(1), polynomial(1)
    for m, w in terms.items():
        value = polynomial(m).pow_mod(abs(w), field)
        if w > 0:
            positive = positive*value % field
        else:
            negative = negative*value % field
    value = positive*negative.xgcd(field)[1] % field
    require(value.pow_mod(KNOWN, field) == polynomial(2).pow_mod(KNOWN*exponent, field)
            and all(value.pow_mod(GROUP//p, field) != 1 for p in PRIMES),
            "known multiplier fails a field order check")


def replay(args):
    cert = metadata("real-quintic-frontier")
    prior = metadata("seroussi-cubic-pencil")
    target = int(prior["child"], 16)
    branch = metadata("split-cubic-sources")[cert["branch"]]
    content = checked_bytes(args.signed.read_bytes(), branch["signed_sha256"])
    incoming = {int(m, 16): int(e) for m, e in (line.split() for line in content.splitlines())}
    require(all(w % Q == 0 for w in incoming.values()) and incoming[3] == 2*incoming[2],
            "incorrect normalization of parent weights")
    parents = {p: w//Q for p, w in incoming.items() if p.bit_length() == 101}
    require(len(parents) == cert["parents"] and len(incoming) == len(parents)+2, "incorrect parents")
    model, logs = read_table()
    field = polynomial(model)
    content = checked_bytes(args.catalogue.read_bytes(), metadata("real-projective-log-census")["single_logs_sha256"])
    logs.update(dict(tuple(map(int, line.split())) for line in content.splitlines()))
    known = fixed_masks() | logs.keys()
    poles = metadata("seroussi-prescribed-poles")
    rows = [tuple(int(v, 16) for v in row) for row in poles["rows"]]
    edges = check_pencils(args.poles.resolve(), model, int(prior["field_modulus"], 16), rows)
    chosen = {}
    for (parent, _, pole, _), row in zip(rows, edges, strict=True):
        require(parent in parents and known.intersection(row) == {pole}
                and logs[pole] == int(poles["pole_logs"][hex(pole)]),
                "incorrect prescribed pole or parent")
        chosen.setdefault(parent, row)
    require(len(chosen) == 210, "incomplete choice of prescribed parents")

    indices = gzip.decompress((DATA / "degree-1229-real-quintic-halvings.bin.gz").read_bytes())
    checked_bytes(indices, cert["index_sha256"])
    jobs = list(zip(sorted(parents), (j for j, in INDEX.iter_unpack(indices)), strict=True))
    batches = [jobs[i:i+12] for i in range(0, len(jobs), 12)]
    run = partial(ordinary_batch, backend=args.dyadic, model=model)
    offset = incoming[2] + 50*Q*sum(parents.values())
    require(offset == cert["denominator_power"] and gcd(offset, GROUP) == 1, "incorrect denominator power")
    terms = {2: offset, 3: 2*offset}
    difference = Counter()
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for batch in pool.map(run, batches):
            for parent, row in batch.items():
                w = parents[parent]
                require(terms.keys().isdisjoint(row), "ordinary rows share a child")
                terms.update((m, w*v) for m, v in row.items())
                if parent in chosen:
                    difference.subtract({m: w*v for m, v in row.items()})
                    difference.update({m: w*(s-Q*c) for m, (s, c) in chosen[parent].items()})
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    for name, filename in [("ordinary", "signed.bin"), ("prescribed", "anchored.bin")]:
        record = cert[name]
        if name == "prescribed":
            for m, change in difference.items():
                weight = terms.get(m, 0)+change
                if weight:
                    terms[m] = weight
                else:
                    terms.pop(m, None)
        hit = known.intersection(terms)
        require(len(terms)-2 == record["degree_50"] and len(hit)-2 == record["numerical_degree_50"]
                and {2, 3} <= hit, "incorrect numerical overlap")
        require(signed_digest(terms, args.export / filename if args.export else None) == record["signed_sha256"],
                "incorrect signed product digest")
        if name == "prescribed":
            require(len(terms)-len(hit) == record["unresolved_degree_50"], "incorrect unresolved count")
            check_known_product({m: terms[m] for m in hit}, logs, field, record)
        if args.full_product:
            check_full_product(terms, target, field)
        print(f"{name}: {len(terms)-2:,} degree-50 factors, {len(hit)-2} numerical.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True)
    parser.add_argument("--poles", type=Path, required=True)
    parser.add_argument("--signed", type=Path, required=True)
    parser.add_argument("--catalogue", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--export", type=Path, help="write sorted little-endian uint64 mask/int32 exponent pairs")
    parser.add_argument("--full-product", action="store_true", help="also multiply both composed products directly")
    replay(parser.parse_args())
