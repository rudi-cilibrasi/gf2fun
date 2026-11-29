"""Verify the first-level prescribed numerical factors for two degree-1229 sparse roots."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from itertools import combinations
from math import gcd
from pathlib import Path

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_dyadic import native_rows
from check_1229_norm_height import sparse_root
from check_1229_sieved_quotients import require
from check_1229_three_place_quotients import field_product
from check_degree_1229 import GROUP, PRIMES
from check_factor_base import DATA, modulus, polynomial


def verify(row, backend, field_mask, full):
    field = polynomial(field_mask)
    g = polynomial(2)
    source, j, shift = row["source"], row["j"], row["shift"]
    if source == "elliptic":
        model = json.loads((DATA / "degree-1229-elliptic-short-quotients.json").read_text())
        root = polynomial(int(model["root"], 16))
        taps = model["taps"]
    else:
        require(source == "seroussi", "unknown sparse root")
        root = sparse_root(source, field)
        taps = (2, 6, 15)
    require(modulus(1229, taps).compose_mod(root, field) == 0, "invalid sparse coordinate")
    p, d = (int(row[key], 16) for key in ("numerator", "denominator"))
    require(p.bit_length() == d.bit_length() == 641 and p != d and 0 <= j < 1229
            and shift in (0, 1) and polynomial(d)*root.pow_mod(1 << j, field)*g**shift % field == polynomial(p),
            "incorrect sparse-root quotient")
    pole = int(row["pole"], 16)
    require(pole.bit_length() == 21 and gcd(full[pole], GROUP) == 1, "invalid numerical pole")
    signed = Counter()
    for side, parent, sign in (("numerator", p, 1), ("denominator", d, -1)):
        prescribed = side == row["prescribed_side"]
        if prescribed:
            r = [parent, *(int(v, 16) for v in row["matrix"])]
            edges = native_rows(backend, "expand", field_mask, [r])
        else:
            edges = native_rows(backend, "expand-lines", field_mask, [[parent, row["ordinary_line"]]])
        profile = Counter()
        seen = set()
        for mask, m, left, right in edges:
            require(mask == parent and m not in seen, "duplicate child or changed parent")
            seen.add(m)
            profile[m.bit_length()-1, left, right] += 1
            signed[m] += sign*(left-1024*right)
        expected = {(320, 1, 0): 1024 if prescribed else 1025, (320, 0, 1): 4}
        if prescribed:
            expected[20, 16, 0] = 1
            require(pole in seen, "prescribed source pole absent")
        require(profile == expected, "unexpected degrees or multiplicities")
    contribution = signed.pop(pole)*full[pole]
    require(len(signed) == 2057 and all(e in (1, -1, 1024, -1024) for e in signed.values()),
            "incorrect unresolved factor support")
    known = (contribution - 1024*shift) % GROUP
    value = field_product(signed, field)
    require(root.pow_mod(1 << (j+10), field) == g.pow_mod(known, field)*value % field,
            "whole-root product failed in the primitive-generator field")
    return known, gcd(known, GROUP)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("backend", type=Path, help="compiled scripts/degree_1229_dyadic.cpp")
    cli.add_argument("--jobs", type=int, default=4, help="concurrent row replays")
    args = cli.parse_args()
    require(args.jobs >= 1, "positive worker count required")
    rows = json.loads((DATA / "degree-1229-top-numerical-poles.json").read_text())
    mask = int(json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())["modulus_hex"], 16)
    logs = full_logarithms()
    require(Counter(r["source"] for r in rows) == {"elliptic": 4, "seroussi": 2},
            "wrong number of sparse quotients")
    offsets = {"elliptic": [], "seroussi": []}
    with gzip.open(DATA / "degree-1229-top-pole-family.json.gz", "rt") as stream:
        more = json.load(stream)
    require(len(more) == 48 and all(r["source"] == "seroussi" for r in more),
            "unexpected additional quotient family")
    seroussi = [r for r in rows + more if r["source"] == "seroussi"]
    require(len({r["j"] for r in seroussi}) == 47 and
            len({(r["numerator"], r["denominator"]) for r in seroussi}) == 48,
            "unexpected number of distinct Frobenius indices or quotient pairs")
    def check_row(r):
        known, index = verify(r, args.backend, mask, logs)
        require(str(known) == r["full_offset"] and index == r["offset_index"] == 1, "incorrect full exponent or index")
        return r["source"], known*pow(2, -r["j"]-10, GROUP) % GROUP
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for name, offset in pool.map(check_row, rows + more):
            offsets[name].append(offset)
    for name, values in offsets.items():
        pairs = list(combinations(values, 2))
        require(all(gcd(a-b, GROUP) == 1 for a, b in pairs), "imprimitive normalized quotient")
        print(name, len(pairs), "primitive quotients between normalized unresolved products")
    field = polynomial(mask)
    root = sparse_root("seroussi", field)
    for prime in PRIMES:
        projection = root.pow_mod(GROUP//prime, field)
        generator = polynomial(2).pow_mod(GROUP//prime, field)
        require(all(generator.pow_mod(b % prime, field) != projection for b in offsets["seroussi"]),
                "normalized unresolved product misses a known prime")
    require(len(offsets["seroussi"]) == 50, "unexpected Seroussi family size")
    field = polynomial(mask)
    root, g = sparse_root("seroussi", field), polynomial(2)
    for prime in PRIMES:
        root_component = root.pow_mod(GROUP//prime, field)
        base_component = g.pow_mod(GROUP//prime, field)
        require(root_component != 1 and all(base_component.pow_mod(b % prime, field) != root_component
                for b in offsets["seroussi"]), "a Seroussi product misses a known prime")
    print("50 Seroussi products of 2057 unresolved factors each pass the four known-prime tests")
