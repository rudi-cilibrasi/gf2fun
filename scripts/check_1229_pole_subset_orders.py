"""Bound the number of nonprimitive residual products in actual Seroussi equations.

Use complete.txt from check_1229_split_cubic_sources.py. The native backends
are degree_1229_dyadic.cpp and census_1229_pole_subsets.cpp, compiled with NTL.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from math import gcd
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx
from check_1229_factor_base_orders import read_table
from check_1229_norm_height import sparse_root
from check_1229_real_quintic_frontier import Q, metadata
from check_1229_sieved_quotients import require
from check_1229_sparse_cubic_pencils import signed_children
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import polynomial
from period_coordinate import mask_of


def subset_separation(logs, fixed_logs):
    sums = [0]
    for log in logs:
        sums += [(x+log) % COFACTOR for x in sums]
    ring = fmpz_mod_poly_ctx(COFACTOR)
    level = [ring([-x, 1]) for x in sums]
    while len(level) > 1:
        level = [a*b for a, b in zip(level[::2], level[1::2], strict=True)]
    # Evaluating at the negative offset also certifies every translated known side.
    for fixed in fixed_logs:
        require(gcd(int(level[0](-fixed)), COFACTOR) == 1, "a known multiplier misses a cofactor prime")
    differences = level[0].derivative().multipoint_evaluate(sums)
    require(all(gcd(int(value), COFACTOR) == 1 for value in differences),
            "two subset products agree modulo a cofactor prime")


def targets(field, dyadic, offset):
    archive = metadata("sieved-quotients")["roots"]["seroussi"]
    degrees = signed_children("seroussi", archive, field, dyadic)
    parent = int(metadata("seroussi-cubic-pencil")["child"], 16)
    require(degrees.pop(parent) == 1 and archive["sparse_power"] == 1 and archive["generator_power"] == 0,
            "incorrect degree-300 incidence in the sparse root")
    h = polynomial(10).pow_mod(offset, field)
    component = polynomial(parent).pow_mod(Q**2, field)*h.xgcd(field)[1] % field
    # Compose the 2057 unchanged factors, checking the whole sparse-root identity.
    groups = defaultdict(lambda: polynomial(1))
    for mask, w in degrees.items():
        groups[w] = groups[w]*polynomial(mask) % field
    whole = component
    for w, value in groups.items():
        whole = whole*value.pow_mod(w*Q**2 % GROUP, field) % field
    u, v = [polynomial(int(archive[side+"_small"], 16)) for side in ("numerator", "denominator")]
    known = (u*v.xgcd(field)[1] % field).pow_mod(Q**3, field)*h % field
    sparse = sparse_root("seroussi", field)
    require(whole*known % field == sparse.pow_mod(Q**3 << archive["frobenius"], field),
            "composed equation fails in the original field")
    return [mask_of(component), mask_of(whole), mask_of(h.xgcd(field)[1] % field),
            mask_of(known.xgcd(field)[1] % field)]


def check_transfers(backend, chosen, weights, model, component, seroussi, offset, expected):
    field = polynomial(model)
    row = metadata("sieved-quotients")["roots"]["product"]
    u, v = [polynomial(int(row[s+"_small"], 16)) for s in ("numerator", "denominator")]
    product = sparse_root("product", field).pow_mod(Q**3 << row["frobenius"], field)
    product = product*(v*u.xgcd(field)[1] % field).pow_mod(Q**3, field) % field
    product = product*polynomial(10).pow_mod(-offset % GROUP, field) % field
    targets = {"component": component, "product": mask_of(product), "seroussi": seroussi}
    parents = sorted(chosen)[:50]
    source = [f"{model} {KNOWN} {len(parents)} {len(targets)}"]
    source.extend(f"{chosen[p]} {weights[p]}" for p in parents)
    source.extend(f"{name} {value}" for name, value in targets.items())
    run = subprocess.run([backend.resolve(), "25"], input="\n".join(source)+"\n", text=True,
                         capture_output=True, check=True)
    totals = {}
    for line in run.stdout.splitlines():
        kind, name, count, *size = line.split()
        if kind == "total":
            require(name not in totals and size == [str(2**50)], "incorrect transfer search size")
            totals[name] = int(count)
        else:
            require(kind == "hit", "unexpected transfer output")
    require(totals == expected, "transfer census differs")
    print(f"Projected matches among {2**50:,} numerical subset products: {totals}.")


def replay(args):
    cert = metadata("pole-subset-orders")
    signed = args.signed.read_bytes()
    require(hashlib.sha256(signed).hexdigest() == metadata("split-cubic-sources")["complete"]["signed_sha256"],
            "incorrect parent weights")
    weights = {int(p, 16): int(e)//Q for p, e in (line.split() for line in signed.splitlines())}
    archive = metadata("seroussi-prescribed-poles")
    chosen = {}
    for parent, _, pole, _ in archive["rows"]:
        chosen.setdefault(int(parent, 16), int(pole, 16))
    require(len(chosen) == cert["switchable_parents"], "incorrect number of independent line choices")
    count = cert["block_parents"]
    rows = [(chosen[p], weights[p]) for p in sorted(chosen)[:count]]
    logs = [w*int(archive["pole_logs"][hex(u)]) for u, w in rows]
    offset = metadata("real-quintic-frontier")["denominator_power"]
    model, base = read_table()
    component_offset = offset*(base[2]+2*base[3]) % COFACTOR
    whole_offset = (component_offset + Q**3*int(metadata("sieved-quotients")["roots"]["seroussi"]["offset"])) % COFACTOR
    subset_separation(logs, [component_offset, whole_offset])
    print(f"All {2**count:,} subset exponents are pairwise distinct modulo every prime dividing C.", flush=True)
    values = targets(polynomial(model), args.dyadic, offset)
    lines = [f"{model} {count}", " ".join(map(str, PRIMES)), " ".join(map(str, values))]
    lines.extend(f"{u} {w}" for u, w in rows)
    run = subprocess.run([args.backend.resolve()], input="\n".join(lines)+"\n", text=True,
                         capture_output=True, check=True)
    observed = [list(map(int, line.split())) for line in run.stdout.splitlines()]
    require(observed[:-1] == cert["prime_fibres"] and observed[-1] == cert["baseline_known_failures"],
            "incorrect prime-projection census")
    limit = cert["cofactor_prime_limit"]
    floor = int(metadata("prime-pair-front")["floor"])
    require(floor**limit <= COFACTOR < floor**(limit+1), "incorrect bound on the number of cofactor primes")
    upper = sum(row[2] for row in observed[:-1]) + limit
    size = 2**count
    print(f"Any fixed translate has at least {size-upper:,} primitive products per {size:,} choices.")
    if args.transfer_backend:
        check_transfers(args.transfer_backend, chosen, weights, model, values[0], values[1], offset,
                        cert["projected_subset_matches"])
    first, whole, first_known, whole_known = observed[-1]
    print(f"Exactly {size-first_known:,} component multipliers and {size-whole_known:,} whole-root multipliers are primitive.")
    print(f"With the other lines ordinary, at least {size-limit-first:,} component residuals and "
          f"{size-limit-whole:,} whole Seroussi residuals are primitive.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--signed", type=Path, required=True)
    parser.add_argument("--dyadic", type=Path, required=True)
    parser.add_argument("--backend", type=Path, required=True)
    parser.add_argument("--transfer-backend", type=Path, help="also search with compiled search_1229_pole_subsets.cpp")
    replay(parser.parse_args())
