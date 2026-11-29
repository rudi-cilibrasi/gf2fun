"""Reduce every relative-degree-ten place of the specified Seroussi cubic."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from math import gcd
from pathlib import Path
import subprocess

from check_1229_factor_base_orders import read_table
from check_1229_octic_norms import fixed_masks
from check_1229_seroussi_cubic_pencil import expansion
from check_1229_sieved_quotients import require
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA, polynomial


ARCHIVE = DATA / "degree-1229-seroussi-cubic-halves.json"
Q = 1024


def encode(coefficients):
    return "".join(f"{p:#x} {c}\n" for p, c in sorted(coefficients.items()) if c)


def expand_batch(backend, field_mask, jobs):
    lines = [str(field_mask), *(f"{p} {j}" for p, j in jobs)]
    proc = subprocess.run([str(backend), "expand-lines"], input="\n".join(lines)+"\n",
                          text=True, capture_output=True, check=True)
    parents = {p: {} for p, _ in jobs}
    for line in proc.stdout.splitlines():
        p, child, a, b = map(int, line.split())
        require(p in parents and child.bit_length() == 101 and (a, b) in ((1, 0), (0, 1))
                and child not in parents[p], "unexpected child of a degree-200 place")
        parents[p][child] = a-Q*b
    for edges in parents.values():
        require(Counter(edges.values()) == {1: 1025, -Q: 4}, "incomplete split projective line")
    return parents


def check_full_product(terms, target, field):
    """Multiply the signed products in the original field, grouping equal exponents."""
    groups = {}
    for mask, exponent in terms.items():
        groups.setdefault(exponent, []).append(mask)
    one = polynomial(1)
    left, right = polynomial(target).pow_mod(Q**2, field), one
    for exponent, masks in groups.items():
        accumulated = one
        for start in range(0, len(masks), 8):
            block = one
            for mask in masks[start:start+8]:
                block *= polynomial(mask)
            accumulated = accumulated*block % field
        v = accumulated.pow_mod(abs(exponent), field)
        if exponent < 0:
            left = left*v % field
        else:
            right = right*v % field
    require(left == right and not left.is_zero(), "combined full-field product differs")


def replay(backend, workers, full_product=False):
    archive = json.loads(ARCHIVE.read_text())
    prior = json.loads((DATA / "degree-1229-seroussi-cubic-pencil.json").read_text())
    fmask, logs = read_table()
    field = polynomial(fmask)
    initial, _, _ = expansion(prior, field)
    require(hashlib.sha256(encode(initial).encode()).hexdigest() == prior["signed_sha256"]
            == archive["preceding_signed_sha256"], "wrong preceding signed expansion")
    parents = sorted(p for p in initial if p.bit_length() == 201)
    steps = archive["lines"]
    require(len(steps) == len(parents) == 499 and all(isinstance(s, int) and s > 0 for s in steps),
            "wrong degree-200 line indices")
    jobs = list(zip(parents, steps, strict=True))
    batches = [jobs[i:i+8] for i in range(0, len(jobs), 8)]
    merged = Counter({p: Q*c for p, c in initial.items() if p.bit_length() != 201})
    seen = set()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for result in pool.map(lambda batch: expand_batch(backend, fmask, batch), batches):
            for p, edges in result.items():
                require(seen.isdisjoint(edges), "shared child across different degree-200 parents")
                seen.update(edges)
                w = initial[p]
                for child, coefficient in edges.items():
                    merged[child] += w*coefficient
                merged[2] += w*100*Q
                merged[3] += w*200*Q
    require(len(seen) == archive["expansion_masks"] and seen.isdisjoint(initial),
            "unexpected collision with the preceding row")
    merged = {p: c for p, c in merged.items() if c}
    counts = Counter(p.bit_length()-1 for p in merged)
    require(dict(counts) == {int(d): n for d, n in archive["signed_degree_counts"].items()}
            and hashlib.sha256(encode(merged).encode()).hexdigest() == archive["signed_sha256"],
            "combined signed census differs")
    fixed = fixed_masks()
    known = {hex(p): c for p, c in merged.items() if p in fixed}
    require(known == archive["known"] == {"0x2": -54067200, "0x3": -108134400},
            "incorrect numerical catalogue overlap")
    offset = sum(logs[int(p, 16)]*c for p, c in known.items()) % COFACTOR
    h1 = polynomial(10)
    require(gcd(offset, COFACTOR) == 1 and
            all(h1.pow_mod(54067200*(GROUP//p), field) != 1 for p in PRIMES),
            "aggregated known term fails a primitive-order test")
    if full_product:
        check_full_product(merged, int(prior["child"], 16), field)
    return merged, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True, help="compiled scripts/degree_1229_dyadic.cpp")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--full-product", action="store_true", help="also multiply all 514,534 masks in the field")
    parser.add_argument("--export", type=Path, help="write signed hexadecimal mask and coefficient rows")
    args = parser.parse_args()
    if args.workers <= 0:
        parser.error("--workers must be positive")
    terms, counts = replay(args.dyadic.resolve(), args.workers, args.full_product)
    print(f"499 full split identities verified. Signed masks by binary degree: {dict(sorted(counts.items()))}")
    if args.full_product:
        print("The combined signed product agrees in the degree-1229 generator field.")
    if args.export:
        args.export.write_text(encode(terms))


if __name__ == "__main__":
    main()
