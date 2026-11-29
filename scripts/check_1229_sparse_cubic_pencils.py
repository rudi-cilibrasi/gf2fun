"""Check quadratic pencils for degree-300 factors in two pentanomial logarithms."""

import argparse
import gzip
import json
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from pathlib import Path

from check_1229_cubic_constant_descent import field_context
from check_1229_dyadic import halving_relation, native_rows
from check_1229_seroussi_cubic_pencil import coefficient_norm, twist
from check_1229_sieved_quotients import ARCHIVE, require, verify_quotient
from check_degree_1229 import COFACTOR, KNOWN
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of


RECEIPT = DATA / "degree-1229-sparse-cubic-pencils.json.gz"
Q = 1024


def signed_children(name, row, field, backend):
    field_mask = mask_of(field)
    parents = verify_quotient(name, row, field, polynomial(2).pow_mod(KNOWN, field))
    requests = [(p, step) for (p, _), step in zip(parents, row["halving_steps"], strict=True)]
    groups = defaultdict(list)
    for parent, child, source, residual in native_rows(backend, "expand-lines", field_mask, requests):
        groups[parent].append((child, source, residual))
    require(set(groups) == {p for p, _ in parents}, "incorrect degree-600 parents")
    total = Counter()
    for (p, _), sign in zip(parents, (1, -1), strict=True):
        for child, weight in halving_relation(p, groups[p], field).items():
            total[child] += sign * Q * weight
    children = {p: (w + COFACTOR // 2) % COFACTOR - COFACTOR // 2
                for p, w in total.items() if w % COFACTOR}
    require(Counter(children.values()) == {1: 1025, -1: 1025, Q: 4, -Q: 4}
            and all(m.bit_length() == 301 for m in children), "invalid signed cubic frontier")
    return children


def check_batch(rows, modulus):
    constants, ring = field_context(100, modulus)
    t = ring.gen()
    h0, h1 = t**5 + t**2 + 1, t**3 + t

    def quadratic(values):
        require(len(values) == 3 and all(0 <= v < 2**100 for v in values), "invalid pencil coefficients")
        return ring([constants([(v >> i) & 1 for i in range(v.bit_length())]) for v in values])

    def lift(f):
        return f[0] * h1**2 + f[1] * h0 * h1 + f[2] * h0**2

    profiles = Counter()
    for mask_hex, weight, *coeffs in rows:
        mask = int(mask_hex, 16)
        p = t**3 + quadratic(coeffs[:3])
        a, b = quadratic(coeffs[3:6]), quadratic(coeffs[6:])
        require(mask_of(coefficient_norm(p)) == mask and irreducible(polynomial(mask)),
                "incorrect degree-300 norm")
        require(a.degree() == b.degree() == 2 and a.gcd(b).is_one(), "degenerate source pencil")
        compact = lift(a) * twist(b, 10) + lift(b) * twist(a, 10)
        residual, rem = divmod(compact, p)
        require(rem.is_zero() and not residual.is_zero(), "target does not divide the compact numerator")
        profile = tuple(sorted(f.degree() for f, m in residual.factor()[1] for _ in range(m)))
        require(profile and max(profile) <= 2, "higher-degree factor in compact cofactor")
        profiles[profile] += 1
    return profiles


def verify(args):
    parents = json.loads(ARCHIVE.read_text())
    field = polynomial(int(parents["model_modulus_hex"], 16))
    with gzip.open(RECEIPT, "rt") as stream:
        archive = json.load(stream)
    modulus = int(archive["constant_field"], 16)
    require(modulus.bit_length() == 101 and irreducible(polynomial(modulus)), "bad constant field")
    g = polynomial(2)
    y = g.pow_mod(Q, field)
    require((polynomial(10).compose_mod(y, field) * g - polynomial(37).compose_mod(y, field)) % field == 0,
            "field generator does not satisfy the Frobenius identity")

    require(set(archive["roots"]) == set(parents["roots"]), "missing a pentanomial root")
    claimed = set()
    for name, rows in archive["roots"].items():
        children = signed_children(name, parents["roots"][name], field, args.dyadic)
        weights = {int(row[0], 16): row[1] for row in rows}
        require(weights == children and len(weights) == len(rows) and claimed.isdisjoint(weights)
                and all(len(row) == 11 for row in rows), "incomplete, incorrect or repeated target")
        claimed.update(weights)
        batches = [rows[i:i+32] for i in range(0, len(rows), 32)]
        profiles = Counter()
        run = partial(check_batch, modulus=modulus)
        if args.workers == 1:
            for batch in batches:
                profiles.update(run(batch))
        else:
            with ProcessPoolExecutor(max_workers=args.workers) as pool:
                for counts in pool.map(run, batches, chunksize=1):
                    profiles.update(counts)
        print(f"{name}: {len(weights):,} of {len(children):,} signed degree-300 factors reduced to binary degrees dividing 200.",
              flush=True)
        for profile, count in sorted(profiles.items()):
            print(f"  {profile}: {count}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True, help="compiled scripts/degree_1229_dyadic.cpp")
    parser.add_argument("--workers", type=int, default=1, help="processes for independent pencil factorizations")
    verify(parser.parse_args())
