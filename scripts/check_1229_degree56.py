"""Verify the Product degree-56 relation and its two levels of halving."""
import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from math import gcd
from pathlib import Path

from check_1229_complete_factor_base_logs import GROUP, PRIMES, full_logarithms
from check_1229_degree57 import require
from check_1229_dyadic import halving_relation, native_rows
from check_1229_norm_height import checked_norm, sparse_root
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import DEGREE, mask_of


def verify(row, field):
    g = polynomial(2)
    j, s = row["frobenius"], row["multiplier_power"]
    require((j, s) == (489, 142956560) and row["multiplier_hex"] == "0x2"
            and row["index"] == (s // 149)*DEGREE + j and s % 149 == 0, "bad search parameters")
    parent = checked_norm(row["unknown"], 56)
    u, v = (polynomial(int(row[f"known_{side}_hex"], 16)) for side in ("numerator", "denominator"))
    require((mask_of(u), mask_of(v)) == (0x160cba416b42541f, 0x17904ef8aee72359), "wrong cofactors")
    r = sparse_root("product", field).pow_mod(1 << j, field)
    require((r*g.pow_mod(s, field)*v - parent*u) % field == 0, "incorrect field identity")
    logs = full_logarithms()

    def logarithm(part):
        value = 0
        for f, m in part.factor()[1]:
            e = logs[mask_of(f)]
            require(g.pow_mod(e, field) == f, "incorrect logarithm")
            value += m*e
        return value % GROUP

    a, b = logarithm(u), logarithm(v)
    offset = (a-b-s) % GROUP
    require(offset == int(row["offset"]) and parent*g.pow_mod(offset, field) % field == r,
            "incorrect offset")
    require(all(gcd(e, GROUP) == 1 for e in (a, b, a-b, s, offset)), "nonunit")
    for prime in PRIMES:
        require(parent.pow_mod(GROUP // prime, field) != 1, "parent fails known prime")
    return mask_of(parent)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, required=True)
    parser.add_argument("--expand", action="store_true", help="also multiply all second-level factors")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    model = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    modulus = int(model["modulus_hex"], 16)
    field = polynomial(modulus)
    require(field.degree() == DEGREE and irreducible(field), "invalid field")
    row = json.loads((DATA / "degree-1229-degree56.json").read_text())["product"]
    parent = verify(row, field)

    def expand(pair):
        mask, index = pair
        edges = native_rows(args.backend, "expand-lines", modulus, [pair])
        require(len(edges) == 1029 and all(p == mask and 2*(x.bit_length()-1) == mask.bit_length()-1
                                         for p, x, _, _ in edges), "wrong children")
        halving_relation(mask, (edge[1:] for edge in edges), field)
        return sorted(x for _, x, _, _ in edges)

    children = expand((parent, row["pencil_index"]))
    pairs = list(zip(children, row["second_indices"], strict=True))
    require(native_rows(args.backend, "replay-lines", modulus, pairs)
            == [(p, 1029, 14) for p in children], "second level failed")
    if args.expand:
        with ThreadPoolExecutor(args.jobs) as pool:
            for _ in pool.map(expand, pairs):
                pass
    print("Product degree 56 verified, 1029 degree-28 terms, 1058841 degree-14 occurrences")


if __name__ == "__main__":
    main()
