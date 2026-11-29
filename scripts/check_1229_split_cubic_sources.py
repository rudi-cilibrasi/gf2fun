"""Verify split-source pencils on a degree-300 factor of the Seroussi root."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from math import gcd

from check_1229_factor_base_orders import read_table
from check_1229_seroussi_cubic_halves import check_full_product, encode, expand_batch
from check_1229_seroussi_cubic_pencil import expansion, verify_provenance
from check_1229_sieved_quotients import require, verify_quotient
from check_1229_octic_norms import fixed_masks
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial


ARCHIVE = DATA / "degree-1229-split-cubic-sources.json"
Q = 1024


def substitute(signed, indices, field_mask, backend, target):
    parents = sorted(p for p in signed if p.bit_length() == 201)
    equations = expand_batch(backend.resolve(), field_mask, list(zip(parents, indices, strict=True)))
    combined = Counter({p: Q*e for p, e in signed.items() if p not in equations})
    for parent, edges in equations.items():
        w = signed[parent]
        for child, e in edges.items():
            combined[child] += w*e
        combined[2] += w*100*Q
        combined[3] += w*200*Q
    combined = {p: e for p, e in combined.items() if e}
    check_full_product(combined, target, polynomial(field_mask))
    return combined


def verify(args):
    prior = json.loads((DATA / "degree-1229-seroussi-cubic-pencil.json").read_text())
    root = json.loads((DATA / "degree-1229-sieved-quotients.json").read_text())["roots"]["seroussi"]
    model, logs = read_table()
    field = polynomial(model)
    parents = verify_quotient("seroussi", root, field, polynomial(2).pow_mod(KNOWN, field))
    verify_provenance(args.dyadic, field, parents, root, prior)
    rows = json.loads(ARCHIVE.read_text())
    for name, row in rows.items():
        cert = dict(prior, a=row["a"], b=row["b"])
        signed, source, _ = expansion(cert, field, split_source_profile=row["compact_degrees"])
        require(Counter(p.bit_length()-1 for p in source) == {100: 2049},
                "wrong distinct binary source factors")
        combined = substitute(signed, row["halving_indices"], model, args.dyadic, int(prior["child"], 16))
        counts = dict(sorted(Counter(p.bit_length()-1 for p in combined).items()))
        text = encode(combined)
        require(counts == {int(d): n for d, n in row["final_degrees"].items()}
                and hashlib.sha256(text.encode()).hexdigest() == row["signed_sha256"],
                "incorrect combined product or degrees")
        print(f"{name}: all 1,025 source members split. Combined signed factors by binary degree: {counts}.")
        if name == "complete":
            require(combined[2] == -100*Q**2 and combined[3] == -200*Q**2
                    and all(e % Q == 0 for e in combined.values()), "incorrect common Frobenius power")
            weights = Counter(e//Q for p, e in combined.items() if p.bit_length() == 101)
            require(weights == {1: 2048, 2: 1, -1: 3075, Q: 12, -Q: 3}, "incorrect quintic coefficients")
            require(set(combined).intersection(fixed_masks()) == {2, 3}, "unexpected catalogue intersection")
            offset = ((logs[2] + 2*logs[3]) * (-100*Q)) % COFACTOR
            require(gcd(offset, COFACTOR) == 1 and
                    all(polynomial(10).pow_mod(100*Q*(GROUP//p), field) != 1 for p in PRIMES),
                    "the known multiplier has smaller order")
            print("The complete equation has 5,139 unknown quintics and a primitive known multiplier.")
        if args.export is not None:
            args.export.mkdir(parents=True, exist_ok=True)
            (args.export / f"{name}.txt").write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True, help="compiled scripts/degree_1229_dyadic.cpp")
    parser.add_argument("--export", type=Path, help="directory for the exact signed products")
    verify(parser.parse_args())
