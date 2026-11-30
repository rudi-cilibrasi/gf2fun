"""Verify the best q=256 compact splitting at both places of Seroussi's dyadic fraction.

Build the adjacent C++17 file with -O3 -march=native -fopenmp -lntl and pass the executable.
The default replays both signed identities and their combination in the original field.
The optional export lists (B-degree, signed exponent, packed polynomial in hexadecimal).
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, bits, scalar
from check_1229_height_two_dyadic_root import rational_pair
from check_1229_height_two_place_halves import absolute_parent, require, unpack
from check_factor_base import DATA


def run(backend, jobs, export):
    with gzip.open(DATA/"degree-1229-height-two-models.json.gz", "rt") as stream:
        model, = [m for m in json.load(stream)["models"] if (m["u"], m["v"]) == (6, 246)]
    archive = json.loads((DATA/"degree-1229-height-two-q256.json").read_text())
    base = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var="z")
    ring = fq_default_poly_ctx(base)
    scalars = [scalar(i, base) for i in range(1024)]
    x = ring.gen()
    field = unpack(int(model["relative_modulus_packed_hex"], 16), ring, scalars)
    root = binary_polynomial(int(model["sparse_root_hex"]["seroussi"], 16), ring) % field
    require(sum((root.pow_mod(j, field) for j in (2, 6, 15, 1229)), ring.one()).is_zero(),
            "incorrect Seroussi root")
    y = x.pow_mod(256, field)
    require(x*(y**8+y**4+scalars[246]) % field == ring([scalars[6]]), "incorrect q=256 map")
    numerator, denominator = rational_pair(field, root.pow_mod(1 << 20, field), scalars[311])
    scalar_ratio = numerator.leading_coefficient()/denominator.leading_coefficient()
    require(bits(scalar_ratio) == 816, "incorrect scalar in Seroussi fraction")
    terms = {}
    product = ring.one()
    environments = dict(os.environ, OMP_NUM_THREADS=str(jobs))
    for key, parent, m, direction in (("den", denominator.monic(), 128, -1),
                                      ("num", numerator.monic(), 512, 1)):
        row = archive[key]
        require(parent.degree() == 2*m == row["degree"] and parent.is_irreducible(), "incorrect parent")
        packed = sum(bits(c) << (10*i) for i, c in enumerate(parent))
        fields = [2*m, absolute_parent(parent), packed, row["line"], *(int(e, 16) for e in row["matrix"])]
        result = subprocess.run([backend], input=" ".join(map(str, fields))+"\n", text=True,
                                stdout=subprocess.PIPE, env=environments, check=True)
        head, *output = result.stdout.splitlines()
        require(head == f"parent {2*m} {row['line']} 257 5 1", "incorrect native split")
        children = sorted(tuple(map(int, line.split())) for line in output)
        require(Counter((s, d) for s, d, _ in children) == {(1, m): 257, (-1, m): 5, (-1, 2*m): 1},
                "incorrect number or degrees of children")
        receipt = "".join(f"{s} {d} {label:x}\n" for s, d, label in children)
        require(sha256(receipt.encode()).hexdigest() == row["terms_sha256"], "incorrect child receipt")
        positive, negative = ring.one(), ring.one()
        for sign, degree, label in children:
            child = unpack(label, ring, scalars)
            require(child.is_monic() and child.degree() == degree and label not in terms and child != parent,
                    "unexpected norm degree, duplicate, or repeated parent")
            if sign == 1:
                positive = positive*child % field
                terms[label] = degree, direction
            else:
                negative = negative*child % field
                terms[label] = degree, -256*direction
        unit = x.pow_mod(m, field)*(parent*negative % field).pow_mod(256, field) % field
        unit = unit*positive.inverse_mod(field) % field
        require(unit == ring([scalars[row["unit"]]]), "original-field scalar identity failed")
        contribution = positive*negative.pow_mod(256, field).inverse_mod(field) % field
        product = product*(contribution if direction == 1 else contribution.inverse_mod(field)) % field
        print(f"Degree {2*m}: verified 257 source places, 5 compact linear roots and 1 compact quadratic, "
              f"unit {row['unit']}. Every deficient compact has type (2,2,2,2) and every pencil "
              f"contains at most one quadratic above this B-place.", flush=True)
    factor = ring([scalar_ratio**256*scalars[archive["num"]["unit"]]/scalars[archive["den"]["unit"]]])
    require(len(terms) == 526 and factor*product % field == x.pow_mod(384, field)*root.pow_mod(1 << 28, field) % field,
            "combined sparse-root equation failed")
    if export:
        with export.open("w") as stream:
            for label, (degree, exponent) in sorted(terms.items()):
                stream.write(f"{degree} {exponent} {label:x}\n")
    print("Verified the combined original-field identity for the Seroussi root with 526 distinct places.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    run(args.backend.resolve(), args.jobs, args.export)
