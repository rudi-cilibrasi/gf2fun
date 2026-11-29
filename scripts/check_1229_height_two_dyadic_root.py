"""Verify the two-place equation for the entire Seroussi root in model (6,246).

With --backend, replay the two splitting pencils using the executable built
from check_1229_height_two_place_halves.cpp. Add --second to replay all
2,052 child pencils. Requires python-flint.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, bits, scalar
from check_1229_height_two_place_halves import absolute_parent, require, unpack
from check_factor_base import DATA


SECOND_ROUND = {
    1024: (13, "6c42d157ce503d70a9694378258a7765c28310115b244032137c93ca59f9884c"),
    256: (17, "40905776e1bef5d4d7e291b86c4b5bf1a7e1f4f324ef50c79bf0613c5691d2e0"),
}


def rational_pair(field, target, parameter):
    # Every pair (b,d) in this Euclidean sequence has b = target*d mod field.
    a, b = field, target
    ring = field.context()
    c, d = ring.zero(), ring.one()
    high = None
    while b.degree() > 972:
        if b.degree() == 1024:
            high = b, d
        quotient, remainder = divmod(a, b)
        a, b = b, remainder
        c, d = d, c+quotient*d
    require(high is not None and high[1].degree() == 204 and b.degree() == 972
            and d.degree() == 256, "wrong Euclidean rows")
    return b+parameter*high[0], d+parameter*high[1]


def check(backend, show_places, second, side="both"):
    with gzip.open(DATA/"degree-1229-height-two-models.json.gz", "rt") as stream:
        field_data, = [r for r in json.load(stream)["models"] if (r["u"], r["v"]) == (6, 246)]
    base = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var="z")
    ring = fq_default_poly_ctx(base)
    scalars = [scalar(i, base) for i in range(1024)]
    field = unpack(int(field_data["relative_modulus_packed_hex"], 16), ring, scalars)
    root = binary_polynomial(int(field_data["sparse_root_hex"]["seroussi"], 16), ring) % field
    require(sum((root.pow_mod(k, field) for k in (2, 6, 15, 1229)), ring.one()).is_zero(),
            "wrong pentanomial root")
    target = root.pow_mod(1 << 20, field)
    numerator, denominator = rational_pair(field, target, scalars[311])
    unit = numerator.leading_coefficient()/denominator.leading_coefficient()
    a, d = numerator.monic(), denominator.monic()
    require(bits(unit) == 816 and (unit*a) % field == (target*d) % field,
            "full sparse-root identity failed")
    for name, parent, degree, line in (("numerator", a, 1024, 8), ("denominator", d, 256, 1)):
        if side not in ("both", name):
            continue
        require(parent.degree() == degree and parent.is_irreducible(), "incorrect dyadic place")
        packed = sum(bits(c) << (10*i) for i, c in enumerate(parent))
        if show_places:
            print(f"degree {degree} monic place {packed:#x}")
        if backend:
            result = subprocess.run([backend, "-2" if second else "-1", "128"],
                                    text=True, capture_output=True, check=True,
                                    input=f"{degree} {absolute_parent(parent)} {packed}\n")
            rows = result.stdout.splitlines()
            require(rows and rows[0] == f"line {degree} {line} 1025 1", "incorrect splitting pencil")
            print(f"Degree {degree}: 1,025 finite source points and one compact point, "
                  f"all of exact degree {degree//2}.", flush=True)
            if second:
                require(len(rows) == 1027, "missing second-round pencils")
                indices = []
                for row in rows[1:]:
                    label, parent_degree, index, source, compact = row.split()
                    require((label, parent_degree, source, compact)
                            == ("line", str(degree//2), "1025", "1"), "incorrect child degree or count")
                    indices.append(int(index))
                digest = hashlib.sha256(b"".join(i.to_bytes(2, "little") for i in indices)).hexdigest()
                require(min(indices) == 1 and (max(indices), digest) == SECOND_ROUND[degree],
                        "incorrect second-round lines")
                print(f"All 1,026 child pencils yield 1,052,676 terms of exact degree {degree//4} "
                      "before collecting repetitions.", flush=True)
            else:
                require(len(rows) == 2 and rows[1].split()[0] == "matrix"
                        and len(rows[1].split()) == 5, "missing projectivity")
    print("Verified the whole Seroussi root as a scalar times the quotient of two dyadic places.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path)
    parser.add_argument("--show-places", action="store_true")
    parser.add_argument("--second", action="store_true", help="replay both rounds with the native backend")
    parser.add_argument("--side", choices=("both", "numerator", "denominator"), default="both",
                        help="select the place to export or descend")
    args = parser.parse_args()
    if args.second and not args.backend:
        parser.error("--second requires --backend")
    check(args.backend.resolve() if args.backend else None, args.show_places, args.second, args.side)
