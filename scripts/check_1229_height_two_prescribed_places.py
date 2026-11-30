"""Check every quadratic-constant source pole at the Seroussi dyadic parents.

Build check_1229_height_two_prescribed_places.cpp with C++17 and NTL.
Run with uv run --no-project --with python-flint==0.9.0 python
scripts/check_1229_height_two_prescribed_places.py /path/to/prescribed-places.
"""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, bits, pack_relative, quadratic_constants, scalar
from check_1229_height_two_dyadic_root import rational_pair
from check_1229_height_two_place_halves import absolute_parent, require, unpack
from check_factor_base import DATA


NORM_RECEIPTS = {
    4: (2049, 1025, "ba9e75299d92c5aa00e99f0f7ea3aac4538d4e9cae9a04c9fb2c205d33626d98"),
    256: (1095, 0, "4b2109f2b26dfc0505e6f91f4319be86832d99c34703153a00088776ea6fc4c6"),
    1024: (1038, 0, "458144a5dea57bf5f6056b7998ba89ae261c9203c8388c98995e52d169c0e594"),
}


def circle_points(row, theta_mask):
    """Reconstruct both conjugate versions of the archived 1,025-point circle."""
    k, ring = quadratic_constants()
    theta = scalar(theta_mask, k)
    require(theta**10 + theta**3 + 1 == 0, "invalid constant field inclusion")
    scale = binary_polynomial(row["a"], ring)(theta)
    center = scalar(row["b"], k) / scale
    c = binary_polynomial(row["c"], ring)(theta) / scale
    radius = (center**1025+c)**512
    torus = k.gen()**1023
    require(radius != 0 and torus**1025 == 1 and torus**205 != 1 and torus**25 != 1,
            "incorrect norm circle")
    first, conjugate = set(), set()
    for _ in range(1025):
        point = center**1024 + radius
        first.add(bits(point))
        conjugate.add(bits(point**1024))
        radius *= torus
    require(len(first) == len(conjugate) == 1025, "incorrect circle cardinality")
    return first, conjugate


def check_parent(command, parent, theta_mask, circles):
    degree = parent.degree()
    require(parent.is_monic() and parent.is_irreducible(), "invalid relative parent")
    packed = int(pack_relative(parent), 16)
    inputs = f"{degree} {absolute_parent(parent)} {packed} {theta_mask}\n"
    output = subprocess.run(command, input=inputs, text=True, stdout=subprocess.PIPE, check=True)
    lines = output.stdout.splitlines()
    total = lines.pop().split()
    require(len(total) == 5 and total[:2] == ["total", str(degree)], "invalid totals")
    survivors, zeroes, infinity = map(int, total[2:])
    seen, hits = set(), set()
    for line in lines:
        label, mask, zero = line.split()
        t = int(mask)
        require(label == "pole" and zero in ("0", "1") and 0 <= t < 2**20 and t not in seen,
                "invalid or repeated finite pole")
        seen.add(t)
        if zero == "1":
            hits.add(t)
    require(len(seen) == survivors and len(hits) == zeroes, "pole records disagree with totals")
    digest = hashlib.sha256(b"".join(t.to_bytes(3, "little") for t in sorted(seen))).hexdigest()
    require((survivors, zeroes, digest) == NORM_RECEIPTS[degree], "incorrect finite pole receipt")
    if degree == 4:
        require(hits in circles, "accepted poles differ from the published Seroussi quartic circle")
    require(infinity == -1, "infinity unexpectedly passes the multiplicative norm")
    print(f"Degree {degree}: {survivors:,} finite norm survivors, {zeroes:,} trace-zero poles. "
          f"Infinity fails the norm. "
          f"Norm-survivor SHA-256 {digest}.", flush=True)


def run(command, degrees):
    with gzip.open(DATA / "degree-1229-height-two-models.json.gz", "rt") as stream:
        archive = json.load(stream)
    model, = [m for m in archive["models"] if (m["u"], m["v"]) == (6, 246)]
    theta_mask = archive["constant_generator_in_quadratic_extension"]
    base = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var="z")
    ring = fq_default_poly_ctx(base)
    scalars = [scalar(i, base) for i in range(1024)]
    field = unpack(int(model["relative_modulus_packed_hex"], 16), ring, scalars)
    root = binary_polynomial(int(model["sparse_root_hex"]["seroussi"], 16), ring) % field
    require(sum((root.pow_mod(j, field) for j in (2, 6, 15, 1229)), ring.one()).is_zero(),
            "wrong Seroussi sparse root")
    if 4 in degrees:
        rows = json.loads((DATA / "degree-1229-height-two-sparse-pencils.json").read_text())
        row, = [r for r in rows if (r["u"], r["v"], r["root"], r["j"]) == (6, 246, "seroussi", 643)]
        quartic = ring([scalars[c] for c in row["p"]])
        require(quartic.degree() == 4 and (root.pow_mod(1 << 643, field) % quartic).is_zero(),
                "incorrect quartic in the sparse conjugate")
        check_parent(command, quartic, theta_mask, circle_points(row, theta_mask))
    if degrees != {4}:
        target = root.pow_mod(1 << 20, field)
        numerator, denominator = rational_pair(field, target, scalars[311])
        unit = numerator.leading_coefficient()/denominator.leading_coefficient()
        numerator, denominator = numerator.monic(), denominator.monic()
        require(bits(unit) == 816 and (unit*numerator-target*denominator) % field == 0,
                "incorrect full Seroussi dyadic fraction")
        for degree, parent in ((256, denominator), (1024, numerator)):
            if degree in degrees:
                require(parent.degree() == degree, "incorrect degree of a dyadic place")
                check_parent(command, parent, theta_mask, None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--degree", choices=(4, 256, 1024), type=int, help="select just this parent")
    parser.add_argument("--binary-power", action="store_true",
                        help="also compare every normalized power with ordinary binary exponentiation")
    args = parser.parse_args()
    command = [args.backend.resolve()]
    if args.binary_power:
        command.append("--binary-power")
    run(command, {args.degree} if args.degree else {4, 256, 1024})
