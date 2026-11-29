"""Check the four primary order components of the height-two anchor and Seroussi quartic.

Build and run from the repository root:

    c++ -O3 -std=c++17 scripts/check_1229_height_two_anchor_order.cpp -lntl -o /tmp/anchor-order
    python scripts/check_1229_height_two_anchor_order.py /tmp/anchor-order

The public quartic receipt is checked directly. Use
--quartic-receipt to check the same format from another run.
The proof of the normalized matrix determinant is in the separate scalar certificate.
"""

import argparse
import gzip
import hashlib
import json
import subprocess
from itertools import combinations
from math import gcd
from pathlib import Path

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, bits, quadratic_constants, scalar
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


FINGERPRINTS = {
    "W0": "21307bf7adac1fbf84a2f87e3e3bf0fa7c6ffb77a6827c27ba56b52b22af5c05",
    "quartic": "011e61e18907ed41622b08081462a617d2c5449b0e97811230a5bf2e5763281a",
}
PROJECTIVE_WEIGHTS = {"W0": [617, 593, 603], "quartic": [615, 629, 589]}


def require(claim, explanation):
    if not claim:
        raise ArithmeticError(explanation)


def translate(mask):
    value = 0
    for bit in reversed(range(mask.bit_length())):
        value = (value << 1) ^ value ^ ((mask >> bit) & 1)
    return value


def complementary_polynomial(model, coefficients):
    base = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var="z")
    ring = fq_default_poly_ctx(base)
    scalars = [scalar(i, base) for i in range(1024)]
    packed = int(model["relative_modulus_packed_hex"], 16)
    modulus = ring([scalars[(packed >> (10 * i)) & 1023] for i in range(N + 1)])
    root = binary_polynomial(int(model["sparse_root_hex"]["seroussi"], 16), ring) % modulus
    require(1 + sum((root.pow_mod(i, modulus) for i in (2, 6, 15, N)), ring.zero()) == 0,
            "incorrect sparse root")
    quartic = ring([scalars[i] for i in coefficients])
    quotient, remainder = divmod(root.pow_mod(1 << 643, modulus), quartic)
    require(quartic.is_irreducible() and remainder.is_zero() and quotient.degree() == 1224
            and not (quotient % quartic).is_zero(), "incorrect Seroussi quartic multiplicity")
    return sum(bits(c) << (10 * i) for i, c in enumerate(quotient))


def quartic_quotient_set(field, anchor, quartic, exponent):
    """Check all relative signed Frobenius orbits for the fifteen generators."""
    powers = (1, 5, 7, 15, 19, 21, 31, 33, 45, 89, 93, 95, 117, 217)
    tags = [pow(k, 2 * N, GROUP) for k in powers]
    require(all(gcd(tag, GROUP) == 1 for tag in tags), "nonprimitive anchor power")
    require(all(gcd(a - b, GROUP) == 1 for a, b in combinations(tags, 2)),
            "anchor powers share a signed orbit at an order prime")
    quartic_tag = pow(exponent, 2 * N, COFACTOR)
    require(all(gcd(tag - quartic_tag, COFACTOR) == 1 for tag in tags),
            "cofactor collision with the quartic")
    for prime in PRIMES:
        w = anchor.pow_mod(GROUP // prime, field)
        v = quartic.pow_mod(GROUP // prime, field)
        seeds = [w.pow_mod(k, field) for k in powers]
        forbidden = seeds + [seed.xgcd(field)[1] % field for seed in seeds]
        conjugate = v
        for _ in range(N):
            require(conjugate not in forbidden, "known-prime collision with the quartic")
            conjugate = conjugate * conjugate % field
        require(conjugate == v and v != 1, "incorrect projected quartic orbit")
    size = 1 + (1 + len(powers)) * 2 * N
    require(size == min(PRIMES) == 36871, "incorrect size")
    print(f"The maximum primitive-quotient set containing the quartic has {size:,} elements.")


def signed_orbits(field, root, anchor, quartic, bridge, exponent=None):
    alpha = 10 << 643
    elements = [anchor, quartic, root.pow_mod(alpha, field) * quartic.xgcd(field)[1] % field]
    for p in PRIMES:
        power = GROUP // p
        values = [z.pow_mod(power, field) for z in elements]
        forbidden = values + [v.xgcd(field)[1] % field for v in values]
        initial = root.pow_mod(power, field)
        require(initial != 1 and all(v != 1 for v in values), "missing known prime")
        conjugate = initial
        for _ in range(N):
            require(conjugate not in forbidden, "failed signed prime-index test")
            conjugate = conjugate * conjugate % field
        require(conjugate == initial, "incomplete Frobenius orbit")
        projected_quartic = values[1]
        forbidden_anchor = (values[0], values[0].xgcd(field)[1] % field)
        for _ in range(N):
            require(projected_quartic not in forbidden_anchor, "anchor-quartic prime-index test")
            projected_quartic = projected_quartic * projected_quartic % field
        require(projected_quartic == values[1], "incomplete quartic orbit")

    p = PRIMES[2]
    root_records = json.loads((DATA / "degree-1229-three-prime-logarithms.json").read_text())
    rlog = root_records["roots"]["seroussi"]["component_logs"][2]
    wlog, vlog = [rec["prime_residues"][2] for rec in bridge["elements"][:2]]
    logs = [wlog, vlog, (alpha * rlog - vlog) % p]
    base = polynomial(2).pow_mod(GROUP // p, field)
    for value, logarithm in zip([root, *elements], [rlog, *logs], strict=True):
        require(value.pow_mod(GROUP // p, field) == base.pow_mod(logarithm, field),
                "wrong comparison logarithm")
    labels = {pow(z + sign * rlog * pow(2, j, p), N, p)
              for z in logs for j in range(N) for sign in (-1, 1)}
    require(0 not in labels and len(labels) == 6 * N, "projected orbits collide")
    print(f"All {6 * N} signed Frobenius orbits pass all four known primes and are distinct.")
    labels.update(pow(wlog + sign * vlog * pow(2, j, p), N, p)
                  for j in range(N) for sign in (-1, 1))
    require(0 not in labels and len(labels) == 8 * N, "anchor-quartic orbits collide")

    signed = {(sign << j) % COFACTOR for sign in (-1, 1) for j in range(N)}
    exceptions = {1 << 644, 1 << 646}
    require(len(signed) == 2 * N and exceptions <= signed, "incorrect signed powers")
    residue = 1
    for t in signed - exceptions:
        residue = residue * (pow(alpha - t, 2 * N, COFACTOR) - 1) % COFACTOR
    require(gcd(residue, COFACTOR) == 1, "additional shared exceptional shift")
    if exponent is not None:
        power = pow(exponent, 2 * N, COFACTOR)
        residue = power - 1
        for t in signed:
            residue = residue * (pow(alpha - t, 2 * N, COFACTOR) - power) % COFACTOR
        require(gcd(residue, COFACTOR) == 1, "the anchor shares an exceptional shift")
        print("Both cross-family cofactor gcds equal one.")
        require(all(gcd(1 + t * exponent, COFACTOR) == 1 for t in signed),
                "nonprimitive anchor-quartic product")
        print(f"All {2 * N} signed anchor-quartic products have exact group index one.")
        quartic_quotient_set(field, anchor, quartic, exponent)


def check(backend, quartic_receipt=None, show_powers=False):
    require(GROUP == KNOWN * COFACTOR and gcd(KNOWN, COFACTOR) == 1, "coprime split")
    rank = json.loads((DATA / "degree-1229-height-two-cofactor-rank.json").read_text())
    determinant = int(rank["unscaled_determinant"])
    require(rank["model"] == [6, 246] and rank["dimension"] == 524800
            and int(rank["modulus"]) == COFACTOR and gcd(determinant, COFACTOR) == 1
            and determinant * int(rank["diagonal_product"]) % COFACTOR == int(rank["scaled_determinant"]),
            "inconsistent rank receipt")
    with gzip.open(DATA / "degree-1229-height-two-models.json.gz", "rt") as stream:
        archive = json.load(stream)
    model, = [r for r in archive["models"] if (r["u"], r["v"]) == (6, 246)]
    constants, ring = quadratic_constants()
    theta = scalar(archive["constant_generator_in_quadratic_extension"], constants)
    poles = ring.gen() ** 2 + ring.gen() + binary_polynomial(246, ring)(theta)
    pole = scalar(0xc2efe, constants)
    require(poles(pole) == 0 and bits(pole ** 1024) == 0xc2eff, "pole conjugates")
    ordinary, = [r for r in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
                 if r["q"] == 1024]
    row, = [r for r in json.loads((DATA / "degree-1229-height-two-sparse-pencils.json").read_text())
            if (r["u"], r["v"], r["root"], r["j"]) == (6, 246, "seroussi", 643)]
    bridge = json.loads((DATA / "degree-1229-height-two-gauss-bridge.json").read_text())
    masks = {r["name"]: int(r["power_basis_hex"], 16)
             for r in bridge["elements"] if r["name"] in FINGERPRINTS}
    field_mask = int(ordinary["modulus_hex"], 16)
    field = polynomial(field_mask)
    root_mask = int(ordinary["sparse_root_hex"]["seroussi"], 16)
    args = [int(model["binary_modulus_hex"], 16), field_mask,
            int(model["constant_generator_hex"], 16), int(model["certified_generator_hex"], 16),
            masks["W0"], masks["quartic"], *row["p"], *PRIMES,
            complementary_polynomial(model, row["p"]), int(model["sparse_root_hex"]["seroussi"], 16),
            root_mask]
    exponent = None
    if quartic_receipt is not None:
        receipt = json.loads(quartic_receipt.read_text())
        exponent = int(receipt["cofactor_exponent_to_anchor"])
        require(int(receipt["modulus"]) == COFACTOR and 0 <= exponent < COFACTOR and
                int(receipt["gcd"]) == gcd(exponent, COFACTOR), "incorrect quartic receipt")
        args.extend((exponent, COFACTOR))
    run = subprocess.run([backend.resolve()], input=" ".join(map(str, args)), text=True,
                         stdout=subprocess.PIPE, check=True)
    lines = iter(run.stdout.splitlines())
    for name in FINGERPRINTS:
        rows = [next(lines).split() for _ in range(5)]
        require([r[0] for r in rows] == ["minimal"] + ["power"] * 4, "unexpected output")
        minimal, *powers = [int(value) for _, value in rows]
        element = polynomial(masks[name])
        require(element != 1 and minimal.bit_length() == N + 1 and
                polynomial(minimal).compose_mod(element, field) == 0, "minimal polynomial")
        expected = [mask_of(element.pow_mod(GROUP // p, field)) for p in PRIMES]
        require(powers == expected and all(power > 1 for power in powers), "index powers")
        packed = b"".join(value.to_bytes((N + 8) // 8, "little") for value in (minimal, *powers))
        require(hashlib.sha256(packed).hexdigest() == FINGERPRINTS[name], "residue fingerprint")
        reverse = int(f"{minimal:b}"[::-1], 2)
        weights = [x.bit_count() for x in (minimal, translate(minimal), translate(reverse))]
        require(weights == PROJECTIVE_WEIGHTS[name], "projective image weights")
        print(f"{name} has projective weights {weights} and four prime-index weights "
              f"{[value.bit_count() for value in powers]}")
        if show_powers:
            print(f"  minimal {minimal:#x}")
            for p, value in zip(PRIMES, powers, strict=True):
                print(f"  index {p} {value:#x}")
    if quartic_receipt is not None:
        require(next(lines) == "cofactor verified", "missing cofactor projection")
        require(gcd(exponent, COFACTOR) == 1, "nonprimitive quartic")
        print("Original-field quartic cofactor power verified. Both full-group indices are one.")
    require(next(lines, None) is None, "extra output")
    signed_orbits(field, polynomial(root_mask), polynomial(masks["W0"]), polynomial(masks["quartic"]),
                  bridge, exponent)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    archived = DATA / "degree-1229-height-two-quartic-cofactor.json"
    parser.add_argument("--quartic-receipt", type=Path, default=archived)
    parser.add_argument("--show-powers", action="store_true")
    options = parser.parse_args()
    check(options.backend, options.quartic_receipt, options.show_powers)
