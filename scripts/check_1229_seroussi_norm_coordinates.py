"""Verify the two whole-root norm coordinates and their primary order components.

Run from the repository root with python-flint. Coordinate masks are binary
polynomials in the certified generator g. Small logarithms use the primitive
height-two anchor W0 as their base.
"""
import gzip
import json

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import CERTIFICATE, binary_polynomial, bits, scalar
from check_1229_height_two_dyadic_root import rational_pair
from check_1229_height_two_place_halves import require, unpack
from check_1229_weight99_fractions import norm_map
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA, polynomial


RECEIPT = DATA / "degree-1229-seroussi-two-norm-coordinates.json"


def check():
    rec = json.loads(RECEIPT.read_text())
    models = json.loads(gzip.decompress(CERTIFICATE.read_bytes()))["models"]
    model, = [r for r in models if [r["u"], r["v"]] == rec["model"] == [6, 246]]
    require((rec["source"], rec["frobenius"], rec["coefficient"]) == ("seroussi", 20, 311)
            and set(rec["norms"]) == {"A","D"} and list(PRIMES[:2]) == rec["small_primes"],
            "incorrect candidate or prime metadata")
    base = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var="z")
    ring = fq_default_poly_ctx(base)
    scalars = [scalar(i, base) for i in range(1024)]
    field = unpack(int(model["relative_modulus_packed_hex"], 16), ring, scalars)
    g = binary_polynomial(int(model["certified_generator_hex"], 16), ring) % field
    root = binary_polynomial(int(model["sparse_root_hex"]["seroussi"], 16), ring) % field
    require(sum((root.pow_mod(i, field) for i in (2, 6, 15, N)), ring.one()).is_zero(),
            "incorrect sparse root")

    def evaluate_in_relative(mask):
        return binary_polynomial(mask, ring).compose_mod(g, field)

    ordinary, = [m for m in json.loads((DATA/"degree-1229-frobenius-models.json").read_text())
                 if m["q"] == 1024]
    binary_mask = int(ordinary["modulus_hex"], 16)
    modulus = polynomial(binary_mask)
    root_mask = int(ordinary["sparse_root_hex"]["seroussi"], 16)
    require(evaluate_in_relative(binary_mask).is_zero() and evaluate_in_relative(root_mask) == root,
            "incorrect generator embedding or root orientation")

    target = root.pow_mod(1 << 20, field)
    a, d = rational_pair(field, target, scalars[311])
    require(bits(a.leading_coefficient()/d.leading_coefficient()) == 816 and a == target*d % field,
            "incorrect relative quotient")
    norm = norm_map(ring, field)
    bridge = json.loads((DATA/"degree-1229-height-two-gauss-bridge.json").read_text())
    anchor, = [row for row in bridge["elements"] if row["name"] == "W0"]
    anchor_mask = int(anchor["power_basis_hex"], 16)
    require(evaluate_in_relative(anchor_mask) == norm(ring.gen())**2 % field,
            "incorrect norm anchor")
    w0 = polynomial(anchor_mask)
    values = {}
    for name, poly, degree in (("A", a.monic(), 1024), ("D", d.monic(), 256)):
        record = rec["norms"][name]
        mask = int(record["g_coordinate"], 16)
        require(poly.degree() == record["relative_degree"] == degree and poly.is_irreducible()
                and mask.bit_length() <= N and norm(poly) == evaluate_in_relative(mask),
                f"incorrect {name} norm coordinate or irreducible prime")
        values[name] = value = polynomial(mask)
        require(len(record["log_W0_small"]) == len(rec["small_primes"]), "missing small component")
        for i, p in enumerate(PRIMES):
            projection = value.pow_mod(GROUP//p, modulus)
            require(not projection.is_one(), f"missing known primary component at {p}")
            if i < len(rec["small_primes"]):
                e = record["log_W0_small"][i]
                require(0 <= e < p and w0.pow_mod((GROUP//p)*e, modulus) == projection,
                        f"invalid {name} logarithm modulo {p}")
        print(f"w({name}) passed all four prime-index tests; log_W0 modulo "
              f"{rec['small_primes']} = {record['log_W0_small']}.", flush=True)
    require(values["A"] == values["D"]*polynomial(root_mask).pow_mod(10 << 20, modulus) % modulus,
            "incorrect original binary field quotient")
    print("Verified w(A)/w(D) = r^(10*2^20) in the certified binary generator field.")


if __name__ == "__main__":
    check()
