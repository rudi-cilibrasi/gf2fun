"""Verify numerical logs of prescribed quartic sources in two sparse-root descents.

Pass the executable built from scripts/check_1229_q512_norm_root_descent.cpp
with C++17 and NTL. Each archived matrix is evaluated in the original field.
"""
import argparse
import gzip
import json
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import struct

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_q256_quintic_models import model_field
from check_1229_q512_norm_root_descent import packed, replay_branch, require, unpack
from check_1229_quartic_norm_logs import read_norm_logs
from check_1229_quaternary_fibre_logs import DIGITS, NORM, unpack as polynomial4
from check_1229_weight99_mixed_halving import expand_parent, original_field_check
from check_degree_1229 import GROUP, N
from check_factor_base import DATA, modulus, polynomial


Q = 512


def from_bits(field, mask):
    return field([(mask >> i) & 1 for i in range(mask.bit_length())])


def circle_log(small, omega_mask, row, logs):
    ring = fq_default_poly_ctx(small)
    y = ring.gen()
    omega = from_bits(small, omega_mask)
    require(omega*omega+omega+1 == 0, "invalid constants embedding")
    digits = [small.zero(), small.one(), omega, omega+1]
    h0 = ring([digits[(669 >> (2*j)) & 3] for j in range(5)])
    h1 = y*y+y
    u, b, c = (from_bits(small, v) for v in row["circle"])
    require(c**Q == c and c != b**(Q+1), "singular circle or incorrect field")
    source = y**(Q+1) + b**Q*y**Q + b*y + c
    compact = (y+b)*h0+(b**Q*y+c)*h1
    quartic, remainder = divmod(compact, y+u)
    require(remainder.is_zero(), "invalid compact linear factor")
    quartic = quartic.monic()
    require(quartic.degree() == 4 and quartic.is_irreducible(), "invalid compact quartic")

    def norm_mask(f, conjugate):
        result = ring.one()
        current = f
        for _ in range(9):
            result *= current
            current = ring([v**4 for v in current])
        require(current == f, "wrong field of definition")
        mask = 0
        for j, v in enumerate(result):
            digit = digits.index(v*v if conjugate else v)
            mask |= digit << (2*j)
        return mask

    place = packed(tuple(row["place"]))
    require(norm_mask(quartic, True) == place and polynomial4(place).is_irreducible(),
            "wrong prescribed quaternary place")
    roots = source.roots()
    require(len(roots) == Q+1 and all(e == 1 for _, e in roots), "source is not split simply")

    def log_linear(value, conjugate):
        norm = polynomial4(norm_mask(y+value, conjugate))
        _, factors = norm.factor()
        require(len(factors) == 1, "linear coefficient norm is not a power of one irreducible")
        factor, mult = factors[0]
        key = sum(DIGITS.index(v) << (2*j)
                  for j, v in enumerate(factor))
        return mult*logs[key]

    exponent = (9*(logs[4]+logs[5]) + pow(Q, -1, GROUP)*sum(log_linear(v, False) for v, _ in roots)
                - log_linear(u, True)) % GROUP
    return exponent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    options = parser.parse_args()
    data = json.loads((DATA / "degree-1229-q512-prescribed-quartics.json").read_text())
    with gzip.open(DATA / "degree-1229-q512-norm-root-descent.json.gz", "rt") as stream:
        prior = {r["name"]: r for r in json.load(stream)["records"]}
    binary = fmpz_mod_poly_ctx(2)
    mod = data["constant_modulus"]
    small = fq_default_ctx(modulus=from_bits(binary, mod), var="z")
    field, omega = model_field(669, 20, q=Q)
    anchor = polynomial(2).pow_mod(NORM, field)
    logs = read_norm_logs(9)
    backend = options.backend.resolve()
    with gzip.open(DATA / "degree-1229-quaternary-norm-gauss-residues.bin.gz", "rb") as stream:
        require(struct.unpack("<4sIBB", stream.read(10)) == (b"G4B1", 245974, 11, 13),
                "wrong comparison catalogue")
        catalogue = {int.from_bytes(entry, "little") for entry, in struct.iter_unpack("<11s13x", stream.read())}
        require(len(catalogue) == 245974, "incomplete comparison catalogue")
    numerator_choices = {}
    residual_products = {name: [] for name in prior}
    for row in data["rows"]:
        base = prior[row["target"]]
        pin = tuple(row["place"])
        exponent = circle_log(small, data["omega"], row, logs)
        require(exponent == int(row["log"]) and gcd(exponent, GROUP) == 1,
                "incorrect or imprimitive archived exponent")
        key = packed(pin)
        require(key not in catalogue, "prescribed prime already belongs to the comparison catalogue")
        norm = (polynomial(pin[0])+omega*polynomial(pin[1])).pow_mod(NORM, field)
        require(anchor.pow_mod(exponent, field) == norm, "incorrect full norm logarithm")
        parent, = [unpack((a,b)) for d, m, a, b in base["denominator_factors"] if d == 72 and m == 1]
        counts = expand_parent(backend, parent, 72, Q, row["matrix"])
        require(counts[pin] == 1 and len(counts) == 518, "prescribed source is absent")
        parent_norm = (polynomial(parent[0])+omega*polynomial(parent[1])).pow_mod(NORM, field)
        original_field_check(backend, field, omega, parent_norm.pow_mod(Q, field), counts)
        for pole in [(2, 0), (3, 0)]:
            require(counts.pop(pole) == Q*36, "incorrect pole exponent")
        del counts[pin]
        require(all(packed(place) not in catalogue for place in counts),
                "unexpected additional source or residual with a catalogue logarithm")
        root = polynomial(int(base["root"], 16))
        require(root.pow_mod(1 << N, field) == root and modulus(N, base["taps"]).compose_mod(root, field) == 0,
                "wrong sparse root")
        offset = (int(base["halved_known_log"])-exponent) % GROUP
        target = root.pow_mod(1 << (base["j"]+10), field)*anchor.pow_mod(-offset % GROUP, field) % field
        if base["name"] not in numerator_choices:
            numerator_choices[base["name"]] = [
                replay_branch(backend, unpack(base["numerator"]), matrix)
                for matrix in base["numerator_choices"]
            ]
        for numerator in numerator_choices[base["name"]]:
            product = numerator.copy()
            product.subtract(counts)
            require(Counter(max(a.bit_length(), b.bit_length())-1 for (a,b),e in product.items() if e)
                    == {576:516, 36:515}, "unexpected whole-root support")
            original_field_check(backend, field, omega, target, product)
        residual_products[base["name"]].append((pin, counts, exponent))
        print(f"{base['name']} {key:#x} group index {gcd(exponent,GROUP)} log {exponent}", flush=True)

    for name, choices in residual_products.items():
        for (pin, first, e), (other_pin, second, other_e) in combinations(choices, 2):
            require(({pin} | first.keys()).isdisjoint({other_pin} | second.keys()),
                    "non-disjoint pair of denominator lines")
            require(gcd(other_e-e, GROUP) == 1, "imprimitive quotient of residual products")
        pairs = len(choices)*(len(choices)-1)//2
        print(f"{name}: {len(choices)} primitive prescribed places, {pairs} primitive residual quotients.",
              flush=True)


if __name__ == "__main__":
    main()
