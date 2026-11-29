"""Verify both first-level pencils on the j=23 mixed fraction and its signed product.

Pass the executable built from check_1229_q512_norm_root_descent.cpp with
C++17, -O3, -lntl and -lgmp. --export writes (degree, A, B, exponent) for
the signed nonpole quaternary labels A+omega B, in decimal.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from check_1229_q512_norm_denominators import coefficient_pair, line
from check_1229_quaternary_fibre_logs import NORM, absolute_value, require
from check_1229_weight99_mixed_places import load
from check_degree_1229 import GROUP
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def signed_rows(counts):
    return "".join(line((a, b, e)) for (a, b), e in sorted(counts.items()) if e)


def original_field_check(backend, field, omega, target, counts):
    header = line([mask_of(field), mask_of(omega), mask_of(target)])
    text = subprocess.check_output([backend, "--field-product"], input=header+signed_rows(counts), text=True)
    require(int(text) == sum(e != 0 for e in counts.values()), "missing signed field terms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    backend = args.backend.resolve()
    data = load("weight99-mixed-halving")
    prior = load("weight99-mixed-places")
    row, = [r for r in prior["equations"] if r["j"] == 23]
    model, = [m for m in load("quaternary-models") if m["id"] == 21149]
    field = polynomial(int(model["binary_modulus_hex"], 16))
    omega = polynomial(int(model["constant_generator_hex"], 16))
    anchor = polynomial(2).pow_mod(NORM, field)
    g = polynomial(int(load("quaternary-anchor-bridge")["g_in_quaternary_hex"], 16))
    beta = polynomial(int(load("weight99-circle")["beta_hex"], 16)).compose_mod(g, field)
    combined = Counter()
    for degree, q, side, multiplier in ((640, 1024, "numerator", 1), (576, 512, "denominator", -2)):
        witness = data[side]
        parent = int(row[side]["large"], 16)
        a, b = coefficient_pair(parent)
        matrix = [int(x, 16) for x in witness["matrix"]]
        cmd = [backend, "--q1024"] if q == 1024 else [backend]
        output = subprocess.check_output(cmd, input=line([a,b,*matrix]), text=True)
        counts = Counter()
        signs = Counter()
        for record in output.splitlines():
            sign, multiplicity, u, v = map(int, record.split())
            require(sign in (-1, 1) and multiplicity == 1 and
                    max(u.bit_length(), v.bit_length())-1 == degree//2,
                    "wrong sign, orbit length or quaternary child degree")
            signs[sign] += 1
            counts[u,v] += q//512 if sign == 1 else -q
        residual_degree = 4 if q == 1024 else 3
        require(signs == {1:q+1, -1:residual_degree} and len(counts) == q+1+residual_degree,
                "missing or duplicate large child")
        for pole in ((2,0),(3,0)):
            counts[pole] += q*degree//2
        require(sha256(signed_rows(counts).encode()).hexdigest() == witness["signed_sha256"],
                "signed expansion digest mismatch")
        value = absolute_value(parent, omega, field)
        original_field_check(backend, field, omega, value.pow_mod(NORM*q, field), counts)
        for factor, exponent in counts.items():
            combined[factor] += multiplier*exponent
    require(all(e % 2 == 0 for e in combined.values()), "combined equation is not even")
    combined = {factor:e//2 for factor,e in combined.items() if e}
    pole_x, pole_x1 = combined.pop((2,0)), combined.pop((3,0))
    require(pole_x == pole_x1 == 16384, "incorrect pole powers")
    logs = prior["small_norm_logs"]
    offset = (512*int(row["offset"]) + pole_x*int(logs["0x4"]) + pole_x1*int(logs["0x5"])) % GROUP
    require(offset == int(data["known_log"]) and len(combined) == 1545,
            "incorrect known multiplier or terminal count")
    target = beta.pow_mod(1 << 33, field) * anchor.pow_mod(-offset % GROUP, field) % field
    original_field_check(backend, field, omega, target, combined)
    require(sha256(signed_rows(combined).encode()).hexdigest() == data["signed_terminal_sha256"],
            "combined signed digest mismatch")
    if args.export:
        args.export.write_text("".join(line((max(a.bit_length(), b.bit_length())-1, a, b, e))
                               for (a,b),e in sorted(combined.items())))
    print("Verified both pencil expansions and the original-field signed product for beta^(2^33).")
    print("The terminal has 1,029 distinct degree-320 labels and 516 distinct degree-288 labels.")


if __name__ == "__main__":
    main()
