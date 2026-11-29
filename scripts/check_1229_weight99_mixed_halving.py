"""Verify both first-level pencils on the j=23 mixed fraction and its signed product.

Pass the executable built from check_1229_q512_norm_root_descent.cpp with
C++17, -O3, -lntl and -lgmp. --export writes (degree, A, B, exponent) for
the signed nonpole quaternary labels A+omega B, in decimal.
"""
import argparse
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
import subprocess

from check_1229_q512_norm_denominators import coefficient_pair, line
from check_1229_quaternary_fibre_logs import NORM, absolute_value, require
from check_1229_weight99_mixed_places import load
from check_degree_1229 import GROUP
from check_factor_base import polynomial
from period_coordinate import mask_of


def signed_rows(counts):
    return "".join(line((a, b, e)) for (a, b), e in sorted(counts.items()) if e)


def original_field_check(backend, field, omega, target, counts):
    header = line([mask_of(field), mask_of(omega), mask_of(target)])
    text = subprocess.check_output([backend, "--field-product"], input=header+signed_rows(counts), text=True)
    require(int(text) == sum(e != 0 for e in counts.values()), "missing signed field terms")


def expand_parent(backend, coefficients, degree, q, matrix):
    a, b = coefficients
    cmd = [backend] if q == 512 else [backend, f"--q{q}"]
    output = subprocess.check_output(cmd, input=line([a,b,*matrix]), text=True)
    counts = Counter()
    signs = Counter()
    for record in output.splitlines():
        sign, multiplicity, u, v = map(int, record.split())
        require(sign in (-1, 1) and multiplicity == 1 and
                max(u.bit_length(), v.bit_length())-1 == degree//2,
                "wrong sign, orbit length or quaternary child degree")
        signs[sign] += 1
        counts[u,v] += max(q//512, 1) if sign == 1 else -q
    residual_degree = {256: 7, 512: 3, 1024: 4}[q]
    require(signs == {1:q+1, -1:residual_degree} and len(counts) == q+1+residual_degree,
            "missing or duplicate large child")
    for pole in ((2,0),(3,0)):
        counts[pole] += max(512, q)*degree//2
    return counts


def replay_parent(backend, parent, degree, q, witness):
    matrix = [int(x, 16) for x in witness["matrix"]]
    counts = expand_parent(backend, coefficient_pair(parent), degree, q, matrix)
    require(sha256(signed_rows(counts).encode()).hexdigest() == witness["signed_sha256"],
            "signed expansion digest mismatch")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--q256", action="store_true", help="use 256-element source lines for both parents")
    args = parser.parse_args()
    backend = args.backend.resolve()
    data = load("weight99-q256-halving" if args.q256 else "weight99-mixed-halving")
    prior = load("weight99-mixed-places")
    row, = [r for r in prior["equations"] if r["j"] == 23]
    model, = [m for m in load("quaternary-models") if m["id"] == 21149]
    field = polynomial(int(model["binary_modulus_hex"], 16))
    omega = polynomial(int(model["constant_generator_hex"], 16))
    anchor = polynomial(2).pow_mod(NORM, field)
    g = polynomial(int(load("quaternary-anchor-bridge")["g_in_quaternary_hex"], 16))
    beta = polynomial(int(load("weight99-circle")["beta_hex"], 16)).compose_mod(g, field)
    combined = Counter()
    # Each parent identity describes W(parent)^q. Use their least common
    # exponent and take the signed ratio before separating the common poles.
    q_num, q_den = (256, 256) if args.q256 else (1024, 512)
    for degree, q, side, multiplier in ((640, q_num, "numerator", 1),
                                         (576, q_den, "denominator", -(q_num//q_den))):
        witness = data[side]
        parent = int(row[side]["large"], 16)
        counts = replay_parent(backend, parent, degree, q, witness)
        value = absolute_value(parent, omega, field)
        original_field_check(backend, field, omega, value.pow_mod(NORM*q, field), counts)
        if args.q256:
            # Put the earlier pencil and the new pencil at W(parent)^512.
            # Removing the poles yields a primitive product within this degree.
            old_q = 1024 if side == "numerator" else 512
            old = replay_parent(backend, parent, degree, old_q, load("weight99-mixed-halving")[side])
            old_scale = old_q//512
            require(all(e % old_scale == 0 for e in old.values()), "old pencil does not divide")
            quotient = Counter({factor:e//old_scale for factor,e in old.items()})
            for factor, e in counts.items():
                quotient[factor] -= 2*e
            require(quotient.pop((2,0)) == quotient.pop((3,0)) == -256*degree, "pole mismatch")
            log_b = 1 + int(prior["small_norm_logs"]["0x5"])
            power = 256*degree*log_b % GROUP
            require(gcd(power,GROUP) == 1, "pencil quotient is not primitive")
            original_field_check(backend, field, omega, anchor.pow_mod(power, field), quotient)
            print(f"Verified a primitive product of {sum(e != 0 for e in quotient.values()):,} degree-{degree//2} norms.")
        for factor, exponent in counts.items():
            combined[factor] += multiplier*exponent
    divisor = 1 if args.q256 else 2
    require(all(e % divisor == 0 for e in combined.values()), "combined exponents do not divide")
    combined = {factor:e//divisor for factor,e in combined.items() if e}
    pole_x, pole_x1 = combined.pop((2,0)), combined.pop((3,0))
    require(pole_x == pole_x1 == 16384, "incorrect pole powers")
    logs = prior["small_norm_logs"]
    q_power = q_num//divisor
    offset = (q_power*int(row["offset"]) + pole_x*int(logs["0x4"]) + pole_x1*int(logs["0x5"])) % GROUP
    require(offset == int(data["known_log"]) and len(combined) == (528 if args.q256 else 1545),
            "incorrect known multiplier or terminal count")
    root_power = (1 << (row["j"]+1))*q_power
    target = beta.pow_mod(root_power, field) * anchor.pow_mod(-offset % GROUP, field) % field
    original_field_check(backend, field, omega, target, combined)
    require(sha256(signed_rows(combined).encode()).hexdigest() == data["signed_terminal_sha256"],
            "combined signed digest mismatch")
    if args.export:
        args.export.write_text("".join(line((max(a.bit_length(), b.bit_length())-1, a, b, e))
                               for (a,b),e in sorted(combined.items())))
    print(f"Verified both pencil expansions and the original-field product for beta^(2^{root_power.bit_length()-1}).")
    degrees = Counter(max(a.bit_length(),b.bit_length())-1 for a,b in combined)
    print(f"The terminal has {degrees[320]:,} distinct degree-320 labels and {degrees[288]:,} distinct degree-288 labels.")


if __name__ == "__main__":
    main()
