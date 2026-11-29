"""Check degree-24 quaternary norm quotients for 26 degree-1229 pentanomials.

Build with c++ -std=c++17 -O3 -march=native -fopenmp scripts/check_1229_hermitian_relations.cpp -lntl -o /tmp/hermitian.
Run with uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_hermitian_relations.py /tmp/hermitian.
"""

import argparse
import json
import subprocess
from pathlib import Path

from check_1229_frobenius_curves import ELLIPTIC_TAPS
from check_1229_frobenius_models import TABLE
from check_1229_pencil_products import read_roots
from check_1229_power_images import SOURCE, TARGET
from check_1229_quaternary_models import MODELS, verify
from check_factor_base import modulus, polynomial
from period_coordinate import CANDIDATES, DEGREE, mask_of
from prepare_1229_single_log import prepare


def binary_coordinates(ambient, generator, elements):
    """Express fixed elements of the quadratic extension in the generator's power basis."""
    echelon = {}
    power = polynomial(1)
    for i in range(DEGREE):
        value, coefficients = mask_of(power), 1 << i
        while value:
            pivot = value.bit_length() - 1
            if pivot not in echelon:
                echelon[pivot] = value, coefficients
                break
            old, combination = echelon[pivot]
            value ^= old
            coefficients ^= combination
        if not value:
            raise ArithmeticError("the binary power basis is dependent")
        power = power * generator % ambient
    coordinates = []
    for element in elements:
        value, coefficients = mask_of(element), 0
        while value:
            old, combination = echelon[value.bit_length() - 1]
            value ^= old
            coefficients ^= combination
        result = polynomial(coefficients)
        if result.compose_mod(generator, ambient) != element:
            raise ArithmeticError("binary coordinate reconstruction failed")
        coordinates.append(result)
    return coordinates


def inputs():
    model, = (r for r in json.loads(MODELS.read_text()) if r["id"] == 21149)
    binary, = (r for r in json.loads(TABLE.read_text()) if r["q"] == 1024)
    ambient, generator = verify(model, binary)
    x = polynomial(2)
    omega = polynomial(int(model["constant_generator_hex"], 16))
    trace = x.pow_mod(1 << DEGREE, ambient) + x
    real = (x + omega * trace) % ambient
    a, b = binary_coordinates(ambient, generator, [real, trace])
    field, pencil = read_roots()
    if mask_of(field) != int(binary["modulus_hex"], 16):
        raise ArithmeticError("the pencil and power basis use different fields")
    roots = list(pencil.values())
    for taps in [*CANDIDATES.values(), SOURCE, TARGET, ELLIPTIC_TAPS, (29, 58, 400), (256, 461, 922)]:
        sparse, target_field, _, r = prepare(taps)
        if field != target_field or sparse != modulus(DEGREE, taps):
            raise ArithmeticError("the sparse transfer used the wrong field or taps")
        roots.append(r)
    if len(roots) != 26 or len({mask_of(r) for r in roots}) != 26:
        raise ArithmeticError("incorrect sparse target list")

    # The packed coefficients use 0, 1, omega, omega+1 and start with the constant.
    def norm_of(packed):
        value = polynomial(0)
        for i in reversed(range(25)):
            c = packed >> (2*i) & 3
            value = (value*x + (c & 1) + (c >> 1)*omega) % ambient
        return value * value.pow_mod(1 << DEGREE, ambient) % ambient

    numerator = norm_of(0x10bb011fcde6a)
    denominator = norm_of(0x14f339834df13)
    control = numerator * denominator.xgcd(ambient)[1] % ambient
    if not denominator or control * denominator % ambient != numerator:
        raise ArithmeticError("the planted norm quotient is invalid")
    control, = binary_coordinates(ambient, generator, [control])
    return [mask_of(v) for v in (field, a, b)], [mask_of(r) for r in roots], mask_of(control)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    args = parser.parse_args()
    header, roots, control = inputs()
    data = "\n".join(map(str, [*header, len(roots), DEGREE, *roots, control]))
    subprocess.run([args.backend.resolve()], input=data, text=True, check=True)
    print(f"Checked all {len(roots)*DEGREE} conjugates at heights 23 and 24.")
    print("The planted height-24 quotient has kernel dimension 21 and principal-minor rank 230.")


if __name__ == "__main__":
    main()
