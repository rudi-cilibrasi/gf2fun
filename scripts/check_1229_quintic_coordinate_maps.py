"""Check the two rational-map obstructions for all 31 quaternary quintic models.

Build the same-named C++ file with NTL, C++17 and optionally OpenMP.
The optional --catalogue argument takes the compiled check_1229_height_three_census.cpp.
"""

import argparse
import json
import subprocess
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / "data" / "degree-1229-quintic-coordinate-maps.json"
DEGREE = 34
SIZE = DEGREE + 1


def field16():
    exp = []
    x = 1
    for _ in range(15):
        exp.append(x)
        x <<= 1
        if x >= 16:
            x ^= 0x13
    if x != 1 or len(set(exp)) != 15:
        raise ArithmeticError("nonprimitive binary field modulus")
    log = {x: i for i, x in enumerate(exp)}
    times = [[exp[(log[a] + log[b]) % 15] if a and b else 0 for b in range(16)] for a in range(16)]
    return times, (0, 1, exp[5], exp[5] ^ 1)


def coefficient_rank(rows, times):
    matrix = [row.copy() for row in rows]
    rank = 0
    for j in range(SIZE):
        pivot = next((i for i in range(rank, SIZE) if matrix[i][j]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        inverse = times[matrix[rank][j]].index(1)
        p = [times[inverse][c] for c in matrix[rank]]
        for i in range(rank + 1, SIZE):
            scalar = matrix[i][j]
            if scalar:
                matrix[i] = [x ^ times[scalar][y] for x, y in zip(matrix[i], p)]
        rank += 1
    return rank


def curve_points(rows, times):
    # Hasse derivatives of the dehomogenized monomials in the chart of each point.
    points = range(17)
    powers = []
    for point in range(16):
        v = [1]
        for _ in range(DEGREE):
            v.append(times[v[-1]][point])
        powers.append(v)

    def derivatives(point, order):
        if point == 16:
            return [int(i == DEGREE - order) for i in range(SIZE)]
        return [powers[point][i-order] if i >= order and i & order == order else 0 for i in range(SIZE)]

    def dot(a, b):
        v = 0
        for x, y in zip(a, b):
            v ^= times[x][y]
        return v

    smooth = 0
    multiplicities = []
    for x in points:
        coefficients = [[dot(derivatives(x, i), r) for r in rows] for i in range(SIZE)]
        for y in points:
            if dot(coefficients[0], derivatives(y, 0)):
                continue
            if dot(coefficients[1], derivatives(y, 0)) or dot(coefficients[0], derivatives(y, 1)):
                smooth += 1
                continue
            for m in range(2, 2*DEGREE + 1):
                if any(dot(coefficients[i], derivatives(y, m-i))
                       for i in range(max(0, m-DEGREE), min(DEGREE, m) + 1)):
                    multiplicities.append(m)
                    break
            else:
                raise ArithmeticError("identically zero projective curve")
    return smooth, sorted(multiplicities)


def check_norm_quotients(backend, models):
    from check_1229_frobenius_models import power_basis_expression
    from check_1229_hermitian_relations import binary_coordinates
    from check_1229_q256_quintic_models import model_field
    from check_factor_base import modulus, polynomial
    from period_coordinate import CANDIDATES, DEGREE as n, coordinate, mask_of

    candidates = [modulus(n, taps) for taps in CANDIDATES.values()]
    expressions = [power_basis_expression(mask_of(coordinate(f)), 2, mask_of(f)) for f in candidates]
    for a, b in models:
        ambient, omega = model_field(a, b)
        x = polynomial(2)
        trace = x + x.pow_mod(1 << n, ambient)
        real = (x + omega*trace) % ambient

        def norm(packed):
            value = polynomial(0)
            for k in reversed(range(25)):
                c = (packed >> (2*k)) & 3
                value = (value*x + (c & 1) + (c >> 1)*omega) % ambient
            return value * value.pow_mod(1 << n, ambient) % ambient

        numerator = norm(0x10bb011fcde6a)
        denominator = norm(0x14f339834df13)
        control = numerator * denominator.xgcd(ambient)[1] % ambient
        if not denominator or control*denominator % ambient != numerator:
            raise ArithmeticError("incorrect planted norm quotient")
        leading, real_coord, control_coord = binary_coordinates(
            ambient, trace, [trace.pow_mod(n, ambient), real, control])
        field = leading + polynomial(1 << n)
        period = coordinate(field)
        roots = [expression.compose_mod(period, field) for expression in expressions]
        if any(f.compose_mod(r, field) != 0 for f, r in zip(candidates, roots)):
            raise ArithmeticError("incorrect pentanomial root in trace basis")
        values = [mask_of(v) for v in (field, real_coord, x)]
        values.extend([len(roots), n, *(mask_of(r) for r in roots), mask_of(control_coord)])
        subprocess.run([backend.resolve()], input="\n".join(map(str, values)), text=True, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--catalogue", type=Path)
    parser.add_argument("--norm-backend", type=Path,
                        help="also test the two pentanomials in the two ranked models with check_1229_hermitian_relations.cpp")
    args = parser.parse_args()
    data = json.loads(DATA.read_text())
    models = {(a, b): r for a, b, r in data["models_A_B_quaternary_rank"]}
    exceptional = {(a, b): (r, s, sorted(m)) for a, b, r, s, m in
                   data["exceptional_A_B_coefficient_rank_smooth_F16_multiplicities"]}
    if len(models) != 31 or len(exceptional) != 5:
        raise ValueError("incorrect model or exceptional-curve counts")
    if args.catalogue:
        out = subprocess.check_output([args.catalogue.resolve(), "--q256-quintic"], text=True)
        pairs = [tuple(map(int, line.split())) for line in out.splitlines()[1:]]
        if len(pairs) != 31 or set(pairs) != set(models):
            raise ArithmeticError("incomplete height-five model catalogue")
    source = "".join(f"{a} {b}\n" for a, b in models)
    result = subprocess.check_output([args.backend.resolve()], input=source, text=True)
    seen = set()
    times, embed = field16()
    for line in result.splitlines():
        sa, sb, raw_rank, *coeffs = line.split()
        key = int(sa), int(sb)
        if key in seen or int(raw_rank) != 2*models[key]:
            raise ArithmeticError(f"incorrect or repeated evaluation rank at {key}")
        seen.add(key)
        if key not in exceptional:
            if coeffs or models[key] != SIZE**2:
                raise ArithmeticError("unexpected curve relation")
            continue
        if len(coeffs) != 1 or len(coeffs[0]) != SIZE**2 or models[key] != SIZE**2 - 1:
            raise ArithmeticError("incorrect exceptional curve kernel")
        coeff = [embed[int(x)] for x in coeffs[0]]
        rows = [coeff[i:i+SIZE] for i in range(0, len(coeff), SIZE)]
        rank = coefficient_rank(rows, times)
        smooth, multiplicities = curve_points(rows, times)
        if (rank, smooth, multiplicities) != exceptional[key] or rank <= 2:
            raise ArithmeticError(f"incorrect Hermitian rank or rational points at {key}")
        if smooth <= 17 <= smooth + sum(multiplicities):
            raise ArithmeticError(f"rational normalization still possible at {key}")
    if seen != set(models):
        raise ArithmeticError("incomplete rank output")
    print("Verified both rational-map directions through degree 34 for all 31 quintic models.")
    if args.norm_backend:
        check_norm_quotients(args.norm_backend, [(2935, 320), (1730, 1028)])
        print("Verified all 4,916 pentanomial root and model pairs for norm quotients through degree 24.")


if __name__ == "__main__":
    main()
