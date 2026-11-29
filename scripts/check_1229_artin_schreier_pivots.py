"""Verify 4,005 triangular eliminations of degree-16 labels in the q=256 model."""

import argparse
import gzip
import json
from collections import Counter
from math import gcd

from check_1229_cubic_constant_descent import coefficient_norm, field_context, map_polynomials
from check_degree_1229 import GROUP
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


TABLE = DATA / "degree-1229-artin-schreier-pivots.json.gz"
Q = 256


def check(all_field_identities=False):
    field, ring = field_context(8, 0x11B)
    t = ring.gen()
    h0, h1 = map_polynomials(t)
    values = tuple(field([(i >> j) & 1 for j in range(8)]) for i in range(Q))
    model = next(row for row in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
                 if row["q"] == Q)
    modulus = polynomial(int(model["modulus_hex"], 16))
    x = polynomial(2)
    h1_value = polynomial(4)
    if ((x**6+x**5+x**2+x+1).pow_mod(Q, modulus)
            + x*h1_value.pow_mod(Q, modulus)) % modulus:
        raise ArithmeticError("invalid q=256 field presentation")

    known = set()
    quadratics = {}
    counts = Counter()
    field_checks = set()
    with gzip.open(TABLE, "rt") as source:
        records = json.load(source)
    for target, family, *params in records:
        if family == "line":
            a, b, c, d = [values[i] for i in params]
            if a+d != 1 or a*d+b*c != 1:
                raise ArithmeticError("matrix is outside the order-three conjugacy class")
            compact = (c*t+a)*h0+(d*t+b)*h1
            kind = (family,)
        elif family == "cover":
            pole, cube_root, first, offset = params
            lam, a, d = [values[i] for i in (cube_root, first, offset)]
            if a.is_zero() or lam.is_zero() or lam == 1 or lam**3 != 1 or (a*d/(1+lam)).trace():
                raise ArithmeticError("the quadratic cover does not split")
            if not 0 <= pole <= Q:
                raise ValueError("invalid pole")
            if pole == Q:
                compact = (a*t**2+t+d)*h1**2+lam*(a*h0**2+h1*h0)
            else:
                y = t+values[pole]
                den = h0+values[pole]*h1
                compact = ((a+y)*den**2 + lam*(a*h1**2+h1*den)*y**2
                           + d*(den*y)**2)
            kind = (family, pole == Q, cube_root, not d.is_zero())
        else:
            raise ValueError(f"unexpected relation family {family}")

        unknown = Counter()
        for factor, multiplicity in compact.factor()[1]:
            if factor.degree() in (1, 3):
                continue
            if factor.degree() != 2:
                raise ArithmeticError(f"compact polynomial for {target:x} has a large factor")
            key = tuple(tuple(map(int, v.to_list())) for v in factor.coeffs())
            if key not in quadratics:
                absolute = coefficient_norm(factor, 8)
                if absolute.degree() != 16 or absolute.factor()[1] != [(absolute, 1)]:
                    raise ArithmeticError("degree-two factor has incorrect binary norm")
                quadratics[key] = mask_of(absolute)
            unknown[quadratics[key]] += multiplicity
        if unknown.keys()-known != {target} or gcd(unknown[target], GROUP) != 1:
            raise ArithmeticError(f"invalid elimination pivot {target:x}")
        known.add(target)
        counts[family] += 1

        if all_field_identities or kind not in field_checks:
            if family == "line":
                source = c*t**(Q+1)+d*t**Q+a*t+b
                correction = h1_value.pow_mod(8*Q, modulus)
            else:
                correction = h1_value.pow_mod(16*Q, modulus)
                if pole == Q:
                    source = a*t**(2*Q)+t**Q+lam*(a*t**2+t)+d
                else:
                    source = a+y**Q+lam*(a+y)*y**(2*Q-2)+d*y**(2*Q)
                    correction *= coefficient_norm(y, 8).pow_mod(2, modulus)
            if (t.pow_mod(1 << 24, source) + t) % source:
                raise ArithmeticError("source has a repeated root or a root outside the cubic field")
            lhs = coefficient_norm(compact, 8).pow_mod(Q, modulus)
            rhs = (correction*coefficient_norm(source, 8)) % modulus
            if lhs != rhs:
                raise ArithmeticError("unprojected field identity failed")
            field_checks.add(kind)

    if len(known) != 4005 or counts != {"line": 1074, "cover": 2931}:
        raise ArithmeticError("incomplete triangular certificate")
    print(f"{len(known)} degree-16 labels verified by 1074 ordinary rows and 2931 quadratic covers.")
    return known


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-field-identities", action="store_true",
                        help="also multiply out every source norm in the degree-1229 field")
    args = parser.parse_args()
    from check_1229_involution_pivots import check as check_involutions

    known = check(args.all_field_identities)
    residual = check_involutions(known=known)
    if len(known | residual) != 4080:
        raise ArithmeticError("incomplete degree-16 descent")
    print("All 4080 irreducible binary degree-16 labels have explicit reductions.")
