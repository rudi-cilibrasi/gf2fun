"""Verify successive reductions of degree-48 Seroussi factors in the q=256 model."""

import json
from collections import Counter
from math import gcd

from check_1229_cubic_constant_descent import coefficient_norm, field_context, map_polynomials, terminal
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


TABLE = DATA / "degree-1229-cubic-constant-covers.json"
GROUP = (1 << 1229) - 1


def polynomials(family, parameters, field, ring, modulus):
    values = [field([(v >> j) & 1 for j in range(24)]) for v in parameters]
    t = ring.gen()
    h0, h1 = map_polynomials(t)
    h1_norm = polynomial(4).pow_mod(24*256, modulus)
    if family == "line":
        a, b, c, d = values
        if (a*d+b*c).is_zero():
            raise ValueError("singular projectivity")
        source = c*t**257+d*t**256+a*t+b
        compact = (c*t+a)*h0+(d*t+b)*h1
        return source, compact, h1_norm
    if family != "cover":
        raise ValueError("unknown relation type")
    p, a, b, c = values
    if a.is_zero() or b.is_zero():
        raise ValueError("degenerate quadratic cover")
    scale = a/b**2
    if not (scale+scale.frobenius(8)+scale.frobenius(16)).is_zero() or (scale*c).trace():
        raise ArithmeticError("the affine source does not split")
    u, den, d = t+p.frobenius(8), h0+p*h1, c.frobenius(8)+c
    compact = ((a.frobenius(8)+b.frobenius(8)*u)*den**2
               + (a*h1**2+b*h1*den)*u**2+d*(den*u)**2)
    y = t+p
    source = a.frobenius(8)+b.frobenius(8)*y**256+(a+b*y)*y**510+d*y**512
    correction = coefficient_norm(y, 24).pow_mod(2, modulus)*h1_norm**2 % modulus
    return source, compact, correction


def check():
    records = json.loads(TABLE.read_text())
    model = next(row for row in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
                 if row["q"] == 256)
    modulus = polynomial(int(model["modulus_hex"], 16))
    seroussi = polynomial(int(model["sparse_root_hex"]["seroussi"], 16))
    field, ring = field_context(24, 0x100001B)
    conjugate_field, conjugate_ring = field_context(48)
    t = ring.gen()
    solved, actual = set(), {}
    for row in records:
        target = int(row["target"], 16)
        if target.bit_length() != 49 or target in solved:
            raise ValueError("invalid or duplicate degree-48 target")
        if "frobenius_index" in row:
            j = row["frobenius_index"]
            if not 0 <= j < 1229 or j in actual:
                raise ValueError("invalid or duplicate Seroussi index")
            if seroussi.pow_mod(1 << j, modulus) % polynomial(target):
                raise ArithmeticError("target absent from specified Seroussi representative")
            if terminal(target, conjugate_field, conjugate_ring, modulus)[1]:
                raise ArithmeticError("the target already has a split ordinary pencil")
            actual[j] = target
        source, compact, correction = polynomials(row["family"], row["parameters"], field, ring, modulus)
        if source.degree() <= 0 or (t.pow_mod(1 << 24, source)+t) % source:
            raise ArithmeticError("source does not split into distinct cubic-field linear factors")
        terms = Counter()
        for factor, multiplicity in compact.factor()[1]:
            if factor.degree() == 1:
                continue
            if factor.degree() != 2:
                raise ArithmeticError("unexpected nonquadratic compact factor")
            norm = coefficient_norm(factor, 24)
            for f, e in norm.factor()[1]:
                if f.degree() == 48:
                    terms[mask_of(f)] += e*multiplicity
                elif f.degree() != 16:
                    raise ArithmeticError("unexpected binary degree of a relative quadratic")
        if terms.keys() - solved != {target} or gcd(256*terms[target], GROUP) != 1:
            raise ArithmeticError("the relation fails to isolate its target")
        lhs = coefficient_norm(compact, 24).pow_mod(256, modulus)
        if lhs != correction*coefficient_norm(source, 24) % modulus:
            raise ArithmeticError("unprojected field identity failed")
        solved.add(target)
    if set(actual) != {229, 504, 682, 687, 877, 965}:
        raise ArithmeticError("incomplete set of certified Seroussi inputs")
    print(f"Verified {len(records)} field identities for Seroussi indices {sorted(actual)}.")
    return solved


if __name__ == "__main__":
    check()
