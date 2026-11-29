"""Verify same-degree circle replacements for the ten degree-16 half-field inputs."""
import json

from check_1229_cubic_constant_descent import coefficient_norm, field_context, map_polynomials
from check_factor_base import DATA, polynomial
from check_1229_q256_fibre_counts import count_pairs


# In the field with modulus 0x1002d, a root and the center of its norm circle.
CIRCLES = ((374, 14313), (424, 27532), (598, 9586), (2794, 7659), (2935, 9280),
           (3165, 9306), (3751, 10204), (4405, 4304), (4481, 7223), (6450, 6310))


def main():
    field, ring = field_context(16, 0x1002D)
    t = ring.gen()
    h0, h1 = map_polynomials(t)
    model, = (v for v in json.loads((DATA/'degree-1229-frobenius-models.json').read_text())
              if v['q'] == 256)
    modulus = polynomial(int(model['modulus_hex'], 16))
    correction = polynomial(2).pow_mod(2*256*16, modulus)
    bad = {}
    target_polys = set()
    for point, _ in CIRCLES:
        z = field([(point >> i) & 1 for i in range(16)])
        r = z**4 + z**3 + 1 + 1/z + 1/z**2
        if z.frobenius(8) == z or r.frobenius(8) != r:
            raise ArithmeticError("incorrect half-field input")
        for i in range(16):
            v = z.frobenius(i)
            code = sum(int(b) << j for j, b in enumerate(v.to_list()))
            if code in bad:
                raise ArithmeticError("repeated conjugate")
            bad[code] = v
        target_polys.add(tuple(int(v) for v in coefficient_norm(t+z,16)))
    _, all_exceptional = count_pairs(16, 0x1002D)
    if len(bad) != all_exceptional or len(target_polys) != 10:
        raise ArithmeticError("incomplete targets")
    for point, center in CIRCLES:
        z = bad[point]
        c = field([(center >> i) & 1 for i in range(16)])
        d = c**257 + (z+c)**257
        if z == c or d.frobenius(8) != d:
            raise ArithmeticError("degenerate circle")
        source = t**257 + c*t**256 + c.frobenius(8)*t + d
        compact = (t+c.frobenius(8))*h0 + (c*t+d)*h1
        for f in (source, compact):
            if (t.pow_mod(1 << 16, f)+t) % f:
                raise ArithmeticError("polynomial does not split with distinct roots")
        if ([k for k, v in bad.items() if source(v) == 0] != [point]
                or any(compact(v) == 0 for v in bad.values())):
            raise ArithmeticError("exceptional occurrence is not unique")
        if coefficient_norm(compact,16).pow_mod(256,modulus) != correction*coefficient_norm(source,16)%modulus:
            raise ArithmeticError("incorrect unprojected identity")
    print("All ten degree-16 targets have verified same-degree replacements by split norm circles.")


if __name__ == '__main__':
    main()
