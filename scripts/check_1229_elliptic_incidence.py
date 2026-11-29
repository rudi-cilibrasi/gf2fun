"""Verify trace-zero elliptic pencils through actual Seroussi degree-48 factors."""
import json
from collections import Counter

from check_1229_cubic_constant_descent import actual_targets, coefficient_norm, field_context, map_polynomials
from check_1229_elliptic_constant_cover import elliptic_form
from check_factor_base import DATA, polynomial


def main():
    model, = (v for v in json.loads((DATA/'degree-1229-frobenius-models.json').read_text())
              if v['q'] == 256)
    modulus = polynomial(int(model['modulus_hex'],16))
    root = polynomial(int(model['sparse_root_hex']['seroussi'],16))
    actual, _ = actual_targets(modulus,root)
    field, ring = field_context(24,0x100001B)
    t = ring.gen()
    h0,h1 = map_polynomials(t)

    def bits(v):
        return sum(int(b) << j for j,b in enumerate(v.to_list()))

    def value(v):
        return field([(v >> j) & 1 for j in range(24)])

    omega = min((a for a,_ in (t**2+t+1).roots()),key=bits)
    # The seven roots already reduced by ordinary or quadratic pencils.
    solved = {int(row['target'],16) for row in json.loads((DATA/'degree-1229-cubic-constant-covers.json').read_text())
              if 'frobenius_index' in row}
    solved.add(0x11CCADF5E544B)
    eligible = {h for h in actual if h.bit_length() == 49} - solved
    if len(eligible) != 19:
        raise ArithmeticError('incorrect number of degree-48 targets')

    rows = json.loads((DATA/'degree-1229-elliptic-incidences.json').read_text())
    correction = polynomial(2).pow_mod(2*3*24*256,modulus)
    incidences = Counter()
    witnessed = set()
    for encoded, x_code, matrix in rows:
        target = int(encoded,16)
        if target not in eligible or actual[target] >= 1229:
            raise ArithmeticError('not one of the eligible Seroussi factors')
        key = target, tuple(matrix)
        if key in witnessed:
            raise ArithmeticError('duplicate pencil')
        witnessed.add(key)
        binary = polynomial(target)
        factors = ring([int(v) for v in binary]).factor()[1]
        quadratic = min((f for f,e in factors),key=lambda f:(bits(f[0]),bits(f[1])))
        if quadratic.degree() != 2 or coefficient_norm(quadratic,24) != binary:
            raise ArithmeticError('incorrect quadratic orbit')

        a,b,c,d = map(value,matrix)
        if a*d == b*c:
            raise ArithmeticError('singular projectivity')
        u,v = t.pow_mod(1 << 40,quadratic), h0*h1.inverse_mod(quadratic)%quadratic
        def image(w):
            return ((a*w+b)*(c*w+d).inverse_mod(quadratic))%quadratic
        out_a, out_b = image(u),image(v)
        x = value(x_code)
        if x==1 or (x**3).trace() != 1:
            raise ArithmeticError('point does not belong to the trace-zero twist')
        # out_b=y^256 recovers y by inverse Frobenius in the quadratic field.
        y = out_b.pow_mod(1 << 40,quadratic)
        slope = (y+omega)*(1/(x+1))
        if (y*y+y+x**3)%quadratic or (y+1+slope**3+slope+out_a)%quadratic:
            raise ArithmeticError('projectivity does not send the inputs to the elliptic images')

        first, first_den = a*t+b,c*t+d
        source = elliptic_form(first**256,first,first_den**256,first_den,omega)
        compact = elliptic_form(a.frobenius(8)*t+b.frobenius(8),a*h0+b*h1,
                                c.frobenius(8)*t+d.frobenius(8),c*h0+d*h1,omega)
        residual, remainder = divmod(compact,quadratic)
        if remainder or residual%quadratic == 0 or residual.degree() != 19:
            raise ArithmeticError('compact side does not contain the requested simple factor')
        if (t.pow_mod(1<<24,source)+t)%source:
            raise ArithmeticError('elliptic source is not completely split in the cubic field')
        if coefficient_norm(compact,24).pow_mod(256,modulus) != correction*coefficient_norm(source,24)%modulus:
            raise ArithmeticError('unprojected norm identity failed')
        incidences[target] += 1
    if sorted(incidences.values()) != [2]*9:
        raise ArithmeticError('incorrect elliptic incidence count')
    print(f'{len(witnessed)} elliptic pencils verified for Seroussi Frobenius indices {sorted(actual[h] for h in incidences)}.')


if __name__ == '__main__':
    main()
