"""Verify translated elliptic projectivities for the 19 degree-48 Seroussi factors."""
import argparse
import json
from collections import Counter
from pathlib import Path

from check_1229_cubic_constant_descent import actual_targets, coefficient_norm, field_context, map_polynomials
from check_1229_elliptic_constant_cover import elliptic_form
from check_factor_base import DATA, polynomial


def add(p, h, modulus):
    """Add points of y²+y=x³ over the quadratic polynomial quotient."""
    if p is None:
        return h
    if h is None:
        return p
    x,y = p
    a,b = h
    if x == a:
        if y != b:
            return None
        slope = (x*x)%modulus
    else:
        slope = ((y+b)*(x+a).inverse_mod(modulus))%modulus
    xx = (slope*slope+x+a)%modulus
    return xx,(y+1+slope*(x+xx))%modulus


def check(path):
    model, = (v for v in json.loads((DATA/'degree-1229-frobenius-models.json').read_text())
              if v['q'] == 256)
    modulus = polynomial(int(model['modulus_hex'],16))
    actual, _ = actual_targets(modulus,polynomial(int(model['sparse_root_hex']['seroussi'],16)))
    solved = {int(r['target'],16) for r in json.loads((DATA/'degree-1229-cubic-constant-covers.json').read_text())
              if 'frobenius_index' in r}
    solved.add(0x11CCADF5E544B)
    eligible = {h for h in actual if h.bit_length()==49}-solved
    rows = json.loads(path.read_text())
    if len(eligible)!=19 or len(rows)!=19 or {int(r['target'],16) for r in rows}!=eligible:
        raise ArithmeticError('wrong set of degree-48 inputs')

    field, ring = field_context(24,0x100001B)
    t = ring.gen()
    h0,h1 = map_polynomials(t)
    correction = polynomial(2).pow_mod(2*3*24*256,modulus)
    def bits(v):
        return sum(int(c)<<j for j,c in enumerate(v.to_list()))
    def value(v):
        if not isinstance(v,int) or not 0<=v<1<<24:
            raise ValueError('invalid base field coefficient')
        return field([(v>>j)&1 for j in range(24)])
    omega = min((a for a,_ in (t**2+t+1).roots()),key=bits)
    s = ring.one(),ring([omega])
    census = Counter()
    without_quadratic = set()
    witnesses = [(r,True) for r in rows]
    for primary in rows:
        for other in primary.get('alternatives',[]):
            if other['target']!=primary['target'] or other['matrix']==primary['matrix']:
                raise ArithmeticError('invalid alternative pencil')
            witnesses.append((other,False))
    for row,primary in witnesses:
        mask = int(row['target'],16)
        binary = polynomial(mask)
        factors = ring([int(c) for c in binary]).factor()[1]
        Q = min((f for f,e in factors),key=lambda f:(bits(f[0]),bits(f[1])))
        if Q.degree()!=2 or coefficient_norm(Q,24)!=binary:
            raise ArithmeticError('incorrect quadratic orbit')
        x = ring([value(row['twist_x'])])
        y = t/Q[1]+value(row['twist_y_constant'])
        if (y*y+y+x**3)%Q or y.pow_mod(1<<24,Q)!=y+1:
            raise ArithmeticError('incorrect trace-zero curve point')
        H = None
        if row['translation'] is not None:
            hx,hy = (ring([value(v)]) for v in row['translation'])
            if hy*hy+hy!=hx**3:
                raise ArithmeticError('incorrect rational curve point')
            H = hx,hy
        P = add((x,y),H,Q)
        shifted = add(P,s,Q)
        if P is None or shifted is None:
            raise ArithmeticError('point at infinity in the incidence')
        a,b,c,d = map(value,row['matrix'])
        if a*d==b*c:
            raise ArithmeticError('singular projectivity')
        def image(w):
            return ((a*w+b)*(c*w+d).inverse_mod(Q))%Q
        if (image(t.pow_mod(1<<40,Q))!=shifted[1] or
                image((h0*h1.inverse_mod(Q))%Q)!=P[1].pow_mod(256,Q)):
            raise ArithmeticError('wrong translated elliptic incidence')
        first,den = a*t+b,c*t+d
        source = elliptic_form(first**256,first,den**256,den,omega)
        compact = elliptic_form(a.frobenius(8)*t+b.frobenius(8),a*h0+b*h1,
                                c.frobenius(8)*t+d.frobenius(8),c*h0+d*h1,omega)
        residual,rem = divmod(compact,Q)
        if rem or residual%Q==0 or residual.degree()!=19:
            raise ArithmeticError('the target must be a simple compact factor')
        shape = sorted(f.degree() for f,e in residual.factor()[1] for _ in range(e))
        if shape!=row['residual'] or max(shape)>3 or (t.pow_mod(1<<24,source)+t)%source:
            raise ArithmeticError('incorrect residual or nonsplit source')
        if coefficient_norm(compact,24).pow_mod(256,modulus)!=correction*coefficient_norm(source,24)%modulus:
            raise ArithmeticError('full field norm identity failed')
        if primary:
            census[max(shape)]+=1
        elif 2 in shape:
            raise ArithmeticError('the alternative retains a quadratic factor')
        if 2 not in shape:
            without_quadratic.add(mask)
    print(f'Verified {len(witnesses)} translated elliptic incidences and field identities for all 19 inputs. '
          f'Maximum residual degrees and counts {dict(sorted(census.items()))}. '
          f'{len(without_quadratic)} inputs have a row with no other quadratic.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path,nargs='?',default=DATA/'degree-1229-translated-elliptic-pencils.json')
    check(parser.parse_args().certificate)
