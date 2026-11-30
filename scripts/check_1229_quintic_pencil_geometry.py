"""Check the dual-tangent criterion and all 37,669 Seroussi quintics with python-flint 0.9.

Use --quick to replay the small-field exhaustive control, the global lower bound,
the exact Frobenius obstructions and the 37 archived cubic-pencil identities.
The default also independently determines the tangent and cubic test for every parent.
"""

import argparse
from collections import Counter
import gzip
from itertools import combinations
import json
from math import isqrt

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import binary_polynomial, pack_relative, scalar
from check_factor_base import DATA


CUBICS = DATA / 'degree-1229-quintic-tangent-cubics.json'
PARENTS = DATA / 'degree-1229-seroussi-eleven-quartics.json.gz'
INDICES = (1, 2, 3, 4)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def tangent(p, beta, q):
    """Return the Frobenius obstruction, a line, or a nonlinear tangent."""
    ring = p.context()
    alpha = [ring.gen()]
    images = [beta]
    for _ in range(4):
        alpha.append(alpha[-1].pow_mod(q, p))
        images.append(images[-1].pow_mod(q, p))
    require(p.degree() == 5 and alpha[-1].pow_mod(q, p) == alpha[0]
            and (alpha[1] + alpha[0]).gcd(p).is_one(), 'the input must be an irreducible quintic')
    if beta in alpha:
        require(beta != alpha[0], 'a fixed quintic cannot occur for a quadratic rational map')
        return 'Frobenius'

    def product(*args):
        result = args[0]
        for factor in args[1:]:
            result = result * factor % p
        return result

    # g_i = Z²+s_i Z+p_i. The resultant of g_i and g_j is
    # the norm on the two roots of g_i of the linear difference g_j-g_i.
    sums = [a+b for a, b in zip(alpha, images)]
    products = [product(a, b) for a, b in zip(alpha, images)]

    def resultant(i, j):
        s, t = sums[i]+sums[j], products[i]+products[j]
        return product(t,t) + product(sums[i],s,t) + product(products[i],s,s)

    minors = {}
    for i in INDICES:
        j, k, l = (v for v in INDICES if v != i)
        minors[i] = (product(sums[j]+sums[l], products[k]+products[l]) +
                     product(sums[k]+sums[l], products[j]+products[l]))
    require(any(minors.values()), 'four pair quadratics failed to span')
    cross = {i:resultant(0,i) for i in INDICES}
    require(all(cross.values()), 'unexpected coincident roots')
    pfaffians = [ring.zero() for _ in range(5)]
    for i, j in combinations(INDICES, 2):
        k, l = (v for v in INDICES if v != i and v != j)
        weight = product(minors[i], minors[j], cross[k], cross[l], resultant(i,j))
        quartic = [product(products[i],products[j]),
                   product(sums[i],products[j])+product(sums[j],products[i]),
                   products[i]+products[j]+product(sums[i],sums[j]),
                   sums[i]+sums[j], ring.one()]
        for index, coefficient in enumerate(quartic):
            pfaffians[index] += product(weight, coefficient)
    return 'nonlinear' if any(pfaffians) else 'line'


def cubic_pencil(p, beta):
    """Obtain the only possible cubic pencil from the conic through the five pairs."""
    ring = p.context()
    field = ring.base_field()
    x = ring.gen()
    s, t = x+beta, x*beta % p
    columns = [ring.one(), s, s*s % p + t, t, s*t % p, t*t % p]
    matrix = [[v[i] for v in columns] for i in range(5)]
    pivots = []
    for j in range(6):
        r = len(pivots)
        k = next((i for i in range(r,5) if not matrix[i][j].is_zero()), None)
        if k is None:
            continue
        matrix[k], matrix[r] = matrix[r], matrix[k]
        scale = matrix[r][j].inverse()
        matrix[r] = [c*scale for c in matrix[r]]
        for i in range(5):
            if i != r and not matrix[i][j].is_zero():
                scale = matrix[i][j]
                matrix[i] = [a+scale*b for a,b in zip(matrix[i],matrix[r])]
        pivots.append(j)
    require(len(pivots) == 5, 'incorrect conic rank')
    free, = set(range(6)) - set(pivots)
    v = [field.zero() for _ in range(6)]
    v[free] = field.one()
    for i,j in enumerate(pivots):
        v[j] = matrix[i][free]
    if not (v[0]*v[5]+v[1]*v[4]+v[2]*v[3]).is_zero():
        return None

    pairs = list(combinations(range(4),2))
    pivot = next(i for i,c in enumerate(v) if not c.is_zero())
    a, b = pairs[pivot]

    def entry(i,j):
        return field.zero() if i == j else v[pairs.index(tuple(sorted((i,j))))]

    return ring([entry(i,b)/v[pivot] for i in range(4)]), ring([entry(i,a) for i in range(4)])


def binary_control():
    ring = fq_default_poly_ctx(2, 1, 'z')
    x = ring.gen()
    small = [binary_polynomial(i, ring) for i in range(32)]
    pairs = [(a,b) for a,b in combinations(range(1,32),2) if b < a^b]
    require(len(pairs) == 155, 'incorrect binary Grassmannian')
    hist = Counter()
    for mask in range(33,64,2):
        p = binary_polynomial(mask,ring)
        if not p.is_irreducible():
            continue
        for u in small[1:8]:
            for d in small[1:8]:
                if max(u.degree(),d.degree()) != 2 or not u.gcd(d).is_one():
                    continue
                beta = u*d.inverse_mod(p) % p
                pred = tangent(p,beta,2)
                at_beta = [v.compose_mod(beta,p) for v in small]
                n = sum(((small[a]*at_beta[b]+small[b]*at_beta[a]) % p).is_zero()
                        for a,b in pairs)
                require((n > 0) == (pred == 'nonlinear'), 'binary primal/dual mismatch')
                hist[pred] += 1
    return dict(hist)


def field_and_scalars():
    base = fq_default_ctx(modulus=binary_polynomial(0x409,fmpz_mod_poly_ctx(2)), var='z')
    return fq_default_poly_ctx(base), [scalar(i,base) for i in range(1024)]


def frobenius_traps(ring, constants):
    x = ring.gen()
    h = x*x+x+constants[246]
    trap = int('69763bdf72c05cd5b8402fda265a',16)
    for degree in (5,11):
        a,b = x,ring.one()
        for _ in range(degree):
            a,b = constants[6]*b*b, a*a+a*b+constants[246]*b*b
        fixed = a+x*b
        small = (x.pow_mod(1 << (10*degree),fixed)+x).gcd(fixed)
        factors = [(int(pack_relative(f),16),e) for f,e in small.factor()[1]]
        expected = [(0x639,1)] if degree == 5 else [(0x639,1),(trap,1)]
        require(sorted(factors) == expected, 'incorrect degree-five/eleven periodic points')
        if degree == 11:
            p, = [f for f,_ in small.factor()[1] if f.degree()==11]
            require((x.pow_mod(1 << 30,p)*h+constants[6]) % p == 0, 'wrong Frobenius trap phase')


def verify(quick):
    ring, constants = field_and_scalars()
    x = ring.gen()
    h = x*x+x+constants[246]
    fixed = x*h+constants[6]
    frobenius_traps(ring, constants)
    control = binary_control()
    require(control == {'nonlinear':120, 'Frobenius':24}, 'incorrect binary exhaustive control')
    print('Binary exhaustive control:', control, flush=True)
    models = json.loads(gzip.decompress((DATA/'degree-1229-height-two-models.json.gz').read_bytes()))
    model, = [r for r in models['models'] if (r['u'],r['v']) == (6,246)]
    field_mask = int(model['relative_modulus_packed_hex'],16)
    field = ring([constants[(field_mask >> (10*i)) & 1023] for i in range(1230)])
    hq = h.pow_mod(1024,field)
    require((x*hq+constants[6]) % field == 0 and field.degree() == 1229,
            'incorrect original-field Frobenius model')
    correction = hq.pow_mod(3,field)
    rows = json.loads(gzip.decompress(PARENTS.read_bytes()))['quintics']
    masks = sorted(int(r[0],16) for r in rows)
    require(len(masks) == len(set(masks)) == 37669, 'incorrect parent census')
    recorded = json.loads(CUBICS.read_text())
    expected = {int(m,16):(a,b,c) for m,a,b,c in recorded}
    require(len(recorded)==len(expected)==37 and expected.keys()<=set(masks), 'incorrect cubic receipt')
    counts = Counter()
    selected = [masks[0], *sorted(expected)] if quick else masks
    for m in selected:
        p = ring([constants[(m >> (10*i)) & 1023] for i in range(6)])
        require(int(pack_relative(p),16) == m, 'invalid polynomial mask')
        beta = constants[6]*h.inverse_mod(p) % p
        require(tangent(p,beta,1024) == 'nonlinear', 'unexpected exceptional tangent')
        pencil = cubic_pencil(p,beta)
        require((pencil is not None)==(m in expected), 'unexpected cubic pencil')
        if pencil is None:
            counts[4] += 1
            continue
        a,b = pencil
        require(a.gcd(b).is_one() and max(a.degree(),b.degree())==3, 'invalid reduced cubic pencil')
        compact = sum(((a[i]*b+b[i]*a)*constants[6]**i*h**(3-i) for i in range(4)), ring.zero())
        rest, rem = divmod(compact, p*fixed)
        require(rem.is_zero() and not rest.is_zero() and rest.degree()<=1 and
                tuple(pack_relative(v) for v in (a,b,rest)) == expected[m], 'invalid compact identity')
        source = (a.pow_mod(1024,field)*b+b.pow_mod(1024,field)*a) % field
        require((p*fixed*rest).pow_mod(1024,field) == source*correction % field,
                'cubic pencil product disagrees in the original field')
        counts[3] += 1
    if not quick:
        require(counts == {3:37,4:37632}, 'incorrect minimum pencil degrees')
    q = 1024
    degree_bound = 12*(q**4+q**3+q*q+q+1)-2*(3*q**4+2*q**3+q*q)
    total = (q**5-q)//5
    require(total-degree_bound//5 == 223858847328459 and q+1-2*isqrt(q) == 961,
            'incorrect global count or point bound')
    print(f'Checked {len(selected)} nonlinear tangents and all 37 compact cubic identities. '
          f'At least {total-degree_bound//5:,} of {total:,} irreducible quintics admit pencils.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true')
    verify(parser.parse_args().quick)
