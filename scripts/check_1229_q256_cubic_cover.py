"""Replay the cubic-cover relations on every half-field degree-32 input. Requires python-flint."""

import gzip
import json
from collections import Counter
from itertools import combinations
from math import gcd, prod

from check_1229_cubic_constant_descent import field_context, map_polynomials
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of

Q = 256
X = polynomial(2)
H0, H1 = map_polynomials(X)
ACTUAL = {
    ("seroussi", 1273): (0xD12660031BC3BCC7, 0x115F16B23, 0x193DB),
    ("seroussi", 4491): (0xCC51EB005447FBF4, 0x141DA5B41, 0x178D1),
    ("product", 9403): (0x301224E39F8ABBDC, 0x1F6B3E38D, 0x112A5),
}


def half_field_inputs():
    """Disjoint rational fibres, including the seven inputs with smaller image degree."""
    for degree in (1, 2, 4, 8, 16):
        for mask in range(1 << degree, 2 << degree):
            label = polynomial(mask)
            if label.factor()[1] != [(label, 1)]:
                continue
            fibre = polynomial(1)
            for j in reversed(range(degree)):
                fibre = fibre*H0+int(label[j])*H1**(degree-j)
            factors = fibre.factor()[1]
            for target, power in factors:
                if target.degree() == 32:
                    if power != 1:
                        raise ArithmeticError('multiple degree-32 fibre factor')
                    yield target, label, fibre, sorted(p.degree() for p, _ in factors if p != target)


def binary_norm(poly, ring):
    """Coefficient norm of a polynomial over the embedded field of 256 elements."""
    conjugate, result = poly, ring.one()
    for _ in range(8):
        result *= conjugate
        conjugate = ring([c.frobenius() for c in conjugate])
    if conjugate != poly or any(not (c.is_zero() or c.is_one()) for c in result):
        raise ArithmeticError('polynomial outside the required coefficient field')
    return polynomial(sum(int(c.is_one()) << i for i,c in enumerate(result)))


def cubic_row(target, witness=None):
    field, ring = field_context(32, mask_of(target))
    t, z = ring.gen(), field.gen()
    pairs = list(combinations(range(4),2))
    if witness is None:
        beta = z**4+z**3+1+1/z+1/z**2
        if beta.frobenius(16) != beta or beta.frobenius(8) == beta:
            raise ArithmeticError('incorrect image degree')
        u = (t+z)*(t+z.frobenius(16))*(t+beta)
        bar = ring([v.frobenius(8) for v in u])
        if u.gcd(bar) != ring.one():
            raise ArithmeticError('common cubic root')
        minors = [u[i]*bar[j]+bar[i]*u[j] for j,i in pairs]
    else:
        minors = [field([(v>>j)&1 for j in range(32)]) for v in witness]
        if (len(minors) != 6 or all(c.is_zero() for c in minors)
                or any(c.frobenius(8) != c for c in minors)
                or not (minors[0]*minors[5]+minors[1]*minors[4]+minors[2]*minors[3]).is_zero()):
            raise ArithmeticError('invalid rational cubic pencil')

    # Divide the alternating determinant in A,B by A+B term by term.
    coeffs = [[field.zero() for _ in range(3)] for _ in range(3)]
    for (j,i), c in zip(pairs,minors,strict=True):
        for s in range(i-j):
            coeffs[i-1-s][j+s] += c
    a,b = map_polynomials(t)
    compact = sum((ring([coeffs[i][j]])*a**i*b**(2-i)*t**j
                   for i in range(3) for j in range(3)), ring.zero())
    quartic = prod((t+z.frobenius(8*j) for j in range(4)), start=ring.one())
    residual, remainder = divmod(compact,quartic)
    if remainder or residual.degree() > 10:
        raise ArithmeticError('the indicated quartic does not divide the compact side')
    return binary_norm(residual.monic(),ring), coeffs, ring


def source_norm(coeffs, ring):
    # After eight conjugate factors the bidegrees are at most (16,16).
    # This encoding takes the norm before substituting A=T^256, B=T.
    packed = [ring.base_field().zero()] * 37
    for i in range(3):
        for j in range(3):
            packed[17*i+j] = coeffs[i][j]
    norm = binary_norm(ring(packed), ring)
    return polynomial(sum(int(c) << (Q*(j//17)+j%17) for j,c in enumerate(norm)))


def supported(degree):
    return 16 % degree == 0 or 24 % degree == 0


def verify_cubic_identity(target, residual, coeffs, ring, modulus):
    source = source_norm(coeffs,ring)
    if (target*residual).pow_mod(Q,modulus) != X.pow_mod(4*Q*8,modulus)*source % modulus:
        raise ArithmeticError('cubic identity failed in the degree-1229 field')
    remaining = source
    for bits in (16,24):
        if remaining.degree() == 0:
            break
        common = remaining.gcd(X.pow_mod(1 << bits,remaining)+X)
        while common.degree() > 0:
            remaining //= common
            common = remaining.gcd(common)
    if remaining.degree() != 0:
        raise ArithmeticError('source has an unsupported irreducible factor')
    return source


def check_chains(known, fibres, modulus):
    rows = json.loads((DATA/'degree-1229-q256-cubic-cover-chains.json').read_text())
    kind_counts = Counter()
    for kind, encoded, *coordinates in rows:
        mask = int(encoded,16)
        target = polynomial(mask)
        if mask in known or target.degree() != 32 or target.factor()[1] != [(target,1)]:
            raise ArithmeticError('invalid new input in elimination chain')
        if kind == 'fibre' and not coordinates:
            label, compact = fibres[mask]
            if compact.pow_mod(Q,modulus) != X.pow_mod(2*Q*label.degree(),modulus)*label % modulus:
                raise ArithmeticError('chain fibre identity failed')
        elif kind == 'cubic':
            residual, coeffs, ring = cubic_row(target,[int(v,16) for v in coordinates])
            verify_cubic_identity(target,residual,coeffs,ring,modulus)
            compact = target*residual
        else:
            raise ArithmeticError('unknown witness type')
        factors = compact.factor()[1]
        for poly, _ in factors:
            if poly != target and not supported(poly.degree()) and mask_of(poly) not in known:
                raise ArithmeticError('unsolved dependency in elimination chain')
        exponent = next(e for poly,e in factors if poly == target)
        if gcd(Q*exponent,2**1229-1) != 1:
            raise ArithmeticError('nonunit target coefficient')
        known.add(mask)
        kind_counts[kind] += 1
    if kind_counts != {'cubic':21,'fibre':28}:
        raise ArithmeticError('wrong elimination chain sizes')
    return known


def check_source(index, row, point_mask, target_mask, image_mask):
    """Check the image of the recorded occurrence using projective coordinates."""
    parent_mask, weight, anchor_mask = row[:3]
    parent = polynomial(int(parent_mask,16))
    image, point = polynomial(int(anchor_mask,16)), polynomial(point_mask)
    gamma, beta = X.pow_mod(1 << 56,parent), H0*H1.xgcd(parent)[1] % parent
    gamma_bar, image_bar = (v.pow_mod(1 << 32,parent) for v in (gamma,image))
    image_q = image.pow_mod(Q,parent)
    w = (point+gamma)*(beta+gamma_bar)*(image_q+image) % parent
    v = (point+gamma_bar)*(beta+gamma)*(image_q+image_bar) % parent
    top, bottom = (w*image_bar+v*image) % parent, w+v
    target = polynomial(target_mask)
    if (weight != 1 or not (top or bottom)
            or (top*bottom.pow_mod(Q,parent)+bottom*top.pow_mod(Q,parent)) % parent
            or target.compose_mod(point,parent)
            or polynomial(image_mask).compose_mod(H0*H1.xgcd(target)[1] % target,target)):
        raise ArithmeticError(f'missing source occurrence in row {index}')


def main():
    model, = (row for row in json.loads((DATA/'degree-1229-frobenius-models.json').read_text())
              if row['q'] == Q)
    modulus = polynomial(int(model['modulus_hex'],16))
    if (H0.compose_mod(X.pow_mod(Q,modulus),modulus)
            +X*H1.compose_mod(X.pow_mod(Q,modulus),modulus)) % modulus:
        raise ArithmeticError('wrong degree-1229 model')
    with gzip.open(DATA/'degree-1229-q256-numerator-descent.json.gz','rt') as stream:
        rows = json.load(stream)
    for (name,index),(point,target,label) in ACTUAL.items():
        check_source(index,rows[name][index],point,target,label)
    actual_targets = {item[1] for item in ACTUAL.values()}
    seen, solved, fibres = set(), set(), {}
    shapes = Counter()
    direct, small = set(), 0
    for target,label,fibre,old_shape in half_field_inputs():
        mask = mask_of(target)
        if mask in seen:
            raise ArithmeticError('target repeated across fibres')
        seen.add(mask)
        fibres[mask] = (label,fibre)
        if all(16%d == 0 for d in old_shape):
            if fibre.pow_mod(Q,modulus) != X.pow_mod(2*Q*label.degree(),modulus)*label % modulus:
                raise ArithmeticError('direct fibre identity failed')
            direct.add(mask)
        if label.degree() != 16:
            small += 1
            if mask not in direct:
                raise ArithmeticError('the smaller-image fibre reduction failed')
            continue
        residual, coeffs, ring = cubic_row(target)
        if not all(supported(p.degree()) for p,_ in residual.factor()[1]):
            continue
        source = verify_cubic_identity(target,residual,coeffs,ring,modulus)
        if mask in actual_targets:
            factors = source.factor()[1]
            if not all(supported(p.degree()) for p,_ in factors):
                raise ArithmeticError('unsupported actual source factor')
            print(f'{mask:#x}: {len(factors)} distinct source factors, '
                  f'residual degrees {[p.degree() for p,_ in residual.factor()[1]]}',flush=True)
        solved.add(mask)
        shapes[tuple(old_shape)] += 1
    expected = {(16,48):31, (16,16,32):29, (64,):21, (32,32):11, (16,16,16,16):3}
    if (len(seen), small, len(direct), len(solved), len(direct | solved)) != (2080,7,90,95,182):
        raise ArithmeticError('wrong full census')
    if shapes != expected or actual_targets-solved:
        raise ArithmeticError('wrong overlap or actual input')
    print('2,080 targets checked. All 95 cubic reductions and seven smaller-image identities passed.')
    print('The cubic and direct fibre reductions together cover 182 targets.')
    closure = check_chains(direct|solved,fibres,modulus)
    if len(closure & seen) != 219 or len(closure - seen) != 12:
        raise ArithmeticError('incorrect chained coverage')
    print('The 49 chained identities certify 219 trapped masks and 12 auxiliary masks.')
    with gzip.open(DATA/'degree-1229-q256-numerator-traps.json.gz','rt') as stream:
        memberships = json.load(stream)
    for name, expected_counts in [('product',(272,16,16,26,32)),('seroussi',(296,20,19,33,39))]:
        surviving = {int(mask,16) for mask,weight,_ in memberships[name] if weight}
        counts = (len(surviving),len(surviving & solved),len(surviving & (solved-direct)),
                  len(surviving & (direct|solved)),len(surviving & closure))
        if counts != expected_counts or any(item[1] not in surviving for (branch,_),item in ACTUAL.items()
                                           if branch == name):
            raise ArithmeticError(f'{name}: incorrect full-numerator intersection')
        print(f'{name}: {counts[1]} surviving inputs have a cubic reduction, '
              f'{counts[2]} outside the direct fibres; {counts[4]} covered with the chains.')

    return closure, seen


if __name__ == '__main__':
    main()
