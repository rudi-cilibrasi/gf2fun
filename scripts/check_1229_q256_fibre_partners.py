"""Check the degree-48 partner reductions and their signed numerator occurrences."""
import gzip
import json

from check_1229_cubic_constant_covers import polynomials
from check_1229_cubic_constant_descent import coefficient_norm, field_context
from check_1229_q256_cubic_cover import H0, H1, Q, X, cubic_row, main as cubic_coverage, supported, verify_cubic_identity
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def check_pencil(partner, pencil, field, ring, modulus):
    t = ring.gen()
    source,compact,correction = polynomials('line',pencil,field,ring,modulus)
    if (t.pow_mod(1<<24,source)+t) % source:
        raise ArithmeticError('projective source does not split')
    nonlinear = [(h,e) for h,e in compact.factor()[1] if h.degree() != 1]
    if (len(nonlinear) != 1 or nonlinear[0][0].degree() != 2 or nonlinear[0][1] != 1
            or coefficient_norm(nonlinear[0][0],24) != partner):
        raise ArithmeticError('compact pencil does not isolate its degree-48 input')
    if coefficient_norm(compact,24).pow_mod(Q,modulus) != correction*coefficient_norm(source,24) % modulus:
        raise ArithmeticError('pencil identity failed in the degree-1229 field')


def check_partners(modulus):
    field, ring = field_context(24,0x100001B)
    resolved = set()
    for row in json.loads((DATA/'degree-1229-q256-fibre-partners.json').read_text()):
        target, label, partner = [polynomial(int(row[key],16)) for key in ('target','fibre','partner')]
        for h, d in ((target,32),(label,16),(partner,48)):
            if h.degree() != d or h.factor()[1] != [(h,1)]:
                raise ArithmeticError('unexpected reducible input or degree')
        fibre = polynomial(1)
        for j in reversed(range(label.degree())):
            fibre = fibre*H0 + int(label[j])*H1**(label.degree()-j)
        factors = fibre.factor()[1]
        if ((target,1) not in factors or (partner,1) not in factors
                or sorted((h.degree(),e) for h,e in factors) != [(16,1),(32,1),(48,1)]):
            raise ArithmeticError('incorrect fibre factorization')
        if fibre.pow_mod(Q,modulus) != X.pow_mod(2*Q*label.degree(),modulus)*label % modulus:
            raise ArithmeticError('fibre identity failed')
        check_pencil(partner,row['pencil'],field,ring,modulus)
        resolved.add(mask_of(target))
    if len(resolved) != 8:
        raise ArithmeticError('incomplete degree-48 partner table')
    return resolved


def main():
    model, = (v for v in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if v['q']==256)
    modulus = polynomial(int(model['modulus_hex'],16))
    new = check_partners(modulus)
    # A cubic relation reaches a ninth degree-48 pencil, then a shared
    # fibre reaches a second exceptional factor via the first one.
    field, ring = field_context(24,0x100001B)
    partner = polynomial(0x1BDB5481564AB)
    check_pencil(partner,[1,14186886,5224882,2048043],field,ring,modulus)
    first, second = polynomial(0x14D30D471), polynomial(0x18C74A4A3)
    residual, coeffs, cubic_ring = cubic_row(first)
    if [(h,e) for h,e in residual.factor()[1] if not supported(h.degree())] != [(partner,1)]:
        raise ArithmeticError('the cubic residual does not isolate the ninth partner')
    verify_cubic_identity(first,residual,coeffs,cubic_ring,modulus)
    label = polynomial(0x12EC5)
    fibre = polynomial(1)
    for j in reversed(range(label.degree())):
        fibre = fibre*H0 + int(label[j])*H1**(label.degree()-j)
    others = sorted((mask_of(h),e) for h,e in fibre.factor()[1] if not supported(h.degree()))
    if others != [(mask_of(first),1),(mask_of(second),1)]:
        raise ArithmeticError('the common fibre has incorrect degree-32 factors')
    if fibre.pow_mod(Q,modulus) != X.pow_mod(2*Q*label.degree(),modulus)*label % modulus:
        raise ArithmeticError('common-fibre identity failed')
    new.update((mask_of(first),mask_of(second)))
    closure, trapped = cubic_coverage()
    if new & closure or not new <= trapped or len((new|closure)&trapped) != 229:
        raise ArithmeticError('wrong combined degree-32 coverage')
    with gzip.open(DATA/'degree-1229-q256-numerator-traps.json.gz','rt') as stream:
        memberships=json.load(stream)
    for name, count in [('product',36),('seroussi',40)]:
        labels={int(mask,16) for mask,weight,_ in memberships[name] if weight}
        if len(labels & (new|closure)) != count:
            raise ArithmeticError('wrong combined numerator intersection')
    print('Nine degree-48 partners checked. The combined reductions cover 229 trapped inputs, including 36 product and 40 Seroussi labels.')


if __name__ == '__main__':
    main()
