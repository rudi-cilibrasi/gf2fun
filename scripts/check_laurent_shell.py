"""Ball arithmetic for a Laurent multiplier on the binary Krawtchouk shells."""
from math import comb

from flint import arb, ctx


def check_identity(d, k):
    """Test the two-variable coefficient identity with a finite Laurent multiplier."""
    coeff = {-3: 2, -1: -5, 0: 7, 1: 3, 2: -4}
    def amplitude(i):
        # Expand (1-u)^i (1+u)^(d-i) before extracting the coefficient.
        return sum((-1)**j*comb(i, j)*comb(d-i, h)*coeff.get(k-j-h, 0)
                   for j in range(i+1) for h in range(d-i+1))

    weights = [amplitude(i)**2 for i in range(d+1)]
    for z in range(d+1):
        direct = sum(comb(d, i)*w*(1-z)**i*(1+z)**(d-i) for i, w in enumerate(weights))
        table = {(0, 0): 1}
        for _ in range(d):
            expanded = {}
            for (a, b), v in table.items():
                for i, j, c in ((0, 0, 1), (1, 0, z), (0, 1, z), (1, 1, 1)):
                    key = (a+i, b+j)
                    expanded[key] = expanded.get(key, 0)+v*c
            table = expanded
        value = sum(c*coeff.get(k-a, 0)*coeff.get(k-b, 0) for (a, b), c in table.items())
        assert direct == (1 << d)*value
    print(f'Walsh polynomial checked exactly in dimension {d} at index {k}.')


def verify():
    ctx.prec = 96
    r, eps = arb('0.02894'), arb('1e-9')
    coeff = list(map(arb, ('1.428854e-5', '-2.927688e-8', '1.092265e-10', '-4.518881e-13')))
    kappa = r+eps+sum(4*j*c for j, c in enumerate(coeff, 1))
    R2 = r/(1-r)
    b, delta = arb('0.1880054'), arb('0.42087345')
    a, h, m, l = map(arb, ('0.030782', '-0.06452', '0.00417', '-0.000296'))
    assert a*(1-abs(h)-m-abs(l)) > arb('0.028')
    assert a*(1+abs(h)+m+abs(l)) < arb('0.034')
    assert a*(2*abs(h)+4*m+6*abs(l)) < arb('0.005')
    # Squared chord control and the gap between arithmetic and geometric means.
    assert (arb.pi()*arb('0.005'))**2/2 + 2*arb('0.034')**2 < arb('0.0025')
    assert arb('0.028')**2/arb('0.068') > arb('0.0025')*(arb('0.5')+arb('2.068')**2/8)
    logarithm = arb(2).log()
    base = (1+R2).log()
    top = arb(0)
    parts = 100000
    for i in range(parts):
        x = arb(2*i+1-parts, 1)/parts
        y = 2*x*x-1
        z = 2*x*y-x
        rho = a*(1+h*x+m*y+l*z)
        v = rho*rho
        q = v/R2
        # Drop eps * (Re(u/R)-1), which is negative on this contour.
        phase = sum(c*(q**j-q**(-j))*t
                    for j, (c, t) in enumerate(zip(coeff, (x, y, z, 2*y*y-1)), 1))
        diagonal = (1+2*v*x+v*v).sqrt()+2*rho
        value = (diagonal.log()-base-kappa*q.log()+2*phase)/logarithm
        assert value < b, (i, value)
        top = top.max(value.upper())
    g = arb('0.5')+(r*(1-r)).sqrt()
    entropy = -(g*g.log()+(1-g)*(1-g).log())/logarithm
    radius = arb('0.5')-g*delta
    rate = 1-(2-entropy)*delta
    assert (1+b)*delta < arb('0.5')
    assert radius < arb('0.219009') and rate > arb('0.544329')
    print(f'{parts} intervals, diagonal upper bound {top}')
    print(f'Distance {radius}, count exponent {rate}')


if __name__ == '__main__':
    for size, index in [(6, 1), (8, 3), (11, 5)]:
        check_identity(size, index)
    verify()
