"""Check the two rotated shells with python-flint real and complex balls."""
from fractions import Fraction
from math import comb
from itertools import product

from flint import acb, arb, ctx


def entropy(x):
    return -(x*x.log()+(1-x)*(1-x).log())/arb(2).log()


def exponent(z, r, c, weight):
    sine_squared = 1-c*c
    lam = (z.conjugate()**2-c*c)/sine_squared
    disc = (1-2*r)**2+4*r*(1-r)*lam
    assert disc.real > 0
    t = 2*r/(1-2*r+disc.sqrt())
    b = lam*t*t
    a = 2*t
    assert (a+b*a.conjugate()+2*b).real > 2*abs(b)
    return weight*(((1-2*r)*abs(1+c*z).log()+r*sine_squared.log()
                    +abs(1+a+b).log()-2*r*abs(t).log())/arb(2).log()-entropy(r))


def bounds():
    ctx.prec = 80
    params = [(arb('0.02896'), arb('-0.02764'), arb('0.71543')),
              (arb('0.02885'), arb('0.06958'), arb('0.28457'))]
    intervals = 25000
    maximum = arb(0)
    for j in range(intervals):
        # Midpoint 2j+1, radius 1. Conjugation covers the other semicircle.
        angle = arb(2*j+1, 1)*arb.pi()/(2*intervals)
        z = acb(angle.cos(), angle.sin())
        value = sum(exponent(z, *row) for row in params)
        assert value < arb('0.187724')
        maximum = maximum.max(value.upper())
    g = sum(w*((1+c*(1-2*r))/2+((1-c*c)*r*(1-r)).sqrt()) for r, c, w in params)
    delta = arb('0.420972')
    assert (1+arb('0.187724'))*delta < arb('0.5')
    radius = arb('0.5')-g*delta
    rate = 1-(2-entropy(g))*delta
    assert radius < arb('0.219019') and rate > arb('0.54429')
    print(f'{intervals} intervals, upper bound {maximum}')
    print(f'Limiting distance {radius}, count exponent {rate}')


def direct(n, k):
    # Orthogonal columns (3,4)/5 and (4,-3)/5, scaled by five.
    table = ((3, 4), (4, -3))
    scale = 25**n*comb(n, k)
    words = list(product((0, 1), repeat=n))
    source = [a for a in words if sum(a) == k]
    mass = [0]*(n+1)
    for x in words:
        amp = 0
        for a in source:
            term = 1
            for i, j in zip(x, a):
                term *= table[i][j]
            amp += term
        mass[sum(x)] += amp**2
    assert sum(mass) == scale
    c, s = Fraction(-7, 25), Fraction(24, 25)
    mean = sum((n-2*j)*v for j, v in enumerate(mass))
    assert mean == scale*c*(n-2*k)
    for z in range(n+1):
        lhs = sum(v*(1-z)**j*(1+z)**(n-j) for j, v in enumerate(mass))
        rhs = sum(comb(k, j)*comb(n-k, j)*(s*z)**(2*j)*(1-c*z)**(k-j)
                  *(1+c*z)**(n-k-j) for j in range(min(k, n-k)+1))
        assert lhs == scale*rhs
    print(f'Checked the generating polynomial for {n=}, {k=}.')


if __name__ == '__main__':
    for size, shell in [(5, 0), (6, 2), (7, 3), (8, 5)]:
        direct(size, shell)
    bounds()
