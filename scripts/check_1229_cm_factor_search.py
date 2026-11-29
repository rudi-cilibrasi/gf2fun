"""Replay Gaussian and Eisenstein elliptic-curve factor searches on the M1229 cofactor.

Use gmpy2 and python-flint. The default checks all stored gcds, both stage-one
points and the explicit known-factor collisions. --replay additionally regenerates
every projective denominator and polynomial comparison product.
"""
import argparse
import json
from math import gcd, isqrt, lcm
from pathlib import Path

from flint import fmpz_mod_poly_ctx
import gmpy2

from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def exponent(branch, bound):
    """Cover the congruence class of split primes and their full small-field powers."""
    cap = (isqrt(1 << 73)+2)**2
    ramified = (1 << 74) if branch == 4 else 3**47
    terms = [ramified*1229*lcm(*range(1,31))]
    p = 2
    while p <= bound:
        if p%branch == 1:
            power = p
            while power*p <= cap:
                power *= p
            terms.append(power)
        p = int(gmpy2.next_prime(p))
    while len(terms) > 1:
        row = [terms[i]*terms[i+1] for i in range(0,len(terms)-1,2)]
        if len(terms)%2:
            row.append(terms[-1])
        terms = row
    return terms[0]


def double(P, branch, n):
    """For y²=x³+A x+B, the affine numerator is x⁴−2A x²−8B x+A²."""
    x,z = P
    xx,zz = x*x%n,z*z%n
    if branch == 4:
        b = 15*zz%n
        return (xx-b)**2%n, 4*z*x*(xx+b)%n
    cube,b = x*xx%n,143*z*zz%n
    return x*(cube-8*b)%n,4*z*(cube+b)%n


def differential_add(P,Q,D,branch,n):
    """Return x(P+Q) from projective x-coordinates, with D representing P-Q."""
    x,z = P
    y,w = Q
    v,t = D
    xw,yz,xy,zw = x*w%n,y*z%n,x*y%n,z*w%n
    numerator = (xy-15*zw)**2 if branch == 4 else xy*xy-4*143*zw*(xw+yz)
    return t*(numerator%n)%n,v*((xw-yz)**2%n)%n


def power(P,k,branch,n):
    require(k >= 1, 'positive scalar required')
    a,b = P,double(P,branch,n)
    for digit in bin(k)[3:]:
        c = differential_add(a,b,P,branch,n)
        if digit == '0':
            a,b = double(a,branch,n),c
        else:
            a,b = c,double(b,branch,n)
    return a


def comparison(modulus, branch, point, length):
    n = gmpy2.mpz(modulus)
    sequence = [point,double(point,branch,n)]
    for _ in range(2,length):
        sequence.append(differential_add(sequence[-1],point,sequence[-2],branch,n))
    prefix = [gmpy2.mpz(1)]
    for _,z in sequence:
        prefix.append(prefix[-1]*z%n)
    z_product = int(prefix[-1])
    require(gcd(z_product,modulus) == 1, 'nonunit projective denominator')
    inv = gmpy2.invert(z_product,n)
    xs = []
    for (x,z),previous in zip(reversed(sequence),reversed(prefix[:-1])):
        xs.append(int(x*inv*previous%n))
        inv = inv*z%n
    xs.reverse()

    ring = fmpz_mod_poly_ctx(modulus)
    def product(roots, gaussian=False):
        polys = [ring([-x,1]) for x in roots]
        while len(polys) > 1:
            parents = [polys[i]*polys[i+1] for i in range(0,len(polys)-1,2)]
            if len(polys)%2:
                parents.append(polys[-1])
            polys = parents
        f = polys[0]
        if gaussian:
            values = f.multipoint_evaluate([(-x)%modulus for x in roots])
        else:
            values = f.derivative().multipoint_evaluate(roots)
        v = gmpy2.mpz(1)
        for x in values:
            v = v*int(x)%n
        return int(v)

    if branch == 4:
        return {'z_product':z_product,'grid':product(xs,True)}
    x_product = gmpy2.mpz(1)
    for x in xs:
        x_product = x_product*x%n
    return {'z_product':z_product,'x_product':int(x_product),'ordinary':product(xs),
            'grid':product([int(gmpy2.powmod(x,3,n)) for x in xs])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',action='store_true')
    parser.add_argument('--branch',choices=['gaussian','eisenstein'])
    args = parser.parse_args()
    data = json.loads((DATA/'degree-1229-cm-factor-search.json').read_text())
    require(COFACTOR%4 == 3 and COFACTOR%3 == 1 and 4**2 == 1+15 and 12**2 == 1+143,
            'wrong cofactor or rational points')
    for name,branch,known in [('gaussian',4,PRIMES[2]),('eisenstein',3,PRIMES[0])]:
        if args.branch and args.branch != name:
            continue
        for kind in ('control','cofactor'):
            row = data[name][kind]
            control = kind == 'control'
            m = COFACTOR*known if control else COFACTOR
            n = gmpy2.mpz(m)
            bound = (31 if branch == 3 and control else 1 << 17)
            width = (1 << (14 if branch == 4 else 7)) if control else (1 << 17)
            require((row['bound'],row['width']) == (bound,width),'incorrect search window')
            E = exponent(branch,bound)
            U = power((gmpy2.mpz(1),gmpy2.mpz(1)),E,branch,n)
            require(tuple(map(int,U)) == tuple(row['point']) and gcd(U[0]*U[1],m) == 1,'incorrect stage-one point')
            products = row['products']
            require(all(0 <= v < m and gcd(v,m) == (known if control and k == 'grid' else 1)
                        for k,v in products.items()),'incorrect comparison gcd')
            require(set(products) == ({'z_product','grid'} if branch == 4 else
                                       {'z_product','x_product','ordinary','grid'}),'incomplete product table')
            if control:
                a,b,r = (3351,15656,256339537) if branch == 4 else (105,11,12301)
                require(gmpy2.is_prime(r) and a*a+b*b+(a*b if branch == 3 else 0) == r
                        and power(U,r,branch,known)[1] == 0,'incorrect planted point order')
                for modulus in (n,gmpy2.mpz(GROUP)):
                    P = U if modulus == n else power((gmpy2.mpz(1),gmpy2.mpz(1)),E,branch,modulus)
                    u,z = power(P,a,branch,modulus)
                    v,w = power(P,b,branch,modulus)
                    A,B = u*w%modulus,v*z%modulus
                    value = A+B if branch == 4 else A*A+A*B+B*B
                    require(gcd(P[1]*z*w,modulus) == 1 and gcd(value,modulus) == known,
                            'explicit elliptic comparison did not recover the known prime')
            if args.replay:
                require(comparison(m,branch,U,width) == products,'elliptic product replay differs')
        print(f'{name.capitalize()} comparison recovered {known:,} on the full Mersenne number and gave gcd one on C.')


if __name__ == '__main__':
    main()
