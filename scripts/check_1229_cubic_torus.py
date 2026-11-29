"""Verify the conductor-7 and -9 norm-one cubic torus tests on the Mersenne cofactor.

--replay all rebuilds both stage-one powers and every trace product.
--backend PATH uses the adjacent GMP C++ backend for binary doublings.
Use python-flint 0.9.0 and gmpy2.
"""
import argparse
import json
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
import subprocess

from flint import fmpz, fmpz_mod_poly_ctx
import gmpy2

from check_1229_prime_power_exceptions import balanced_product, maximal_power, prime_interval
from check_degree_1229 import COFACTOR
from check_factor_base import DATA

SMALL = 1 << 73
SMOOTH = 1 << 22
GLOBAL = 100_000
ORDERS = 512
WHEEL = 510510
HALF = 2*WHEEL
GIANTS = 1 << 18
LIMIT = (2*GIANTS-1)*HALF
DOUBLINGS = 1 << 24
TWOS = 655360
THREES = 327680
RECORD = DATA / 'degree-1229-cubic-torus.json'


def require(check, message):
    if not check:
        raise ArithmeticError(message)


def phi(p):
    return p*p+p+1


def exponent():
    # Only 3 and rational primes 1 (mod 3) divide Phi_3(p); 3 occurs at most once.
    full = phi(COFACTOR)
    small = phi(SMALL)
    smooth = 3*balanced_product(maximal_power(l, full if l <= GLOBAL else small)
                                for l in prime_interval(7, SMOOTH) if l % 3 == 1)
    binary = gmpy2.mpz(1)
    for j in range(1, ORDERS+1):
        binary = gmpy2.lcm(binary, (gmpy2.mpz(1) << (6*j))-1)
    return smooth*binary**6


def stage_one(m, a, e):
    ring = fmpz_mod_poly_ctx(m)
    x = ring.gen()
    f = x**3-a*x*x-(a+3)*x-1
    y = x.pow_mod(fmpz(int(e)), f)
    def trace(t):
        return (3*int(t[0])+a*int(t[1])+(a*a+2*a+6)*int(t[2])) % m
    A = trace(y)
    B = (A*A-trace(y.mul_mod(y, f)))*pow(2, -1, m) % m
    require((y.pow_mod(3,f)-A*y.mul_mod(y,f)+B*y-1) % f == 0,
            'the stage-one characteristic polynomial failed')
    return [int(y[i]) for i in range(3)], [A,B]


def step_pair(A, B, n, m):
    ring = fmpz_mod_poly_ctx(m)
    x = ring.gen()
    f = x**3-A*x*x+B*x-1
    p = x.pow_mod(n,f)
    def trace(v):
        return (3*int(v[0])+A*int(v[1])+(A*A-2*B)*int(v[2])) % m
    h = trace(p)
    return h, (h*h-trace(p.mul_mod(p,f)))*pow(2,-1,m) % m


def bilateral(A, B, m, count):
    m,A,B = map(gmpy2.mpz,(m,A,B))
    a,b,c = 3,A,(A*A-2*B) % m
    d,e,f = 3,B,(B*B-2*A) % m
    for _ in range(count):
        yield int((a+d) % m)
        a,b,c = b,c,(A*c-B*b+a) % m
        d,e,f = e,f,(B*f-A*e+d) % m


def differences(m, roots, points):
    ring = fmpz_mod_poly_ctx(m)
    polys = [ring([-t,1]) for t in roots]
    while len(polys) > 1:
        nxt = [polys[i]*polys[i+1] for i in range(0,len(polys)-1,2)]
        if len(polys) % 2:
            nxt.append(polys[-1])
        polys = nxt
    acc = gmpy2.mpz(1)
    for val in polys[0].multipoint_evaluate(list(points)):
        acc = acc*int(val) % m
    return int(acc)


def wheel(A, B, m, half=HALF, count=GIANTS, wheel_mod=WHEEL):
    step = step_pair(A,B,2*half,m)
    roots = (t for i,t in enumerate(bilateral(A,B,m,half+1)) if gcd(i,wheel_mod) == 1)
    return differences(m,roots,bilateral(*step,m,count))


def two_base(A, B, m, U=TWOS, V=THREES):
    # Compare signed traces at 2^i 3^V (1<=i<=U) and 3^j (0<=j<=2V).
    # The central offset permits either sign on the exponent of three.
    m,A,B = map(gmpy2.mpz,(m,A,B))
    x,y = A,B
    z = int((x+y) % m)
    powers = [z]
    axis = gmpy2.mpz(1)
    seed = None
    for j in range(1,2*V+1):
        common = 3-3*x*y
        x,y = (x*x*x+common) % m,(y*y*y+common) % m
        t = int((x+y) % m)
        powers.append(t)
        if j <= V:
            axis = (axis*(t-z)) % m
        if j == V:
            seed = x,y

    def roots():
        a,b = seed
        for _ in range(U):
            a,b = (a*a-2*b) % m,(b*b-2*a) % m
            yield int((a+b) % m)

    return int(axis), differences(int(m),roots(),powers)


def binary(A, B, m, count, backend=None):
    if backend is None:
        m,a,b = map(gmpy2.mpz,(m,A,B))
        initial = a+b
        value = gmpy2.mpz(1)
        for _ in range(count):
            a,b = (a*a-2*b) % m,(b*b-2*a) % m
            value = value*(a+b-initial) % m
        return int(value)
    text = f'{m} {A} {B} {count}\n'
    return int(subprocess.check_output([backend],input=text,text=True))


CROSS = 1 << 17


def cross_units(first, second, m, length=CROSS):
    def samples(pair):
        seq = bilateral(*pair,m,length+1)
        next(seq)
        return seq
    return differences(m,samples(first),samples(second))


def traces_from_coordinates(m, a, y):
    ring = fmpz_mod_poly_ctx(m)
    x = ring.gen()
    f = x**3-a*x*x-(a+3)*x-1
    u = ring(y)
    def trace(poly):
        return (3*int(poly[0])+a*int(poly[1])+(a*a+2*a+6)*int(poly[2])) % m
    A = trace(u)
    square = u.mul_mod(u,f)
    B = (A*A-trace(square))*pow(2,-1,m) % m
    inverse = square-A*u+B
    require(u.mul_mod(inverse,f).is_one(), 'the archived cubic unit has wrong norm')
    return [A,trace(inverse)]


def controls(e, backend):
    p, other = 36871,46703
    m = p*other
    require(phi(p) == prod((3,7,13,19,349,751)) and phi(other) == 2181216913
            and all(fmpz(l).is_prime() for l in (p,other,13,751,phi(other))),
            'incorrect controls from the Mersenne number')
    for a in (-1,0):
        # Modulo p the torus unit has exact order 751 after this projection.
        y,pair = stage_one(m,a,phi(p)//751)
        require([v % p for v in y] != [1,0,0], 'trivial order-751 projection')
        require(step_pair(*pair,751,p) == (3,3), 'incorrect cubic order control')
        roots = {sign*pow(p,k,751) % 751 for sign in (1,-1) for k in range(3)}
        require([(i,j) for i in range(1,4) for j in range(-2,3)
                 if pow(2,i,751)*pow(3,j,751) % 751 in roots] == [(3,2)]
                and 2**3*3**2 == p % 751, 'incorrect Frobenius collision')
        axis,grid = two_base(*pair,m,3,2)
        require(gcd(axis,m) == 1 and gcd(grid,m) == p, 'mixed power grid missed the planted factor')
        # Direct exponentiation checks every factor of this small product.
        def label(n):
            return sum(step_pair(*pair,n,m)) % m
        wanted = prod(label(3**j)-label(2**i*3**2)
                      for i in range(1,4) for j in range(5)) % m
        require(wanted == grid and
                prod(label(3**j)-label(1) for j in range(1,3)) % m == axis, 'incorrect grid sign')
        y,pi = stage_one(m,a,phi(p)//13)
        require([v % p for v in y] != [1,0,0] and 2**2 % 13 == -p*p % 13,
                'incorrect inverse Frobenius collision')
        require(gcd(binary(*pi,m,1,backend),m) == 1 and gcd(binary(*pi,m,2,backend),m) == p,
                'binary test missed its first planted collision')

    # The conductor-9 control has full prime order before and after stage one.
    ell = phi(other)
    require(gcd(int(e % ell),ell) == 1 and other % 9 not in (1,8), 'control removed by stage one')
    y,pi = stage_one(other,0,int(e % ell))
    require(y != [1,0,0] and step_pair(*pi,ell,other) == (3,3), 'incorrect control order')
    j = (ell+HALF)//(2*HALF)
    b = abs(ell-2*HALF*j)
    require(j < GIANTS and 1 <= b <= HALF and gcd(b,WHEEL) == 1 and
            sum(step_pair(*pi,b,other)) % other == sum(step_pair(*pi,2*HALF*j,other)) % other,
            'control absent at the stated wheel positions')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', choices=('power','wheel','binary','grid','cross','all'),
                        help='recompute selected full-size checkpoints')
    parser.add_argument('--conductor', type=int, choices=(7,9), help='restrict a single-conductor replay')
    parser.add_argument('--backend', type=Path, help='optional adjacent GMP binary for the doubling stage')
    args = parser.parse_args()
    if args.conductor and args.replay in (None,'cross'):
        parser.error('--conductor requires a single-conductor replay')
    if args.backend:
        args.backend = args.backend.resolve()
    data = json.loads(RECORD.read_text())
    e = exponent()
    width = (e.bit_length()+7)//8
    require(e.bit_length() == 31006390 and sha256(e.to_bytes(width,'little')).hexdigest()
            == 'd4ab0e5f9a51dbc30f2552554511277e65727f486d6ad28f1a5314fdcf28d6f4',
            'incorrect stage-one exponent')
    require((COFACTOR % 7,COFACTOR % 9) == (3,7) and WHEEL == 2*3*5*7*11*13*17
            and LIMIT == 535307512740 and 6*(TWOS+1)*(THREES+1) == 1288496087046,
            'incorrect bounds or inertness cover')
    controls(e,args.backend)
    for conductor,a in ((7,-1),(9,0)):
        m = COFACTOR*36871*(46703 if conductor == 9 else 1)
        row = data[str(conductor)]
        y, tr = row['y'],row['trace']
        require(len(y) == 3 and all(0 <= z < m for z in y+tr), 'bad cubic coordinates')
        require(traces_from_coordinates(m,a,y) == tr and gcd(m,y[0]-1,y[1],y[2]) == 36871
                and row['stage_one_gcd'] == 36871,'incorrect cubic coordinates or gcd')
        require(gcd(m,row['wheel']) == row['wheel_gcd'] == m//COFACTOR and
                gcd(row['binary'],m) == row['binary_gcd'] and gcd(row['binary'],COFACTOR) == 1
                and gcd(COFACTOR,row['rectangle']*row['three_axis']) == 1,
                'a claimed unit sieve residue is not invertible')
        if args.conductor and args.conductor != conductor:
            continue
        if args.replay in ('power','all'):
            require(stage_one(m,a,e) == (y,tr), 'stage-one replay differs')
        if args.replay in ('wheel','all'):
            require(wheel(*tr,m) == row['wheel'], 'wheel replay differs')
        if args.replay in ('binary','all'):
            require(binary(*tr,m,DOUBLINGS,args.backend) == row['binary'], 'doubling replay differs')
        if args.replay in ('grid','all'):
            require(two_base(*tr,COFACTOR) == (row['three_axis'],row['rectangle']),
                    'two-base replay differs')
    require(gcd(data['cross'],COFACTOR) == 1, 'cross-conductor product is a nonunit')
    if args.replay == 'cross' or (args.replay == 'all' and not args.conductor):
        require(cross_units(data['7']['trace'],data['9']['trace'],COFACTOR) == data['cross'],
                'cross-conductor replay differs')
    print('Both stage-one controls, the original factor 46,703 in the wheel, and two Frobenius grid controls verified.')
    print('Each inert cofactor prime has projected cubic torus order d with phi(d) >= 1,288,496,087,046.')


if __name__ == '__main__':
    main()
