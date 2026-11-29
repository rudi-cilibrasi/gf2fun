"""Verify prescribed-norm projective orbits for the two degree-1229 sparse roots.

The default check constructs two extension-field witnesses and checks fourteen
distinct successful exponents for each root. --backend takes the compiled
check_1229_prescribed_norm_orbits.cpp executable to regenerate both 512-row
censuses with NTL. Build from the repository root with
  c++ -O3 -std=c++17 -fopenmp scripts/check_1229_prescribed_norm_orbits.cpp -lntl -lgmp -o /tmp/norm-orbits
then run this script with --backend /tmp/norm-orbits --jobs 4.
The reference generator is certified by check_1229_q1024_logs.py.
"""

import argparse
from fractions import Fraction
import json
from math import gcd, prod
import os
from pathlib import Path
import subprocess

from flint import fmpz

from check_1229_cubic_constant_descent import field_context
from check_1229_seroussi_circle_lifts import circle_order_index
from check_degree_1229 import COFACTOR, GROUP as G, KNOWN, N, PRIMES
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import CANDIDATES

Q = G+2
FLOOR = int(json.loads((DATA/'degree-1229-selective-floor.json').read_text())['floor'])
NAMES = ('seroussi', 'product')


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def bounds(circle_primes):
    require(prod(circle_primes) == Q and len(set(circle_primes)) == len(circle_primes) == 4
            and all(fmpz(p).is_prime() for p in circle_primes), 'incomplete circle factorization')
    require(prod(PRIMES)*COFACTOR == G and gcd(KNOWN, COFACTOR) == 1
            and all(fmpz(p).is_prime() for p in PRIMES) and (FLOOR+1)**14 > COFACTOR,
            'wrong base group data')
    circle_density = prod((1-Fraction(1,p))*(1-Fraction(2,p)) for p in circle_primes)
    density = circle_density*prod(1-Fraction(2,p) for p in PRIMES)*(1-Fraction(2,FLOOR))**13
    # Bound the error divided by q by squaring the asserted inequality.
    q = 1 << N
    fourier = 3 * 8**4 * 3**17
    require((fourier << 570)**2 < q, 'degree-one character error too large')
    require(density-Fraction(1,1 << 570) > Fraction(22192963919187235,10**17),
            'joint primitive-circle density too small')
    print('Uniform proportion relative to q exceeds 0.22192963919187235.')


def direct_quadratic_witness(field, r, b, primes):
    """Realize w=t(u+omega), omega^2=omega+1, in H[omega]."""
    t = 1+r+b
    a = r/(t*t)
    require(int(a.trace()) == 1, 'quadratic is split')
    s, u = a+1, field.zero()
    for _ in range((N+1)//2):
        u += s
        s *= s
        s *= s
    require(u*u+u == a+1, 'half-trace solution failed')
    v = (t*u, t)
    vp = (t*u+1, t)
    def mul(x, y):
        a, c = x
        b, d = y
        cd = c*d
        return (a*b+cd, a*d+b*c+cd)
    def conjugate(x):
        return x[0]+x[1],x[1]
    def norm(x):
        a, c = mul(x,conjugate(x))
        require(c.is_zero(), 'relative norm is outside H')
        return a
    def inverse(x):
        a, c = conjugate(x)
        d = norm(x)
        return a/d,c/d
    def power(x,k):
        result = field.one(),field.zero()
        for bit in bin(k)[2:]:
            a,c = result
            cc = c*c
            result = (a*a+cc, cc)
            if bit == '1':
                result = mul(result,x)
        return result
    one = (field.one(),field.zero())
    for x, expected in zip((v,vp,mul(v,inverse(vp))), (r,b,r/b)):
        require(norm(x) == expected, 'wrong relative norm in the extension field')
        circle = mul(conjugate(x),inverse(x))
        require(power(circle,Q) == one and all(power(circle,Q//p) != one for p in primes),
                'extension-field witness lacks full circle order')


def verify_binary_witness(field, r, b, mask):
    """Reduce the given binary polynomial modulo the relative minimal polynomial of 1+w."""
    require(mask.bit_length() == 2*N+1 and mask & 1, 'invalid degree of the binary witness')
    t = 1+r+b
    constant = linear = field.zero()
    for bit in bin(mask)[2:]:
        constant, linear = b*linear+int(bit), constant+t*linear
    require(constant.is_zero() and linear.is_zero(), 'binary witness does not vanish at 1+w')


def candidate(field, modulus, name, selected, circle_primes, binary_witness):
    archive = json.loads((DATA / f'degree-1229-single-log-{name}.json').read_text())
    require(int(archive['model_modulus_hex'],16) == modulus
            and tuple(archive['taps']) == CANDIDATES[name], 'wrong generator-field embedding')
    mask = int(archive['sparse_root_in_model_hex'],16)
    r = field([(mask >> i) & 1 for i in range(N)])
    require(r != field.one() and r != field.zero()
            and field.one()+sum((r**i for i in (*CANDIDATES[name],N)),field.zero()) == field.zero(),
            'wrong degree-1229 sparse root')
    require(len(selected) == (47 if name == 'seroussi' else 53)
            and selected == sorted(set(selected)) and 1 <= selected[0] <= selected[-1] <= 512,
            'invalid circle success list')
    g = field.gen()
    for p in PRIMES:
        anchor, target = g**(G//p),r**(G//p)
        require(not anchor.is_one() and not target.is_one(), 'a base projection fails')
        value = field.one()
        for _ in range(1,513):
            value *= anchor
            require(value != target, 'a norm quotient loses a known prime')
    require(all(gcd(i,G) == 1 for i in range(1,513)) and FLOOR > 512,
            'short exponent interval is not separated at every prime')
    for i in selected[:14]:
        b = g**i
        t = 1+r+b
        require(not t.is_zero() and int((r/t**2).trace()) == 1, 'wrong extension trace')
        t2 = t*t
        traces = (t2/r,t2/b,t2/(r*b))
        require(all(circle_order_index(x,Q,circle_primes) == 1 for x in traces),
                'control exponent failed the Dickson tests')
    direct_quadratic_witness(field,r,g**selected[0],circle_primes)
    verify_binary_witness(field,r,g**selected[0],binary_witness)
    # A unique norm-r member makes the two conjugate lifts and all the
    # exponents distinct projective orbits for this fixed sparse root.
    for i in selected:
        b = g**i
        norms = (r,b,r/b,1/r,1/b,b/r)
        require(sum(x == r for x in norms) == 1, 'an orbit repeats the prescribed norm')
    print(f'{name}: first fourteen circle successes verified; explicit quadratic witness i={selected[0]}. '
          f'All 512 base quotients pass the four known prime tests.')
    return mask


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', type=Path)
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    require(args.jobs > 0, 'invalid thread count')
    primes = json.loads((DATA/'degree-2458-projective-orders.json').read_text())['relative_primes']
    bounds(primes)
    modulus = int(json.loads((DATA/'degree-1229-q1024-certificate.json').read_text())['modulus_hex'],16)
    require(irreducible(polynomial(modulus)) and modulus.bit_length() == N+1, 'invalid generator field')
    field, _ = field_context(N,modulus)
    successes = json.loads((DATA/'degree-1229-prescribed-norm-orbits.json').read_text())
    require(CANDIDATES[NAMES[0]] != CANDIDATES[NAMES[1]] and fmpz(N).is_prime(),
            'the prescribed sparse roots are not separated by their minimal polynomials')
    # Inversion complements the exponent's N bits; Frobenius rotates them.
    require(max(i.bit_count() for i in range(1,513)) == 9 and
            min((G-i).bit_count() for i in range(1,513)) == 1220,
            'norms do not separate the reciprocal polynomial family')
    masks = [candidate(field,modulus,name,successes[name],primes,
                       int(successes['first_binary_minimal_polynomial_hex'][name],16)) for name in NAMES]
    if args.backend:
        payload = ' '.join(map(str,[modulus,*primes,*masks]))+'\n'
        output = subprocess.run([args.backend.resolve()],input=payload,text=True,capture_output=True,
                                env=dict(os.environ,OMP_NUM_THREADS=str(args.jobs)),check=True).stdout
        rows = [list(map(int,line.split())) for line in output.splitlines()]
        require(rows == [successes[name] for name in NAMES], 'full native circle census differs')
        print('NTL regenerated 47 Seroussi and 53 Product exponents. At least 34 and 40, respectively, '
              'have both complementary norms primitive.')


if __name__ == '__main__':
    main()
