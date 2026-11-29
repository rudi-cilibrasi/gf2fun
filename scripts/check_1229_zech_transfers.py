"""Replay the cubic Zech coordinate and the quadratic norm quotients through the octic.

Run with python-flint 0.9.0 and numpy. Compile check_1229_zech_transfers.cpp
with C++17, OpenMP and NTL, then supply the executable. An optional --cache
accepts the sparse trace table built by check_1229_partner_differences.py.
"""
import argparse
from collections import Counter
import json
import os
from math import gcd
from pathlib import Path
import subprocess

from flint import fmpz_mod_poly_ctx, nmod_mpoly_ctx
from check_1229_factor_base_orders import read_table
from check_1229_partner_differences import check_digest
from check_1229_power_images import split_log_table
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def cubic_translates(linear, logs):
    numerator, denominator = polynomial(11), polynomial(6)
    degrees = sorted({f.bit_length()-1 for f in linear})
    monomials = {d: [numerator**i * denominator**(d-i) for i in range(d+1)] for d in degrees}
    denominator_log = logs[2]+logs[3]
    known, split = {}, Counter()
    for mask in linear:
        degree = mask.bit_length()-1
        p = sum((term for i, term in enumerate(monomials[degree]) if mask >> i & 1), polynomial(0))
        factors = [(mask_of(f), e) for f, e in p.factor()[1]]
        if any(f not in logs for f, _ in factors):
            continue
        if all(f in linear for f, _ in factors):
            split[degree] += 1
        exponent = (sum(e*logs[f] for f, e in factors)-degree*denominator_log) % COFACTOR
        if gcd(exponent, COFACTOR) != 1:
            raise ArithmeticError('a translated cubic norm is not a projected generator')
        known[mask] = exponent
    expected = {2: 1, 4: 1, 5: 2, 10: 33, 20: 17459}
    if split != expected or len(known) != 17497 or 2 not in known or 3 in known:
        raise ArithmeticError('incorrect cubic translated-norm census')
    return known


def mixed_inverses():
    # Each pair gives the coefficients of the numerator and denominator in
    # ascending powers of X. The coefficient masks are binary polynomials in Y.
    cases = [
        (0xb, 6, [0x74, 0, 0x6], [0x1c, 0x6a, 0x1f]),
        (0xd, 1, [0x96, 0x27], [0x40, 0xa]),
        (0x1b, 1, [0x1f0, 0x9c0, 0x106, 0xc0], [0xf04, 0xf2, 0xfd, 0x10]),
        (0x15f, 1,
         [0xa254f8, 0x40b9f85, 0x33cad0c, 0x382104e, 0x70e0e4, 0x115b10, 0x59b37, 0x2a6a4],
         [0x1c0c1d0, 0x41568b9, 0x48960ce, 0x6455b8a, 0x7a7157, 0x1427da, 0x2f9f4, 0x7787f]),
    ]
    t, h0, h1 = polynomial(2), polynomial(37), polynomial(10)

    def substitute(coeffs, num, den):
        return sum((a*num**i*den**(len(coeffs)-1-i) for i,a in enumerate(coeffs)),polynomial(0))

    for um, vm, top, bottom in cases:
        u, v = polynomial(um), polynomial(vm)
        d = max(u.degree(),v.degree())
        x0, x1 = (substitute([int(f[i]) for i in range(d+1)],h0,h1) for f in (u,v))
        h = max(m.bit_length()-1 for m in top+bottom)
        def value(form):
            coefficients = [substitute([(m>>i)&1 for i in range(h+1)],u,v) for m in form]
            return substitute(coefficients,x0,x1)
        den = value(bottom)
        if den == 0 or den.degree() >= 1229 or value(top) != t*den:
            raise ArithmeticError('invalid primitive mixed quotient')


def multiply16(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 0x13
    return product


def quadratic_norm(s, p):
    result = [1]
    for _ in range(4):
        next_product = [0]*(len(result)+2)
        for i, coefficient in enumerate(result):
            for j, other in enumerate((p,s,1)):
                next_product[i+j] ^= multiply16(coefficient,other)
        result = next_product
        s, p = multiply16(s,s), multiply16(p,p)
    if any(coefficient not in (0,1) for coefficient in result):
        raise ArithmeticError('the relative quadratic norm did not descend')
    return polynomial(sum(v<<i for i,v in enumerate(result)))


def quadratic_coordinates(field, g, base, logs):
    # In the basis v^4+v+1 the relative quadratic through one octic root
    # has trace v and norm v^3+v^2+1. Its conjugates give the other three.
    s, p = 2, 13
    if quadratic_norm(s,p) != polynomial(351):
        raise ArithmeticError('incorrect relative quadratic through the octic')
    initial = quadratic_norm(s,0)
    if initial != g**4*polynomial(0x13):
        raise ArithmeticError('incorrect additive-coordinate norm')
    exponent = (4+logs[0x13]) % COFACTOR
    if (gcd(exponent,COFACTOR) != 1 or initial.pow_mod(KNOWN,field) != base.pow_mod(exponent,field)
            or any(initial.pow_mod(GROUP//ell,field) == 1 for ell in PRIMES)):
        raise ArithmeticError('the initial coordinate norm is not primitive')
    image = {multiply16(a,a)^multiply16(s,a) for a in range(16)}
    if len(image) != 8 or p in image:
        raise ArithmeticError('incorrect quadratic splitting condition')
    if any(polynomial(13).pow_mod(GROUP//ell,field) == 1 for ell in PRIMES):
        raise ArithmeticError('the target cubic fails a known-prime test')


def cubic_poles():
    ring = nmod_mpoly_ctx.get(('a','t'),2)
    a, t = ring.gens()
    d = a**3+a**2+1
    if (d+a**2*(t+a)+(a+1)*(t+a)**2+(t+a)**3 != t**3+t**2+1
            or a**4+(a+1)*d != a**2+a+1):
        raise ArithmeticError('incorrect symbolic cubic pole identity')
    # The same split-fibre formula in GF(16) checks both ramification cases.
    for lam in range(16):
        cubic = Counter(multiply16(multiply16(z,z),z)^multiply16(lam,z) for z in range(16))
        if list(cubic.values()).count(3) != (2 if lam else 5):
            raise ArithmeticError('incorrect cubic split-fibre count')


def orbit_discriminant(linear):
    """Evaluate the derivative of the monic root polynomial at all its roots."""
    residues = [(20//(mask.bit_length()-1))*exponent % COFACTOR for mask, exponent in linear.items()]
    roots = [pow(e,1229,COFACTOR) for e in residues]
    ring = fmpz_mod_poly_ctx(COFACTOR)
    levels = [[ring([-v,1]) for v in roots]]
    while len(levels[-1]) > 1:
        current = levels[-1]
        parents = [current[i]*current[i+1] for i in range(0,len(current)-1,2)]
        if len(current) % 2:
            parents.append(current[-1])
        levels.append(parents)
    values = [levels[-1][0].derivative()]
    for divisors in reversed(levels[:-1]):
        values = [values[i//2] % divisor for i, divisor in enumerate(divisors)]
    product = 1
    for value in values:
        product = product*int(value[0]) % COFACTOR
    if gcd(product,COFACTOR) != 1:
        raise ArithmeticError('two norm denominators meet the same Frobenius orbit at a cofactor prime')
    print('Verified 64,507,752 distinct norm offsets at every prime dividing C.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    parser.add_argument('--cache', type=Path)
    parser.add_argument('--workers', type=int, default=4)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('--workers must be positive')
    env = dict(os.environ, OMP_NUM_THREADS=str(args.workers))
    backend = args.backend.resolve()
    dense, linear = read_table()
    field_mask, logs = split_log_table()
    field, g = polynomial(field_mask), polynomial(2)
    base = g.pow_mod(KNOWN,field)
    model, = (m for m in json.loads((DATA/'degree-1229-frobenius-models.json').read_text()) if m['q']==1024)
    if mask_of(field) != dense or dense != int(model['modulus_hex'],16):
        raise ArithmeticError('inconsistent primitive coordinate')
    cubic = cubic_translates(linear,logs)
    quadratic_coordinates(field,g,base,logs)
    mixed_inverses()
    cubic_poles()
    orbit_discriminant(linear)
    control = int(model['sparse_root_hex']['seroussi'],16)
    source = polynomial((1<<1229)|(1<<15)|(1<<6)|(1<<2)|1)
    if source.compose_mod(polynomial(control),field) != 0:
        raise ArithmeticError('invalid sparse positive control')
    data = [' '.join(map(str,(dense,KNOWN,COFACTOR,control,*PRIMES,len(linear),len(cubic))))]
    data.extend(map(str,linear))
    data.extend(f'{mask} {exponent}' for mask,exponent in cubic.items())
    source = '\n'.join(data)+'\n'
    subprocess.run([backend,'profiles'],input=source,text=True,check=True,env=env)
    subprocess.run([backend,'orders'],input=source,text=True,check=True,env=env)
    if args.cache:
        check_digest(args.cache)
        for mode in ('sparse','sparse-cubic'):
            subprocess.run([backend,mode,args.cache.resolve()],input=source,text=True,check=True,env=env)


if __name__ == '__main__':
    main()
