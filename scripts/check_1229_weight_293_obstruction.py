"""Verify the two-block, weight-293 comparison obstruction with integer arithmetic."""

import gzip
import json
from fractions import Fraction
from functools import cache
from itertools import accumulate
from math import ceil, comb, isqrt, prod
from pathlib import Path

from check_primitive_weight_bound import krawtchouk_row


D, U, Z = 516, 196, 330
KM, KC = 34, 18
ORDER = 2**1229-1
POLYS = Fraction(1229 * 2**1228, ORDER)
FIELD = Fraction(2**D * (1 + isqrt(ORDER)) * 2*D, ORDER)
DATA = Path(__file__).resolve().parents[1] / 'data' / 'degree-1229-weight-293-obstruction.json.gz'


@cache
def binomial_moments(d, degree):
    return [sum(comb(d, j)*j**k for j in range(d+1)) for k in range(degree+1)]


@cache
def quadrature(d, degree, nodes):
    """Integrate each Lagrange cardinal polynomial against Binomial(d,1/2)."""
    if len(set(nodes)) != degree+1 or len(nodes) != degree+1 or not all(0 <= j <= d for j in nodes):
        raise ValueError('invalid quadrature nodes')
    nodal = [1]
    for t in nodes:
        new = [0]*(len(nodal)+1)
        for j, coefficient in enumerate(nodal):
            new[j] -= t*coefficient
            new[j+1] += coefficient
        nodal = new
    moments = binomial_moments(d, degree)
    weights = {}
    for t in nodes:
        # Synthetic division by X-t, in descending order of coefficients.
        quotient = [1]
        for coefficient in nodal[-2:0:-1]:
            quotient.append(t*quotient[-1] + coefficient)
        derivative = prod(t-j for j in nodes if t != j)
        integral = sum(a*b for a,b in zip(reversed(quotient), moments, strict=True))
        weights[t] = Fraction(integral, derivative * 2**d)
    if min(weights.values()) < 0 or sum(weights.values()) != 1:
        raise ArithmeticError('quadrature is not a probability')
    return weights


def upper_sieve_masses():
    """Bound each G_z from above by rounding positive Euler-product terms upwards."""
    scale = 2**120
    coefficients = [scale] + [0]*Z
    irreducibles = [0]*(Z+1)
    for k in range(1, Z+1):
        proper = sum(s*irreducibles[s] for s in range(1,k) if k%s == 0)
        irreducibles[k] = (2**k-proper)//k
        if k == 1:
            continue
        cost = k+1
        new = coefficients.copy()
        for a in range(1, min(irreducibles[k], Z//cost)+1):
            choices, denominator = comb(irreducibles[k],a), (2**k-1)**a
            for j in range(Z-a*cost+1):
                new[j+a*cost] += -(-coefficients[j]*choices//denominator)
        coefficients = new
    return [Fraction(v,scale) for v in accumulate(coefficients)]


def restricted_points(part, inner):
    _, low, high, _, nodes, sections = part
    outer = quadrature(U, 2*KC, tuple(nodes))
    parities = {y%2 for y in outer}
    if len(parities) != 1:
        raise ArithmeticError('mixed outer parity')
    points = []
    for key, index in sections.items():
        y = int(key)
        if y not in outer:
            continue
        for i, weight in quadrature(D, 2*KM, tuple(inner[index])).items():
            if low <= i <= high and i+y >= 293 and (i+y)%2:
                points.append((i, y, outer[y]*weight))
    return points, parities.pop()


def comparison_mass(points, anchor, masses, mid, end):
    base = masses[anchor]
    total = base
    scale = 2**120
    for p in range(KM+1):
        for q in range(KC+1):
            mult = comb(D,p)*comb(U,q)
            cutoff = Z-((mult-1).bit_length()+1)//2
            if cutoff <= anchor:
                continue
            diagonal = sum(ceil(scale*weight*mid[i][p]**2*end[y][q]**2/mult)
                           for i,y,weight in points)
            total += Fraction(diagonal,scale)*(masses[cutoff]-base)
    return total


def check():
    data = json.loads(gzip.decompress(DATA.read_bytes()))
    scale, denominator = 2**data['bits'], data['den']
    mu = {int(i):a for i,a in data['mu'].items()}
    if min(mu.values()) < 0 or not all(0 <= i <= D for i in mu):
        raise ValueError('invalid field measure')
    moments = {i:krawtchouk_row(D,i,D) for i in mu}
    for j in range(1, D+1):
        value = sum(a*moments[i][j] for i,a in mu.items())
        if Fraction(abs(value),scale) > FIELD*comb(D,j):
            raise ArithmeticError(f'field moment {j} exceeds its allowance')

    masses = upper_sieve_masses()
    mid = [krawtchouk_row(D,i,KM) for i in range(D+1)]
    end = [krawtchouk_row(U,y,KC) for y in range(U+1)]
    limits = dict.fromkeys(mu, 0)
    shares = [0, 0]
    for part in data['parts']:
        share, _, _, anchor, _, _ = part
        if share < 0 or not 0 <= anchor <= Z:
            raise ValueError('invalid mixture or sieve anchor')
        points, parity = restricted_points(part, data['inner'])
        shares[parity] += share
        mass = comparison_mass(points, anchor, masses, mid, end)
        for i,y,weight in points:
            if i in mu:
                probability = Fraction(comb(D,i)*comb(U,y), 2**(D+U))
                bound = POLYS * Fraction(share,denominator) * min(probability, weight/(2*mass))
                limits[i] += int(scale*bound)
    if sum(shares) > denominator or any(mu[i] > limits[i] for i in mu):
        raise ArithmeticError('the comparisons do not dominate the field measure')

    ordinary = Fraction(sum(mu.values()),scale)
    split = ordinary * min(1,Fraction(denominator,2*max(shares)))
    if ordinary <= Fraction(1014558,10**6) or split <= Fraction(10078,10**4):
        raise ArithmeticError('insufficient loss bound')
    print(f'{len(mu)} middle weights and all {D} nonconstant field moments verified.')
    print(f'Field plus heavy loss >= {float(ordinary):.9f} for a shared comparison.')
    print(f'Field plus heavy loss >= {float(split):.9f} for separate parity comparisons.')
    return ordinary,split


if __name__ == '__main__':
    check()
