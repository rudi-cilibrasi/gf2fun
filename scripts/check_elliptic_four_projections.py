"""Verify the four projection bounds for the elliptic pentanomials."""

import json
from collections import Counter
from math import gcd, isqrt
from pathlib import Path

from flint import arb, ctx, fmpz, nmod_poly

from check_elliptic_high_degrees import check_parameter
from check_elliptic_pentanomial_order import check_integer_order
from check_elliptic_torsion_layers import count_mod

DATA = Path(__file__).resolve().parents[1]/'data'


def pair_costs(k, residues=None):
    n = 4**k+2
    p, limit = n+1, (n-1)//4
    a = pow(-2, (n-2)//4, p)
    c = ((-2)**k-1)*pow(2, -1, p) % p
    assert (2*a*a+1) % p == (c*c+c+1) % p == 0
    # The beta disk has diameter less than sqrt(p), so residues are unique.
    cap = isqrt(4*limit//3)
    betas = {}
    for x in range(-cap, cap+1):
        for y in range(-cap, cap+1):
            t = x*x-x*y+y*y
            if 2*t <= limit:
                v = (x+c*y) % p
                assert v not in betas
                betas[v] = t
    costs = Counter()
    for x in range(1, cap+1):
        for y in range(x):
            t = x*x-x*y+y*y
            if t % 2 and t <= limit:
                v = a*(x+c*y) % p
                assert v != 0
                if v in betas and t+2*betas[v] <= limit:
                    costs[t+2*betas[v]] += 1
                    if residues is not None:
                        residues.append(((x+c*y) % p, v))
    return costs


def crt_count(limit, costs, relative):
    shells = [1]+[6*j if relative else 2 for j in range(1, limit+1)]
    value, modulus, p = 0, 1, 2**30
    for _ in range(6):
        p += 1
        while not fmpz(p).is_prime():
            p += 1
        residue = count_mod(shells, costs, p)
        value += modulus*((residue-value)*pow(modulus, -1, p) % p)
        modulus *= p
    return value


def small_field():
    """Check every description for the two signs in degree 66."""
    n, p, q = 66, 67, 2**11
    group = 2**n-1
    u = nmod_poly([0, 1], 2)
    f = u**n+u**3+1
    assert f.factor()[1] == [(f, 1)]
    omega = u.pow_mod(q*q-1, f)
    assert omega != 1 and omega.pow_mod(3, f) == 1
    coordinates = {}
    for i in range(n//2):
        for sign in (-1, 1):
            coordinates[sign*pow(-2, i, p) % p] = u.pow_mod(4**i, f)
    pairs = []
    assert pair_costs(3, pairs) == {11: 1, 15: 2}
    # H=16 allows at most one nonzero choice, of local height one.
    for sign in (-1, 1):
        first, second = {'1'}, {'1'}
        for c, d in pairs:
            x, y = coordinates[c], coordinates[d]
            assert x.pow_mod(q**3, f) == y.pow_mod(2, f)
            z = x*y.pow_mod(2*sign % group, f) % f
            first.update((str(z), str(z.pow_mod(group-1, f))))
            assert z.pow_mod(n*(q-sign), f) == 1
            labels = []
            for i in range(3):
                scale = omega.pow_mod(i, f)
                z = ((1+scale*x)*(1+scale*y).pow_mod(2*sign % group, f)) % f
                labels.append(z)
            for i in range(3):
                for j in range(3):
                    if i != j:
                        z = labels[i]*labels[j].pow_mod(group-1, f) % f
                        assert z.pow_mod(q*q+sign*q+1, f) == 1
                        second.add(str(z))
        assert (len(first), len(second)) == (7, 19)
    print('Both signs verified directly in degree 66.')


def finite():
    for k, last, size, target in [(6, 683, 120, (15, 24)), (9, 43691, 6720, (76, 109))]:
        n = 4**k+2
        assert n == 6*last and fmpz(last).is_prime() and fmpz(n+1).is_prime()
        assert all(pow(2, n//p, n+1) != 1 for p in (2, 3, last))
        index = gcd(n, pow(2, n, n)-1)
        assert index == 3
        costs = pair_costs(k)
        assert sum(costs.values()) == size
        low, high = [crt_count((n-1)//4, costs, rel) for rel in (False, True)]
        assert low > index*2**target[0] and high > 2**target[1]
        if k == 9:
            assert low > index*3*349529*2**56
            assert high > 3*262147*13893739*2**65
        print(f'k={k}, pairs={size}, count residues={low}, {high}')


def hexagon(m):
    return 1+3*m*(m+1)


def large():
    table = json.loads((DATA/'elliptic-high-degree-factors.json').read_text())
    assert 3**1000 > 2**1584 and 7**1000 > 2**2807
    for k, i, j in [(42, 24, 25), (114, 72, 73), (195, 126, 127),
                    (392, 257, 258), (555, 366, 367)]:
        n = 4**k+2
        if k == 42:
            check_integer_order(n)
        else:
            check_parameter(k, table[str(k)])
        length = isqrt(isqrt(n+1))
        assert (length+1)**4 > n+1
        limit = (n-1)//4
        def available(m):
            return (hexagon(m)-hexagon(m//2))*hexagon(m)//6
        def capacity(m):
            return limit//(18*m*m*length*length)
        lo, hi = 0, 1 << (1+k//6)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if available(mid) <= capacity(mid):
                lo = mid
            else:
                hi = mid
        count = max(min(available(m), capacity(m)) for m in (lo, hi))
        assert 1584*count//1000-n.bit_length() > 2**i
        assert 2807*count//1000 > 2**j
        print(f'k={k}, pairs={count}, exponents={i}, {j}')


def constants():
    # Jensen's inequality on each panel for the measure x dx.
    ctx.prec = 128
    integrals = [arb(0), arb(0)]
    for e in range(-16, 5):
        step = arb(2)**e/256
        for i in range(256, 512):
            left, right = i*step, (i+1)*step
            mass = (right**2-left**2)/2
            mean = (right**3-left**3)/(3*mass)
            t = (-mean).exp()
            integrals[0] += mass*((1+t)/(1-t)).log()
            integrals[1] += mass*((1+4*t+t*t)/(1-t)**2).log()
    for integral, floor in zip(integrals, (12989, 17862)):
        constant = 3*(arb.pi()**2/12*integral).root(3)/(4*arb(2).log())
        assert constant > arb(floor)/10000
        print('Lower constant:', constant)


if __name__ == '__main__':
    small_field()
    constants()
    large()
    finite()
