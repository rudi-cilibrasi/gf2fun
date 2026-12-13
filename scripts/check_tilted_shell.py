"""Rational enclosures for the tilted Krawtchouk shell weight bound."""
from fractions import Fraction as Q
from math import comb

from check_primitive_weight_bound import entropy_bounds, reduced_log_bounds


def log2_upper(x):
    shift = 0
    while x < 1:
        x *= 2
        shift -= 1
    return shift + reduced_log_bounds(x)[1] / reduced_log_bounds(Q(2))[0]


def constants():
    r, p, t = Q(277, 10000), Q(3358882, 10**7), Q(84, 100000)
    v = r*(1-r)
    assert (Q(1, 2)-p)**2 < v
    ln2_lo, ln2_hi = reduced_log_bounds(Q(2))
    a = 8*v**2*(1-t)
    # A tangent to each logarithm leaves a convex quadratic on the interval.
    # Its upper bound is the larger endpoint value, even at the first interval.
    hp_lo, hp_hi = entropy_bounds(p)
    bounds = []
    for j in range(500):
        mid = Q(2*j+1, 2000)
        center = p*log2_upper(mid)+(1-p)*log2_upper(1-mid)
        slope = p/mid-(1-p)/(1-mid)
        for y in (Q(j, 1000), Q(j+1, 1000)):
            linear = slope*(y-mid)
            logpart = center+linear/(ln2_lo if linear > 0 else ln2_hi)
            bounds.append(t*(hp_hi+logpart/2)-a*y*(1-y)/ln2_hi)
    saving = Q(190, 10**6)
    assert max(bounds) < -saving
    b = Q(182533, 10**6)
    assert entropy_bounds(r)[1]-saving < b
    delta = Q(422821, 1000000)
    assert (1+b)*delta < Q(1, 2)
    c = Q(1, 2)-(1-p)*delta
    s = 1-(2-hp_lo)*delta
    print('saving >', float(-max(bounds)), 'weight', float(c), 'rate >=', float(s))
    assert c < Q(2192, 10000) and s > Q(5437, 10000)



def check_identity(d, k, l, m):
    # Compute every Walsh coefficient directly, scaled by 2^d times
    # the number of possible sets of sampled ones and zeros.
    scale = comb(d, l+m)*comb(l+m, l)
    coeffs = [0]*(d+1)
    for x in range(1 << d):
        i = x.bit_count()
        shell = sum((-1)**j*comb(i, j)*comb(d-i, k-j) for j in range(k+1))
        weight = shell**2*comb(i, l)*comb(d-i, m)
        for mask in range(1 << d):
            coeffs[mask.bit_count()] += (-1)**((mask & x).bit_count())*weight
    # Check the generating polynomial at d+1 distinct integers.
    for z in range(d+1):
        product = {(0, 0): 1}
        for bit in range(d):
            if bit < l:
                terms = (1-z, z-1, z-1, 1-z)
            elif bit < l+m:
                terms = (1+z,)*4
            else:
                terms = (2, 2*z, 2*z, 2)
            new = {}
            for (a, b), value in product.items():
                for h, c in enumerate(terms):
                    pos = a+h//2, b+h%2
                    if max(pos) <= k:
                        new[pos] = new.get(pos, 0)+c*value
            product = new
        assert sum(c*z**j for j, c in enumerate(coeffs)) == scale*product[k, k]
    print(f'Walsh identity passed for {d=}, {k=}, {l=}, {m=}.')


if __name__ == '__main__':
    constants()
    for args in [(5, 1, 0, 0), (6, 2, 1, 2), (8, 3, 2, 3), (9, 2, 1, 4)]:
        check_identity(*args)
