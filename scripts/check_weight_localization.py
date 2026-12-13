"""Exact entropy and shell estimates for the cube-root weight windows."""

from fractions import Fraction as Q
from math import isqrt

from check_primitive_weight_bound import entropy_bounds


def constants(r, c_upper, s_lower):
    scale = 10**20
    variance = r*(1-r)
    root = isqrt(int(variance * scale**2))
    lo, hi = (Q(1, 2)-Q(root+j, scale) for j in (1, 0))
    assert 0 < lo < hi < Q(1, 2)
    h_min, h_max = entropy_bounds(r)
    c = Q(1, 2) - (1-hi)/(2+2*h_max)
    s = 1-(2-entropy_bounds(lo)[0])/(2+2*h_min)
    assert c < c_upper and s > s_lower
    print(f'r={r}, c < {c_upper}, s > {s_lower}')


def shell(w):
    """Bound both moments outwards for d=w^3, r=1/10 and p=1/5."""
    d = w**3
    k = d//10
    scale = 2**64
    # The constant w^-4 cancels on normalizing the sampled vector.
    u = {k-j: j*j*(w-j)**2 for j in range(w+1)}
    norm = sum(x*x for x in u.values())
    first = second = 0
    for j, value in u.items():
        # (3d/5 - adjacency)/2 multiplies the transform by |x|-d/5.
        center = 3*d*scale*value
        low = high = 0
        for i in (j-1, j+1):
            edge = max(i, j)*(d-min(i, j))
            a = isqrt(edge*scale**2)
            low += 5*a*u.get(i, 0)
            high += 5*(a+1)*u.get(i, 0)
        first += value*(center-high)
        second += max(abs(center-low), abs(center-high))**2
    mean = Q(first, 10*scale*norm*w)
    moment = Q(second, (10*scale*w)**2*norm)
    print(f'd={d}, scaled mean lower bound ~ {float(mean):.6f}, scaled second moment upper bound ~ {float(moment):.6f}')
    return mean, moment


if __name__ == '__main__':
    constants(Q(2752844, 10**8), Q(219244364, 10**9), Q(543642, 10**6))
    constants(Q(2773, 10**5), Q(219244593, 10**9), Q(5438, 10**4))
    for width in (16, 32, 64, 128, 256, 512, 1024):
        first, second = shell(width)
        assert first > 2 and second < 15
