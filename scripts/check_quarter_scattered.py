"""Check the quarter-density argument and exhaust small six-image patterns."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial

from flint import fq_default_ctx, fq_default_poly_ctx

from check_short_interval_artin import factors, primes_up_to


def constants():
    z = F(21, 40)
    assert (2*z)**3 > F(8, 7) and 2**3*z**4 < 1
    w = z**4
    first = 1/(1-4*w)-2/(1-2*w)+1/(1-w)
    second = 2/(1-4*w)-3/(1-2*w)+1/(1-w)
    total = F(8, 3)*((z+z*z)*first+(z**3+w)*second)
    assert total == F(4356374400, 7404325099) < F(59, 100)
    # exp(2.2) < 10 by bounding the exponential tail geometrically.
    y = F(11, 5)
    assert sum(y**j/factorial(j) for j in range(10))+y**10/factorial(10)/(1-y/11) < 10
    b = F(21, 10)
    assert 10*b**9/factorial(9)/(1-b*b/110) < F(1, 40)
    assert 9*2+2*2 == 22
    for j in range(1, 81):
        t = (j-1)//2
        maximum = max((2**a-1)*(2**(t-a)-1) for a in range(t+1))
        assert maximum == (2**(t//2)-1)*(2**((t+1)//2)-1)


def six_images(k):
    field = fq_default_ctx(2, k)
    ring = fq_default_poly_ctx(field)
    order = 2**k-1
    exps = [order//q for q in factors(order, primes_up_to(1 << (k//2)))]
    seen = set()
    successful = []
    for i in range(2, 2**k):
        if i in seen:
            continue
        x = field([(i >> j) & 1 for j in range(k)])
        a = x
        for _ in range(k):
            seen.add(sum(int(c) << j for j, c in enumerate(a.to_list())))
            a *= a
        # Up to inverses the six images are x, x+1 and x/(x+1).
        if any(u**e == 1 for u in (x, x+1, x/(x+1)) for e in exps):
            continue
        poly = ring.one()
        a = x
        for _ in range(k):
            poly *= ring.gen()+ring([a])
            a = a*a
        coeffs = poly.coeffs()
        assert all(c == 0 or c == 1 for c in coeffs)
        mask = sum((c == 1) << j for j, c in enumerate(coeffs))
        assert 2**k < mask < 2**(k+1) and mask & 1
        successful.append(mask)
    assert len(seen) == 2**k-2 and len(set(successful)) == len(successful)
    r = k//4
    worst = len(successful)
    columns = [sum(((mask >> j) & 1) << i for i, mask in enumerate(successful))
               for j in range(1, k)]
    for positions in combinations(columns, r):
        subsets = [(1 << len(successful))-1]
        for bits in positions:
            subsets = [v & b for v in subsets for b in (bits, ~bits)]
        worst = min(worst, min(v.bit_count() for v in subsets))
    return len(successful), comb(k-1, r)*2**r, worst, min(map(int.bit_count, successful))


if __name__ == '__main__':
    constants()
    table = [(12, 1320, 0, 5), (630, 1760, 64, 5), (228, 2288, 15, 5),
             (1200, 2912, 123, 3), (324, 21840, 2, 5), (7710, 29120, 416, 3)]
    for k, expected in enumerate(table, 12):
        result = six_images(k)
        assert result == expected
        print(k, result, flush=True)
