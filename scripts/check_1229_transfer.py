"""Exact orbit moments by perturbation of the binary carry matrix."""
from fractions import Fraction
from itertools import product
from math import comb, prod

from flint import fmpz_poly as Poly

import check_1229_balanced_200 as base
from check_degree_1229 import N

FREQ = tuple(range(1, 1024, 2))
ZERO = (0,)*8
UNIT = [tuple(int(i == j) for i in range(8)) for j in range(8)]
HIGH = [u+(0,)*3 for u in base.HIGH] + [
    base.add(a, b) for a in [ZERO, UNIT[0], UNIT[4]] for b in UNIT[5:]]
LOW = [u+(0,)*3 for u in base.LOW]
MON = sorted({base.add(a, b) for a in HIGH for b in HIGH})


def multiply(f, g):
    a, b = f
    c, d = g
    return a*c-b*d, a*d+b*c


def inputs(v):
    rows = []
    for i, width in enumerate((1, 159, 159, 159, 1, 1023, 1023, 1023)):
        def coefficient(k, part):
            if not k % 2:
                return 0
            if i < 5:
                return v[k][i][part]
            return 10*v[k][i-4][part] if abs(k) > 159 else 0
        rows.append((width, tuple(Poly([coefficient(k, j) for k in range(-width, width+1)])
                                  for j in range(2))))
    return rows


def moments(v):
    return carry_moments(inputs(v), MON, N)


def carry_moments(rows, indices, degree):
    """Normalized moments for a downward-closed list of derivative indices."""
    zero = (0,)*len(rows)
    order = max(map(sum, indices))
    width = max(t for t, _ in rows)*order
    assert degree > (order+1)*width.bit_length()
    unit = (Poly([1]), Poly())
    # Values are derivatives at zero, not Taylor coefficients.
    powers = {zero: (0, unit)}
    vectors = {zero: (0, unit)}
    eigen = {zero: 1}
    answer = {zero: 1}
    for r in sorted(indices, key=sum)[1:]:
        i = next(j for j, k in enumerate(r) if k)
        q = tuple(x-int(j == i) for j, x in enumerate(r))
        a, f = powers[q]
        b, g = rows[i]
        size = a+b
        powers[r] = size, multiply(f, g)
        rhs = [Poly(), Poly()]
        total = 0
        for u in product(*(range(k+1) for k in r)):
            if u == zero:
                continue
            t = tuple(x-y for x, y in zip(r, u))
            ways = prod(map(comb, r, u))
            a, f = powers[u]
            b, g = vectors[t]
            for j, h in enumerate(multiply(f, g)):
                rhs[j] += (h*ways).left_shift(size-a-b)
                if t != zero:
                    rhs[j] -= (g[j].inflate(2)*(ways*eigen[u])).left_shift(size-2*b)
            if t != zero:
                total += ways*((degree+1)*sum(u)-sum(r))*eigen[u]*answer[t]
        # Downsample the exponential product before subtracting the
        # lower-order eigenvalue terms (which already use output carries).
        assert rhs[1][size] == 0
        eigen[r] = int(rhs[0][size])
        total, rem = divmod(total, sum(r))
        assert rem == 0
        answer[r] = degree*eigen[r]+total
        out = []
        for j in range(2):
            z = [rhs[j][size+2*k] for k in range(size//2+1)]
            z[0] = 0
            for k in range((len(z)-1)//2, 0, -1):
                z[k] += z[2*k]
            out.append(Poly([(-1)**j*x for x in z[:0:-1]]+z))
        vectors[r] = size//2, out
    return {r: Fraction(y, base.SCALE**sum(r)) for r, y in answer.items()}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    from check_1229_asymmetric import moments as original
    values = moments(base.vector(FREQ))
    print("Computed", len(values), "moments", flush=True)
    previous = original(FREQ[:80], 15529121, 30399, split=16, width=29)
    assert all(values[r+(0,)*3] == x for r, x in previous.items())
    print("Exact agreement on all", len(previous), "earlier moments")
