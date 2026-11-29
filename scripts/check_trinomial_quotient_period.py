"""Check exact sparse quotient periods and their quotient-root polynomial."""

import argparse
from math import gcd, lcm

from check_factor_base import modulus, polynomial
from check_ore_lifts import order_index
from make_witnesses import mersenne_factors


X = polynomial(2)


def period(f):
    result = 1
    for factor, multiplicity in f.factor()[1]:
        if multiplicity != 1:
            raise ArithmeticError(f"repeated factor of {f}")
        d = factor.degree()
        support = tuple(i for i in range(d + 1) if factor[i])
        index = order_index(support, mersenne_factors(d))
        result = lcm(result, ((1 << d) - 1) // index)
    return result


def check_trinomial(n, a):
    t = modulus(n, (a,))
    h = period(t)
    area = a * (n - a)
    lower = n * (n - 1) + 1 + n * (area // n)
    correction = n + area % n if n % 2 else (n & -n)
    lower = max(lower, n*(n-1) + 1 + 2*area - correction)
    if h < lower or (1 < a < n - 1 and h < n * n + 1):
        raise ArithmeticError(f"period {h} below the claimed bound at {(n, a)}")
    quotient_numerator = (1 + X**n)**n + X**area * (1 + X**a)**a * (1 + X**(n-a))**(n-a)
    ratios, rem = divmod(quotient_numerator, (1 + X)**n)
    if rem or ratios.degree() != n * (n - 1) or ratios(1) != 1:
        raise ArithmeticError(f"wrong quotient-root polynomial at {(n, a)}")
    if ratios.gcd(ratios.derivative()) != 1 or X.pow_mod(h, ratios) != 1:
        raise ArithmeticError(f"quotient-root separability or order failed at {(n, a)}")
    return h


def check_midpoint(n, a, h):
    support = (0, a, n)
    b, t, end = next((b, min(j, k), max(j, k))
                     for b in support for j in support for k in support
                     if len({b, j, k}) == 3 and (j-k) % 3 == 0)
    u = (end - t) // 3
    cube_taps = sorted({t, t+u, t+2*u, end, b})
    if len(cube_taps) != 5 or cube_taps[0] != 0 or cube_taps[-1] != n:
        raise ArithmeticError(f"invalid midpoint support {cube_taps}")
    f = modulus(n, cube_taps[1:-1])
    if period(f) != h // gcd(h, 3):
        raise ArithmeticError(f"incorrect cube-image period at {(n, a)}")
    if ((n+1) & n) == 0 and h % 3 == 0:
        raise ArithmeticError(f"cubing lost order in Mersenne degree {n}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=32)
    args = parser.parse_args()
    checked = midpoints = 0
    for n in range(2, args.through + 1):
        midpoint = n // 2 if n % 2 else n // 2 - (1 if n % 4 == 0 else 2)
        for a in range(1, n):
            if gcd(n, a) == 1:
                h = check_trinomial(n, a)
                checked += 1
                if n >= 6 and a == midpoint:
                    check_midpoint(n, a, h)
                    midpoints += 1
    print(f"Verified {checked} normalized trinomials and {midpoints} squarefree midpoint pentanomials.")
