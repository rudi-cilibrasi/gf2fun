"""Verify families of degree-(2^m-1) pentanomials with common primitive factors."""

from math import gcd, lcm

from flint import fmpz

from check_factor_base import polynomial
from check_power_of_two_primitive_norms import primitive


def check_all_exponents(m):
    d = m-1
    q = 2**d
    x = polynomial(2)
    first = x**q+x+1
    second = x**(q-1)+x+1
    f = first*second
    if f != x**(2*q-1)+x**(q+1)+x**(q-1)+x**2+1 or f.gcd(f.derivative()) != 1:
        raise ArithmeticError("the trace-one factorization or squarefreeness failed")
    if not any(h.degree() == 2*d and primitive(x, 2*d, h) for h, _ in first.factor()[1]):
        raise ArithmeticError("no primitive quadratic-trace factor")
    feedback = x**d+x+1
    power = x % feedback
    period = 1
    while power != 1:
        power = power*x % feedback
        period += 1
    if period < d*(d-1)+1 or max(h.degree() for h, _ in second.factor()[1]) != period:
        raise ArithmeticError("the second factor has the wrong largest factor degree")
    other = x**(q+1)+x**q+1
    target = q*q+q+1
    plus = first*other
    if plus != x**(2*q+1)+x**(2*q)+x**(q+2)+x+1 or plus.gcd(plus.derivative()) != 1:
        raise ArithmeticError("degree above the power of two failed")
    primes = [int(p) for p, _ in fmpz(target).factor()]
    orders = []
    for h, _ in other.factor()[1]:
        if x.pow_mod(target, h) != 1:
            raise ArithmeticError("root outside the norm-one group")
        order = target
        for p in primes:
            while order % p == 0 and x.pow_mod(order//p, h) == 1:
                order //= p
        orders.append(order)
    if lcm(*orders) != target or (q > 4 and target not in orders):
        raise ArithmeticError("incorrect norm-one orders")


def check(a, b, expected_factors, expected_supports):
    m = a*b
    n = 2**m-1
    x = polynomial(2)
    linearized = x**(2**(a+b)) + x**(2**a) + x**(2**b) + x
    common = []
    for f, exponent in linearized.factor()[1]:
        if exponent != 1:
            raise ArithmeticError("the linearized polynomial has a repeated root")
        if f.degree() == 2*m and primitive(x, 2*m, f) and x.pow_mod(2**m, f) == x+1:
            common.append(f)
    if len(common) != expected_factors:
        raise ArithmeticError("unexpected number of common primitive factors")

    supports = set()
    for u in range(a, m, a):
        for v in range(b, m-u+1, b):
            for t in range(m-u-v+1):
                taps = tuple(sorted((1 << t)*((1 << d)-1)-1 for d in (u, v, u+v)))
                if (not 0 < taps[0] < taps[1] < taps[2] < n or taps in supports
                        or gcd(n, *taps) != 1 or any(tap % 2 != (t > 0) for tap in taps)):
                    raise ArithmeticError(f"invalid or duplicated support {taps}")
                supports.add(taps)
                for f in common:
                    remainder = x.pow_mod(n, f)+1
                    for tap in taps:
                        remainder += x.pow_mod(tap, f)
                    if remainder:
                        raise ArithmeticError(f"support {taps} fails on {f}")
    formula, residue = divmod((a-1)*(b-1)*(2*m-a-b+5), 12)
    if residue or len(supports) != formula or formula != expected_supports:
        raise ArithmeticError("support count disagrees with the gap formula")
    print(f"Degree {n}: {formula} pentanomials, {len(common)} common primitive"
          f" factors, degree {2*m}, root order {n*(n+2)}.")


if __name__ == "__main__":
    for exponent in range(3, 13):
        check_all_exponents(exponent)
    print("Verified the trace-one factor and the feedback period for exponents 3 through 12.")
    check(5, 3, 1, 18)
    check(5, 6, 7, 90)
