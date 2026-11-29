"""Verify explicit primitive factors of Frobenius lifts and the orders of their cubed roots."""

from math import gcd

from flint import fmpz

from check_factor_base import irreducible, polynomial


def check_case(n, tap, mask, order):
    x = polynomial(2)
    h = polynomial(mask)
    if not irreducible(h) or h.degree() != 21 or (x**n + x**tap + 1) % h != 0:
        raise ArithmeticError("the stated factor fails polynomial division or irreducibility")
    if x.pow_mod(order, h) != 1 or any(x.pow_mod(order//int(p), h) == 1 for p, _ in fmpz(order).factor()):
        raise ArithmeticError("incorrect root order")
    support = (0, tap, n)
    same = next((a, b) for a in support for b in support if b > a and (b-a) % 3 == 0)
    t, end = same
    u = (end-t)//3
    singleton, = set(support) - set(same)
    taps = sorted({singleton, t, t+u, t+2*u, end})
    f = sum((x**i for i in taps), polynomial(0))
    if len(taps) != 5 or f.gcd(f.derivative()) != 1 or f.compose_mod(x**3, h) != 0:
        raise ArithmeticError("incorrect squarefree pentanomial image")
    if gcd(order, 3) != 1:
        raise ArithmeticError("cubing lost multiplicative order")
    print(f"degree {n}, factor degree {h.degree()}, order {order}, cubed support {taps}")


def check_power_of_two(a, b, degree, expected):
    x = polynomial(2)
    n = 2**(a+b)
    f = x**n + x**(2**a) + x**(2**b) + x + 1
    order = 2**degree-1
    primes = [int(p) for p, _ in fmpz(order).factor()]
    count = 0
    for h, multiplicity in f.factor()[1]:
        if multiplicity != 1:
            raise ArithmeticError("the affine polynomial has a repeated factor")
        if h.degree() == degree and all(x.pow_mod(order//p, h) != 1 for p in primes):
            count += 1
    if count != expected:
        raise ArithmeticError(f"incorrect primitive factor count at degree {n}")
    print(f"degree {n} has {count} primitive factors of degree {degree}")


if __name__ == "__main__":
    check_case(73, 1, 0x22b1e9, (8**7-1)//7)
    check_case(511, 7, 0x202067, 8**7-1)
    check_power_of_two(5, 3, 60, 1)
    check_power_of_two(5, 6, 60, 10)
    check_power_of_two(7, 5, 140, 13)
