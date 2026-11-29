"""Compute the Miller ratio in the function field of two small trace fibers.

Run with python-flint 0.9.0. No elliptic-curve or pairing routine is used.
"""

from flint import fq_default_ctx, fq_default_poly_ctx


def check(degree):
    q = 2**degree
    field = fq_default_ctx(2, 2 * degree, "w")
    ring = fq_default_poly_ctx(field)
    omega = field.gen() ** ((q * q - 1) // 3)
    t = field.gen() ** (q + 1)
    assert t**q == t and t**3 != 1 and omega**2 + omega == 1

    u = ring.gen()
    root = t ** (q // 2)
    c = 1 + t * root
    x = (u**2 + u + ring([t**3])) * (t**2 + root).inverse()
    rhs = x**3 + ring([omega])
    zero, one = ring.zero(), ring.one()

    # Pairs (a,b) represent a+bY, where Y^2+Y=x^3+omega.
    def add(a, b):
        return a[0] + b[0], a[1] + b[1]

    def multiply(a, b):
        product = a[1] * b[1]
        return a[0] * b[0] + rhs * product, a[0] * b[1] + a[1] * b[0] + product

    def square(a):
        high = a[1] ** 2
        return a[0] ** 2 + rhs * high, high

    def double(point):
        return square(square(point[0])), square(square(point[1]))

    def tangent(point, other):
        return add(add(other[1], point[1]), multiply(square(point[0]), add(other[0], point[0])))

    P = ((x, zero), (zero, one))
    Q = ((x + ring([t]), zero), (u + x * root, one))
    left, right = P, Q
    num = den = (one, zero)
    for _ in range(degree):
        left2, right2 = double(left), double(right)
        num = multiply(square(num), multiply(tangent(left, Q), add(right2[0], P[0])))
        den = multiply(square(den), multiply(tangent(right, P), add(left2[0], Q[0])))
        left, right = left2, right2

    conjugate = den[0] + den[1], den[1]
    num, den = multiply(num, conjugate), multiply(den, conjugate)
    assert num[1].is_zero() and den[1].is_zero()
    common = num[0].gcd(den[0])
    numerator, denominator = num[0] // common, den[0] // common
    common_lead = denominator.leading_coefficient().inverse()
    numerator, denominator = numerator * common_lead, denominator * common_lead
    assert numerator.degree() == denominator.degree() == q * q // 2
    assert numerator == denominator.compose(u + 1)
    assert numerator * denominator == u ** (q * q) + u + ring([c])
    assert numerator.gcd(denominator) == one

    # Independently cut out the Frobenius graph from its two equations.
    support = numerator * denominator
    summand = rhs
    graph_equation = u + x * root
    for _ in range(2 * degree):
        graph_equation += summand
        summand = summand.pow_mod(2, support)
    assert support.gcd(graph_equation) == denominator

    # Recover D_t without assuming that the quotient under U -> U+c exists.
    v = u**2 + u * c
    remainder = denominator
    coefficients = []
    while not remainder.is_zero():
        remainder, constant = divmod(remainder, v)
        assert constant.degree() <= 0
        coefficient = constant[0]
        assert coefficient**q == coefficient
        coefficients.append(coefficient)
    reduced = ring(coefficients)
    assert reduced.degree() == q * q // 4 and reduced.compose(v) == denominator
    print(f"Degree {degree}: pole polynomial degree {denominator.degree()}, "
          f"norm-coordinate degree {reduced.degree()}.", flush=True)


if __name__ == "__main__":
    for degree in (3, 5):
        check(degree)
