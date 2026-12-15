"""Verify the elliptic point attached to the shift-six genus-one curve."""
from math import gcd, prod

from check_1229_grid24 import require
from check_1229_quadratic_elliptic_cardinalities import SMALL_E0, cardinalities, PRIME_FLOOR
from check_degree_1229 import GROUP, check_known_order
from check_factor_base import irreducible, modulus, polynomial

F = modulus(1229, (189, 646, 914))
R = polynomial(2)
X = R**63


def twice(point):
    a, b = point
    c, d = (a+b)**2 % F, a*b % F
    return c*c % F, d*d % F


def add(left, right):
    """Projective abscissa of the sum when the difference has abscissa X."""
    a, b = left
    c, d = right
    m, n = a*d % F, b*c % F
    k = (m+n)**2 % F
    return (m*n+X*k) % F, k


def multiple(k):
    left, right = (polynomial(1), polynomial(0)), (X, polynomial(1))
    for bit in bin(k)[2:]:
        if bit == '0':
            left, right = twice(left), add(left, right)
        else:
            left, right = add(left, right), twice(right)
    require(any(left), "invalid projective coordinates")
    return left


def main():
    require(irreducible(F) and gcd(GROUP, 63*457) == 1, "field")
    check_known_order(F)
    v = R.pow_mod(GROUP-457, F)
    require(((1+X**3)*v**2+X**3*v+1+X**5) % F == 0, "plane")
    w = ((1+X**3)*v+1)*X.pow_mod(GROUP-3, F) % F + X
    y = (X*w+1) % F
    require((y*y+X*y+X**3+1) % F == 0, "ordinary point")
    n, _ = cardinalities()
    l = prod(SMALL_E0)
    require(n % l == 0 and gcd(l, n//l) == gcd(n, GROUP) == 1, "group components")
    require(multiple(n//4)[0] == 0 and multiple(n//2)[1] == 0, "two-part")
    for p in set(SMALL_E0)-{2}:
        require(multiple(n//p)[1] != 0, "odd component")
    require(multiple(l)[1] != 0 and l//2*PRIME_FLOOR > 2**120, "point bound")
    print("Elliptic order has known component", l//2, "and exceeds 2^120.")


if __name__ == "__main__":
    main()
