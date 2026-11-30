"""Check the conductor fibres and literal quadratic norm lifts for the elliptic octic.

Run with CPython 3.11, python-flint 0.9.0, NumPy and SymPy. The only inputs
are the public factor-base exponents, octic pencil receipt and relative primes.
"""

import json
from collections import Counter
from math import gcd, prod

from flint import fq_default_ctx

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_elliptic_primitive_lifts import add, bar, inv, mul, sqr
from check_1229_factor_base_orders import read_table
from check_1229_hermitian_descent import (
    F, H0, H1, Q, T, binary_factors, coefficient_norm, element, scalar_groups,
)
from check_1229_octic_torus_reduction import ARCHIVE, encode
from check_1229_toric_monomial_graphs import extension_power
from check_degree_1229 import GROUP
from check_factor_base import DATA, irreducible
from check_three_point_sparse_pullbacks import mask_polynomial, require
from period_coordinate import mask_of


OCTIC = 0x15F
DEGREE_FORTY = 0x109D73A6273


def binary_norm(poly):
    return mask_of(coefficient_norm(poly, 2))


def conductor_fibres(u, v, omega, receipt):
    torus, _ = scalar_groups()
    labels = set()
    for j, xi in enumerate(torus):
        order = (Q+1)//gcd(j, Q+1)
        if order in (25, 41, 205, 1025) and (F.one()/(xi+omega**2)).trace():
            labels.add(j)

    counts = Counter((Q+1)//gcd(j, Q+1) for j in labels)
    require(counts == {25: 10, 41: 30, 205: 80, 1025: 360}, "wrong conductor split")
    remaining = set(labels)
    masks = set()
    while remaining:
        j = min(remaining)
        orbit = {j*4**i % (Q+1) for i in range(10)}
        require(len(orbit) == 10 and orbit <= remaining, "wrong constant-field orbit")
        remaining -= orbit
        norm = coefficient_norm(u+torus[j]*v, 20)
        mask = mask_of(norm)
        require(norm.degree() == 40 and irreducible(norm) and mask not in masks,
                "the label did not recover a distinct degree-forty mask")
        if (Q+1)//gcd(j, Q+1) == 25:
            require(mask == DEGREE_FORTY, "wrong order-25 mask")
        masks.add(mask)
    require(len(masks) == 48 and encode(masks) == receipt["summary"]["elliptic"]["sha256"],
            "the recovered masks disagree with the octic pencil")

    for order, expected in ((5, [41, 164]), (25, []), (41, []), (205, [])):
        step = (Q+1)//order
        cosets = [a for a in range(step) if all(a+i*step in labels for i in range(order))]
        require(cosets == expected, "wrong complete torus cosets")
    require(all(any((j+h) % (Q+1) not in labels for j in labels)
                for h in range(1, Q+1)), "nontrivial multiplicative stabilizer")


def dickson(trace, exponent):
    zero = (trace[0]*0, trace[1]*0)
    current, following = zero, trace
    for digit in bin(exponent)[2:]:
        odd = add(mul(current, following), trace)
        if digit == "1":
            current, following = odd, sqr(following)
        else:
            current, following = sqr(current), odd
    return current


def quartic_projection(trace, primes):
    """Test Y/bar(Y) in the top quadratic circle using its trace in H F4."""
    zero = (trace[0]*0, trace[1]*0)
    order = prod(primes)
    require(dickson(trace, order) == zero and all(dickson(trace, order//p) != zero for p in primes),
            "incomplete projection to the quartic circle")


def check():
    receipt = json.loads(ARCHIVE.read_text())
    require(receipt["pencils"][4] == [0, 1, 810475, 810474, 1, 810474, 1],
            "incorrect reference pencil")
    omega = element(810474)
    u = omega**2*(T*T+T+omega)
    v = T+omega**2
    h = omega**2*T+omega
    require(omega**2+omega == 1 and u*h == v*(h*h+omega**2*h+1),
            "shifted circle coordinate")
    conductor_fibres(u, v, omega, receipt)
    xi = next(t for t in scalar_groups()[0] if t**5 == 1 and t+t**4 == omega**2)
    require(xi*(u**5+xi*v**5) == u*(xi**4*(u+xi*v))**4+v**4*(u+xi**2*v),
            "incorrect affine equation between the two lifted targets")

    modulus, _ = read_table()
    H = fq_default_ctx(modulus=mask_polynomial(modulus), fq_type="FQ_NMOD")
    g = H.gen()
    zero, one = H.zero(), H.one()
    unit, w, wc = (one, zero), (zero, one), (one, one)
    U, V = mul(wc, (g*g+g, one)), (g+one, one)
    r = mul(U, inv(V))
    base = full_logarithms()
    relative = json.loads((DATA/"degree-2458-projective-orders.json").read_text())["relative_primes"]
    require(len(set(relative)) == 4 and prod(relative) == GROUP+2, "relative factorization")
    upper = json.loads((DATA/"degree-4916-relative-orders.json").read_text())["upper_aurifeuillian_factors"]
    lower = (1 << 1229)-(1 << 615)+1
    top_primes = [5, 833758517, lower//(5*833758517), *upper]
    require(len(set(top_primes)) == 10 and prod(top_primes) == (1 << 2458)+1,
            "quartic circle factorization")

    def evaluate(mask):
        return H([mask >> i & 1 for i in range(mask.bit_length())])

    def norm(value):
        answer = mul(value, bar(value))
        require(answer[1] == zero, "norm outside the binary field")
        return answer[0]

    def check_log(value, exponent):
        require(g**(exponent % GROUP) == norm(value) and gcd(exponent, GROUP) == 1,
                "wrong primitive base logarithm")

    def relative_index(value):
        toric = extension_power(value, GROUP)
        return prod(p for p in relative if extension_power(toric, (GROUP+2)//p) == unit)

    check_log(r, base[0x13]-base[7])
    check_log(add(r, unit), base[0x19]-base[7])
    require(relative_index(r) == 3 and relative_index(add(r, unit)) == 1,
            "orders of the coordinate and its translate")
    require(gcd(1025, GROUP*(GROUP+2)) == 1, "power 1025 is not invertible")
    top = add(unit, extension_power(r, Q+1))
    # The compact numerator is the Hermitian form at (H0,H1) and (T,1).
    h0, h1 = omega**2*H0+omega*H1, H1
    d0, n0 = h0*h1, (h0+h1)**2
    d1, n1 = h, (h+1)**2
    compact = (d0+n0)*d1 + (d0+omega*n0)*n1
    require(binary_factors(coefficient_norm(compact, 2)) == {0x13: 1, 0x12C319: 1},
            "wrong compact norm")
    check_log(top, Q*(base[0x13]+base[0x12C319])-4*Q*(base[2]+2*base[3])-(Q+1)*base[7])
    require(relative_index(top) == 1, "relative order of the circle translate")

    # The two normalized Dickson values have the same denominator pattern.
    for k, left, right, target in ((1, 0x13, 0x19, OCTIC),
                                    (5, 0x132D65, 0x13733B, DEGREE_FORTY)):
        a, b = u**k, v**k
        numerator, denominator = (a+b)**2, a*b
        x, y = extension_power(U, k), extension_power(V, k)
        n, d = sqr(add(x, y)), mul(x, y)
        anchor, lift = add(n, mul(w, d)), add(n, mul(wc, d))
        require(binary_factors(coefficient_norm(numerator+omega*denominator, 2)) ==
                {left: 1, right: 1} and binary_norm(numerator+omega**2*denominator) == target,
                "incorrect polynomial norm of the anchor or lift")
        require(norm(lift) == evaluate(target) and add(lift, anchor) == d,
                "incorrect literal target norm or translation")
        check_log(anchor, base[left]+base[right])
        check_log(d, k*(base[0x13]+base[7]))
        check_log(mul(anchor, inv(d)), base[left]+base[right]-k*(base[0x13]+base[7]))
        require(relative_index(anchor) == relative_index(lift) == 1,
                "incorrect relative order for a polynomial lift")
        require(relative_index(mul(anchor, inv(d))) == relative_index(mul(lift, inv(d))) == 1,
                "incorrect relative order for a normalized translate")
        # For xi^2+b*xi+1=0 and Y=x+xi*y, the trace of Y/bar(Y)
        # is (b*y)^2/N(Y), where N(Y) is the middle-field polynomial.
        for btrace, middle in ((w, anchor), (wc, lift)):
            quartic_projection(mul(sqr(mul(btrace, y)), inv(middle)), top_primes)
        # Multiplication by xi^4 at k=1 and by xi at k=5 can change
        # only the order-five component. The norms remain the same.
        shifted_trace = mul(wc, x) if k == 1 else add(mul(wc, x), mul(w, y))
        trace_ratio = mul(sqr(shifted_trace), inv(lift))
        require(dickson(trace_ratio, prod(top_primes)//5) != (zero, zero),
                "affine normalization lost the order-five component")
        if k == 1:
            constant_norm = mul(extension_power(V, 8), anchor)
            check_log(constant_norm, 8*base[7]+base[0x13]+base[0x19])
            require(relative_index(constant_norm) == 1, "affine offset lost a middle component")
            z = mul(n, inv(d))
            check_log(z, 2*base[0x19]-base[7]-base[0x13])
            check_log(add(z, unit), 2*base[2]+4*base[3]-base[0x13])
            require(relative_index(z) == relative_index(add(z, unit)) == 1,
                    "incorrect orders of the two remaining shifts")
            require(binary_norm(u**5+v**5) ==
                    mask_of(mask_polynomial(0x13)*mask_polynomial(0x19)**2*mask_polynomial(OCTIC)),
                    "wrong order-five norm identity")


if __name__ == "__main__":
    check()
    print("Verified 48 conductor fibres and two exact-index quartic lifts with primitive anchors.")
