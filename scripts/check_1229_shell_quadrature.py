"""Verify a positive degree-60 quadrature for the weight-299 shell."""

from fractions import Fraction
from math import comb, isqrt, prod

from check_1229_weight_299 import D, FREQUENCY, LEVEL, N, autocorrelation, krawtchouk_row


NODES = (
    203, 205, 215, 217, 225, 227, 235, 237, 243, 245, 251, 253, 259, 261,
    267, 269, 275, 277, 283, 285, 291, 293, 299, 307, 309, 319, 321, 331,
    333, 345, 347, 359, 361, 373, 375, 385, 387, 399, 401, 411, 413, 423,
    425, 433, 435, 441, 443, 449, 451, 457, 459, 465, 467, 475, 477, 485,
    487, 495, 497, 507, 509,
)


def odd_shell_numerators():
    free = N - 1 - 2*D
    counts = {}
    for i in range(D+1):
        row = krawtchouk_row(D, i, len(FREQUENCY)-1)
        weight = comb(D, i)*sum(g*k for g, k in zip(FREQUENCY, row, strict=True))**2
        for j in range(1-i%2, free+1, 2):
            w = 2+i+j
            counts[w] = counts.get(w, 0) + weight*comb(free, j)
    return counts


def quadrature(counts):
    if len(set(NODES)) != 61 or set(NODES) - counts.keys():
        raise ArithmeticError("invalid quadrature support")
    mass = sum(counts.values())
    # The common nodal polynomial vanishes at every interpolation node.
    outside = [(w, v*prod(w-t for t in NODES)) for w, v in counts.items() if w not in NODES]
    weights = {}
    for t in NODES:
        derivative = prod(t-u for u in NODES if u != t)
        moment = counts[t]*derivative + sum(v//(w-t) for w, v in outside)
        weights[t] = Fraction(moment, derivative*mass)
    if min(weights.values()) <= 0 or sum(weights.values()) != 1:
        raise ArithmeticError("the interpolation weights do not define a probability")
    return weights


def sieve_mass_upper(level):
    """Upper-bound sum 1/phi(D) using directed integer rounding."""
    scale = 2**80
    coefficients = [scale] + [0]*level
    irreducibles = [0]*(level+1)
    for d in range(1, level+1):
        proper = sum(i*irreducibles[i] for i in range(1, d) if d%i == 0)
        irreducibles[d] = (2**d-proper)//d
        if d == 1:
            continue
        old = coefficients.copy()
        for count in range(1, min(irreducibles[d], level//d)+1):
            choices = comb(irreducibles[d], count)
            denominator = (2**d-1)**count
            for i in range(d*count, level+1):
                numerator = old[i-d*count]*choices
                coefficients[i] += (numerator+denominator-1)//denominator
    return Fraction(sum(coefficients), scale)


def check():
    counts = odd_shell_numerators()
    mass = autocorrelation(D, FREQUENCY, 0)
    if sum(counts.values()) != mass*2**(N-2-D):
        raise ArithmeticError("incorrect mass on the odd shells")
    atom = quadrature(counts)[299]
    upper = sieve_mass_upper(LEVEL)
    if atom <= Fraction(215015, 10**6) or upper >= Fraction(57346, 1000):
        raise ArithmeticError("failed the quadrature or sieve bound")
    if N*atom/(4*upper) <= Fraction(1152, 1000):
        raise ArithmeticError("the principal charge is too small")
    group = 2**N-1
    peak = sum(comb(D, j)*g for j, g in enumerate(FREQUENCY))**2
    field_error = Fraction(2**D*(isqrt(group)+1)*2*D*peak, group*mass)
    if field_error >= Fraction(215, 100000):
        raise ArithmeticError("failed the upper bound for total field weight")
    print("All 61 interpolation weights are positive. The weight-299 atom exceeds 0.215015.")
    print("The normalized shell charge exceeds 1.152. The normalized field weight is below 1.00215.")


if __name__ == "__main__":
    check()
