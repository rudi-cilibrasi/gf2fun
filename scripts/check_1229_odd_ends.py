"""Verify the ten-odd-term bound using rational arithmetic and dyadic square-root bounds."""
from fractions import Fraction
from math import comb, isqrt


def sqrt_up(value, scale=1 << 40):
    square = (value.numerator * scale**2 + value.denominator - 1) // value.denominator
    floor = isqrt(square)
    return Fraction(floor + (floor**2 < square), scale)


def binomial_cdf(n, k):
    return Fraction(sum(comb(n, i) for i in range(min(k, n) + 1)), 2**n)


def check():
    n, g, ell = 1229, 597, 5
    density = binomial_cdf(ell, 2)
    previous = density**2
    mass = density
    for i in range(1, ell + 1):
        energy = sum(binomial_cdf(ell-i, 2-j)**2 * Fraction(comb(i, j), 2**i)
                     for j in range(i+1))
        mass += sqrt_up((energy - previous) * (1 << (2*i-1)))
        previous = energy
    if previous != density or mass >= 12:
        raise ArithmeticError("incorrect Fourier mass")

    # One odd term is compulsory. The five selected slots and twelve
    # unobserved slots are free. A heavy pattern has at least ten free ones.
    heavy = sum(Fraction(comb(ell,j)*comb(12,k),2**17)
                for j in range(3) for k in range(13) if j+k >= 10)
    group = 2**n-1
    root_bound = isqrt(2**n)+1
    normalization = Fraction(2**g,group)
    field = (2*g-1+2*ell)*mass*root_bound*normalization
    subgroups = Fraction(1,20000)+17*(2*g-1)*root_bound*normalization
    level = 307
    sieve = Fraction(n*2**(n-1),group) * heavy / (1+Fraction(level,2))
    score = density-field-subgroups-sieve
    polynomials = score*group/(2**g*n)
    if polynomials < 2**616:
        raise ArithmeticError("insufficient number of primitive polynomials")
    even_tail = sum(comb(614,j) for j in range(350,615))
    joint = polynomials - 16 * (2**12 // 4) * even_tail
    if joint <= 2**613:
        raise ArithmeticError("insufficient joint count")
    print(f"Fourier mass at most {float(mass):.9f}, normalized light primitive count at least {float(score):.9f}.")
    print("More than 2^616 primitive polynomials have at most ten odd terms.")
    print("More than 2^613 also have at most 359 terms in total.")


if __name__ == "__main__":
    check()
