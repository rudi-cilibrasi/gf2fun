"""Certify lower densities for a pentanomial factor of large degree and order."""

from fractions import Fraction
from math import ceil, factorial, floor

from flint import fmpz_poly


GRID = 7200
SCALE = 2**36
LIMIT = 30


def log_bounds(i):
    """Integer bounds for SCALE times log((i+1)/i)."""
    u = Fraction(1, 2*i+1)
    lower = 2*sum(u**j/j for j in range(1, 26, 2))
    upper = lower + 2*u**27/(27*(1-u*u))
    return floor(lower*SCALE), ceil(upper*SCALE)


def lower_density(denominator):
    a, b = Fraction(2, denominator), Fraction(1, 6)
    if (a*GRID).denominator != 1 or (b*GRID).denominator != 1:
        raise ValueError("the prime interval must have grid endpoints")
    start = int(a*GRID)
    lower = [0]*start
    upper = [0]*start
    for i in range(start, int(b*GRID)):
        lo, hi = log_bounds(i)
        lower.append(lo)
        upper.append(hi)
    lower_bins, upper_bins = fmpz_poly(lower), fmpz_poly(upper)
    lower_power = upper_power = fmpz_poly([1])
    bound = Fraction(0)
    for j in range(1, LIMIT+1):
        lower_power = lower_power.mul_low(lower_bins, GRID+1)
        upper_power = upper_power.mul_low(upper_bins, GRID+1)
        if j % 2:
            mass = int(sum(lower_power.truncate(GRID-j+1).coeffs()))
        else:
            mass = -int(sum(upper_power.coeffs()))
        bound += Fraction(mass, SCALE**j*factorial(j))
    return bound


if __name__ == "__main__":
    for denominator, minimum in ((25, 5200), (180, 9333), (4800, 9974)):
        bound = lower_density(denominator)
        if bound <= Fraction(minimum, 10000):
            raise ArithmeticError(f"insufficient density for degree exponent 1/{denominator}")
        scaled = int(bound*10**9)
        print(f"Degree exponent 1/{denominator}: lower density exceeds {scaled}/1000000000.")
