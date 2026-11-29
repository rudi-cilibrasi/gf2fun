"""Verify a primitive-factor degree above 2^101 at polynomial degree 2^1229-1."""

from fractions import Fraction
from math import gcd, prod

from check_gao_vanstone import small_prime
from check_scalar_order_bound import pow_poly, primes_through, remainder


def divisors_from_primes(factors):
    divisors = [1]
    for prime, multiplicity in factors:
        divisors = [value * prime**i for value in divisors for i in range(multiplicity + 1)]
    return divisors


def main():
    k, h, u, d = 1229, 404, 17, 91
    root_count = 1 << h
    period = (1 << d) - 1
    factors = (127, 911, 8191, 112901153, 23140471537)
    assert prod(factors) == period and all(small_prime(p) for p in factors)

    factor = 0xa42b15d85d8f3e69aec7669
    assert factor.bit_length() == d + 1
    assert pow_poly(2, period, factor) == 1
    assert all(pow_poly(2, period // p, factor) != 1 for p in factors)
    # The resulting 2^d-1 powers exhaust the nonzero residues; the quotient is a field.
    feedback = (1 << (u + h)) | (1 << u) | 1
    assert remainder(feedback, factor) == 0
    taps = feedback ^ (feedback << h) ^ (feedback << (2*h))
    assert taps == sum(1 << i for i in (0, u, h, 2*h, k))
    assert gcd((1 << k) - 1, (1 << (2*h)) - 1, (1 << h) - 1, (1 << u) - 1) == 1

    assert gcd(3*h, period) == 1
    degree = 3*h*period
    assert degree == 3000766655227761786355477117764 and degree > 1 << 101
    degree_factors = [(2, 2), (3, 1), (101, 1), *((p, 1) for p in factors)]
    assert prod(p**e for p, e in degree_factors) == degree
    assert all(small_prime(p) for p, _ in degree_factors)

    cutoff = 20000
    small = [p for p in primes_through(cutoff) if pow(2, degree, p) == 1]
    small_sum = sum(Fraction(1, p) for p in small)
    large_sum = sum(min(Fraction(s, 14*cutoff), Fraction(s.bit_length(), s))
                    for s in divisors_from_primes(degree_factors))
    assert small_sum < Fraction(760219, 10**6)
    assert large_sum < Fraction(51228, 10**6)
    error = Fraction(degree*(degree // h), 1 << (h//2))
    fraction = 1 - small_sum - large_sum - error
    assert fraction > Fraction(185, 1000)
    assert period * (root_count - 1) * root_count * fraction > 1 << 896
    print(f"At degree 2^{k}-1 the pentanomial has more than 2^896 primitive roots")
    print(f"of binary degree {degree}.")
    print(f"Small-prime sum {float(small_sum):.9f}, tail bound {float(large_sum):.9f}, "
          f"line error {float(error):.9f}.")


if __name__ == "__main__":
    main()
