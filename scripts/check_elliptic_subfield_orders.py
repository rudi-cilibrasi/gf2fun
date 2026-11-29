#!/usr/bin/env python3
"""Check separate norm and norm-one bounds for the elliptic pentanomials."""

from fractions import Fraction
from math import gcd, prod

from flint import arb, ctx, fmpz, nmod_poly

from check_elliptic_pentanomial_order import check_integer_order, coprime_pairs
from check_elliptic_quotient_counts import norm_counts


# Numerators of the two local series. Their denominators are (1-t^step)^2.
SERIES = {"norm": ((1, 2, 2, 8, 2, 2, 1), 3), "relative": ((1, 4, 1), 1)}


def shell(component, j):
    if j == 0:
        return 1
    if component == "relative":
        return 6*j
    k, remainder = divmod(j, 3)
    return 4*k + 2 if remainder else 10*k


def check_local_series():
    for component, (numerator, step) in SERIES.items():
        for j in range(16):
            direct = sum(
                max(abs(a), abs(b), abs(a+b)) == j
                for a in range(-j, j+1) for b in range(-j, j+1)
                if component == "relative" or b % 3 == 0
            )
            coefficient = sum(c*(1+(j-i)//step) for i, c in enumerate(numerator)
                              if i <= j and (j-i) % step == 0)
            assert direct == shell(component, j) == coefficient


def height_sum_mod(component, limit, counts, p):
    """Euler product of the local height series using its logarithmic derivative."""
    numerator, step = SERIES[component]
    # For P(t)=product(1-alpha*t), t*P'/P has coefficients -sum(alpha^j).
    powers = [0]
    coefficients = [0]
    for j in range(1, limit//min(counts)+1):
        power = -(j*numerator[j] if j < len(numerator) else 0)
        power -= sum(numerator[i]*powers[j-i] for i in range(1, min(j, len(numerator))))
        powers.append(power % p)
        coefficients.append((2*step*(j % step == 0)-power) % p)
    derivative = [0]*limit
    for norm, count in counts.items():
        for j in range(1, limit//norm+1):
            derivative[j*norm-1] += norm*count*coefficients[j]
    logarithm = nmod_poly(derivative, p).integral()
    series = nmod_poly([1], p)
    precision = 1
    while precision <= limit:
        precision = min(2*precision, limit+1)
        dlog = series.derivative().mul_low(series.inverse_series_trunc(precision-1), precision-1)
        series = series.mul_low(1+logarithm.truncate(precision)-dlog.integral(), precision)
    return sum(map(int, series)) % p


def check_small_series():
    limit = 110
    counts = norm_counts(limit)
    for component in SERIES:
        coefficients = [1]+[0]*limit
        for norm, count in counts.items():
            for _ in range(count):
                updated = coefficients.copy()
                for j in range(1, limit//norm+1):
                    for i in range(limit+1-j*norm):
                        updated[i+j*norm] += shell(component, j)*coefficients[i]
                coefficients = updated
        assert sum(coefficients) % 65537 == height_sum_mod(component, limit, counts, 65537)


def check_degree_262146():
    n = 2**18+2
    primes = (2, 3, 43691)
    assert prod(primes) == n and all(fmpz(p).is_prime() for p in primes)
    assert pow(2, n, n+1) == 1 and all(gcd(pow(2, n//p, n+1)-1, n+1) == 1 for p in primes)
    index = gcd(n, pow(2, n, n)-1)
    assert index == 3
    limit = (n-1)//4
    counts = norm_counts(limit)
    p, modulus = 2**30, 1
    residues = dict.fromkeys(SERIES, 0)
    for _ in range(32):
        p += 1
        while not fmpz(p).is_prime():
            p += 1
        for component in SERIES:
            value = height_sum_mod(component, limit, counts, p)
            residues[component] += modulus*((value-residues[component])*pow(modulus, -1, p) % p)
        modulus *= p
    # The true counts are nonnegative, hence at least their canonical residues.
    count = (residues["norm"]+index-1)//index
    values = count, residues["relative"], count*residues["relative"]
    result = tuple(v.bit_length()-1 for v in values)
    print(f"degree {n} lower binary logarithms (norm, relative, whole) = {result}")
    assert result == (717, 912, 1630)
    assert all(v > 2**b for v, b in zip(values, result))


def bin_bound(component, temperature):
    """Count orientations with prescribed shell frequencies in each Eisenstein bin."""
    limit = 2**82
    max_height, precision, denominator = 100, 65536, 16
    previous_count = previous_sum = 0
    mean = Fraction()
    bits = arb(0)
    for i in range(1, 4*denominator+1):
        count_to, sum_to = coprime_pairs(i*2**21//denominator)
        count, norm_sum = count_to-previous_count, sum_to-previous_sum
        previous_count, previous_sum = count_to, sum_to
        exponent = -arb(temperature)*i*i/(100*denominator**2)
        base = int((precision*exponent.exp()+arb(1)/2).floor().unique_fmpz())
        coeff = [shell(component, j) for j in range(max_height+1)]
        weights = [c*base**j*precision**(max_height-j) for j, c in enumerate(coeff)]
        mass = sum(weights)
        visits = [count*w//mass for w in weights]
        visits[0] += count-sum(visits)
        mean += Fraction(norm_sum*sum(j*v for j, v in enumerate(visits)), count)
        bits += (arb(count+1).lgamma()-sum(arb(v+1).lgamma() for v in visits if v)
                 +sum(v*arb(c).log() for c, v in zip(coeff, visits) if v and c != 1))/arb(2).log()
    # Markov guarantees at least this fraction of all assignments has weight <= limit.
    kept = 1-mean/(limit+1)
    assert kept > 0
    return bits+(arb(kept.numerator)/kept.denominator).log()/arb(2).log()


def check_constant():
    # Right-endpoint sums give rigorous lower bounds for this decreasing integrand.
    n = 2048
    ratio = (-arb(1)/n).exp()
    y, total = arb(1), arb(0)
    for _ in range(30*n):
        y *= ratio
        p = 1+2*y+2*y*y+8*y**3+2*y**4+2*y**5+y**6
        total += (p/(1-y**3)**2).log()
    density = arb(3).sqrt()/(2*arb.pi())
    norm = (density*total/n).sqrt()/arb(2).log()
    relative_integral = arb.pi()**2/2+arb(2).acosh()**2/2
    relative = (density*relative_integral).sqrt()/arb(2).log()
    assert norm > arb(14427)/10000 and relative > arb(18245)/10000
    assert norm+relative > arb(32672)/10000
    print("asymptotic lower constants exceed 1.4427, 1.8245, and 3.2672")


def main():
    ctx.prec = 128
    check_local_series()
    check_small_series()
    check_constant()
    check_degree_262146()
    index = check_integer_order(2**84+2)
    assert index == 3
    norm = bin_bound("norm", 154)-arb(index).log()/arb(2).log()
    relative = bin_bound("relative", 196)
    values = norm, relative, norm+relative
    floors = tuple(int(x.floor().unique_fmpz()) for x in values)
    assert floors == (6261870072856, 7935431709215, 14197301782072)
    assert all(x > b for x, b in zip(values, floors))
    print("degree 2^84+2 lower binary logarithms (norm, relative, whole) =", floors)


if __name__ == "__main__":
    main()
