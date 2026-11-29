"""Check the classification of mixed-parity binomials of odd outer degree."""

import csv
from math import gcd, prod

from flint import fmpz

from check_factor_base import DATA, irreducible, polynomial


def is_power_of_two(n):
    return n > 0 and n & (n - 1) == 0


def check_classification(max_inner=25, max_outer=13):
    outer_polynomials = []
    for k in range(3, max_outer + 1, 2):
        for middle in range(1 << (k - 1)):
            mask = (1 << k) | (middle << 1) | 1
            if irreducible(polynomial(mask)):
                exponents = [j for j in range(k + 1) if mask & (1 << j)]
                outer_polynomials.append((k, exponents))

    tested = sparse = irreducibles = 0
    for b in range(3, max_inner + 1):
        for a in range(2, b):
            if (b - a) % 2 == 0 or gcd(a, b) != 1:
                continue
            powers = [1]
            for _ in range(max_outer):
                powers.append((powers[-1] << a) ^ (powers[-1] << b))
            for k, exponents in outer_polynomials:
                tested += 1
                composed = 0
                for j in exponents:
                    composed ^= powers[j]
                if composed.bit_count() > 5:
                    continue
                sparse += 1
                if not irreducible(polynomial(composed)):
                    continue
                irreducibles += 1
                if len(exponents) != 3:
                    raise ArithmeticError((a, b, exponents))
                _, t, _ = exponents
                p = k - 1
                if not (is_power_of_two(t) and is_power_of_two(p)
                        and (a, b) in ((t, p + 1), (t - 1, p))):
                    raise ArithmeticError((a, b, exponents))
    print(f"Checked {tested} compositions. Sparse cases = {sparse}. "
          f"Sparse irreducible cases = {irreducibles}.")


def check_degree_81():
    x = polynomial(2)
    inner = x**8 + x**9
    outer = x**9 + x**8 + 1
    f = inner**9 + inner**8 + 1
    if f != x**81 + x**80 + x**73 + x**64 + 1 or not irreducible(f):
        raise ArithmeticError("invalid degree-81 example")
    if not irreducible(outer) or x.pow_mod(73, outer) != 1 or x % outer == 1:
        raise ArithmeticError("outer order is not 73")
    if x.pow_mod(((1 << 81) - 1) // 511, f) != inner:
        raise ArithmeticError("incorrect relative norm")
    print("The degree-81 polynomial is irreducible and its norm has order 73.")


def check_outer_cutoff():
    x = polynomial(2)
    eligible = {(j, i) for j in range(1, 21) for i in range(1, j + 1)
                if i not in (1, j) and 2*i not in (j, j+1)}
    covered = set()
    with (DATA / "mixed-binomial-outer-divisors.csv").open() as handle:
        for row in csv.DictReader(handle):
            q = polynomial(int(row["divisor_hex"], 16))
            if q.degree() != int(row["degree"]) or not irreducible(q):
                raise ArithmeticError("invalid outer divisor")
            powers = [x % q]
            for _ in range(20):
                powers.append(powers[-1].pow_mod(2, q))
            for j, i in eligible:
                if (q.degree() < (1 << j) + 1
                        and (x*powers[j] + powers[i] + 1) % q == 0):
                    covered.add((j, i))
    if eligible - covered != {(6, 5)} or len(covered) != 152:
        raise ArithmeticError("incorrect outer cutoff")
    inner = x**32 + x**65
    factor = polynomial(0x24ec50e61d3ba4a91)
    if factor.degree() != 65 or (inner**65 + inner**32 + 1) % factor != 0:
        raise ArithmeticError("missing degree-4225 obstruction")
    print("The divisor table excludes 152 outer pairs through j=20. "
          "The degree-65 outer polynomial is the sole remaining pair.")


def check_periodic_cases():
    x = polynomial(2)
    for b, divisor in ((3, x**3 + x + 1), (5, x**5 + x**3 + x**2 + x + 1)):
        h = x**2 + x**b
        f = h**b + h**2 + 1
        if f % divisor != 0:
            raise ArithmeticError(f"invalid periodic obstruction in degree {b*b}")
    for a, b, divisor in ((4, 9, x**9 + x**8 + x**7 + x**6 + x**2 + x + 1),
                          (3, 8, x**9 + x**5 + x**4 + x + 1)):
        h = x**a + x**b
        if (h**9 + h**4 + 1) % divisor != 0:
            raise ArithmeticError("invalid factor in the period-six case")
    print("All remaining small periodic cases have proper divisors.")


def check_small_outer_orders():
    x = polynomial(2)
    for j, i, order, primes in ((1, 1, 7, (7,)), (2, 1, 31, (31,)),
                                (3, 2, 511, (7, 73)), (3, 3, 73, (73,))):
        f = x**((1 << j) + 1) + x**(1 << i) + 1
        if (not irreducible(f) or x.pow_mod(order, f) != 1
                or any(x.pow_mod(order // p, f) == 1 for p in primes)):
            raise ArithmeticError("incorrect small outer order")


def check_degree_65():
    x = polynomial(2)
    outer = x**65 + x**32 + 1
    divisor = x**65 + x**33 + x**32 + x + 1
    composed = x**4160 + x**4127 + x**2015 + x**992 + 1
    inner = x**31 + x**64
    if composed != inner**65 + inner**32 + 1 or composed % divisor != 0:
        raise ArithmeticError("incorrect degree-4160 factorization")
    primes = (31, 8191, 145295143558111)
    order = (1 << 65) - 1
    if prod(primes) != order or not all(fmpz(p).is_prime() for p in primes):
        raise ArithmeticError("invalid binary degree-65 group order")
    for f in (outer, divisor):
        if (not irreducible(f) or x.pow_mod(order, f) != 1
                or any(x.pow_mod(order // p, f) == 1 for p in primes)):
            raise ArithmeticError("degree-65 primitive order failed")
    print("The degree-4160 pentanomial has the stated primitive pentanomial divisor.")


if __name__ == "__main__":
    check_classification()
    check_outer_cutoff()
    check_periodic_cases()
    check_degree_81()
    check_degree_65()
    check_small_outer_orders()
