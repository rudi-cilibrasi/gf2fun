"""Check square-degree trinomial compositions, their Frobenius exclusions and the degree-81 order."""
import argparse
import csv
from math import gcd, prod

from flint import fmpz, fmpz_mod_poly_ctx

from check_factor_base import DATA

BINARY = fmpz_mod_poly_ctx(2)
X = BINARY.gen()


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def valuation(value, prime):
    if value == 0:
        return float("inf")
    result = 0
    while value % prime == 0:
        value //= prime
        result += 1
    return result


def field_degrees(j, i):
    g = gcd(j, i)
    result = []
    if valuation(j,2) > valuation(i-1,2):
        result.append(j)
    if max(valuation(i,3),valuation(i-j,3)) > valuation(j,3):
        result.append(3*g)
    if valuation(j-2*i,5) > valuation(j,5):
        result.append(5*g)
    if valuation(2*i-j-1,3) > valuation(j,3):
        result.append(3**(valuation(j,3)+1))
    n = gcd(j,i-1)
    delta = abs((j-2*i+2)//n)
    if delta > 1:
        common = gcd(delta,pow(2,2*n,delta)-1)
        if common > 1:
            prime = int(fmpz(common).factor()[0][0])
            result.append(n*prime)
    return result


def check_order():
    poly = X**81 + X**80 + X**73 + X**64 + 1
    outer = X**9 + X**8 + 1
    inner = X**9 + X**8
    primes = (7,73,2593,71119,262657,97685839)
    order = ((1<<81)-1)//7
    require(prod(primes) == (1<<81)-1 and all(fmpz(p).is_prime() for p in primes), "bad factorization")
    require(poly == inner**9+inner**8+1 and poly.is_irreducible(), "incorrect degree-81 composition")
    require(outer.is_irreducible() and X.pow_mod(73,outer).is_one(), "incorrect degree-nine order")
    require(X.pow_mod(((1<<81)-1)//511,poly) == inner, "incorrect relative norm")
    require(X.pow_mod(order,poly).is_one() and all(
        not X.pow_mod(order//p,poly).is_one() for p in primes if p != 7), "incorrect index seven")
    other = X**9+X
    require(((other**9+other+1) % (X**9+X**8+X**5+X+1)).is_zero(), "missing tap-one obstruction")
    print(f"The degree-81 polynomial is irreducible and its exact root order is {order}.")


def check_criteria(limit):
    checks = 0
    for j in range(4,limit+1):
        for i in range(1,j):
            poly = X**((1<<j)+1) + X**(1<<i) + 1
            for e in field_degrees(j,i):
                divisor = poly.gcd(X.pow_mod(1<<e,poly)+X)
                require(divisor.degree() > 0 and e < poly.degree(), f"missing factor at j={j}, i={i}, e={e}")
                checks += 1
    print(f"Checked {checks} individual fixed-field exclusions through j={limit}.")


def check_cutoff():
    pairs = {(j,i) for j in range(21,30) for i in range(2,j) if not field_degrees(j,i)}
    for name in ("mixed-binomial-outer-divisors.csv", "square-trinomial-outer-divisors.csv"):
        with (DATA/name).open() as source:
            for row in csv.DictReader(source):
                mask = int(row["divisor_hex"],16)
                f = BINARY([(mask>>i)&1 for i in range(mask.bit_length())])
                require(f.degree() == int(row["degree"]) and f.is_irreducible(), "invalid proper divisor")
                powers = [X % f]
                for j in range(29):
                    powers.append(powers[-1].pow_mod(2,f))
                pairs = {(j,i) for j,i in pairs if f.degree()>=(1<<j)+1
                         or not ((X*powers[j]+powers[i]+1) % f).is_zero()}
    require(pairs == {(27,20),(28,17)},
            "incorrect remaining parameters after the small divisors")
    print("The divisor tests exclude every remaining interior tap through j=26 and leave two pairs through j=29.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit",type=int,default=12,help="largest j in the direct small-field checks")
    args = parser.parse_args()
    require(args.limit>=4, "the cutoff must be at least four")
    check_order()
    check_criteria(args.limit)
    check_cutoff()


if __name__ == "__main__":
    main()
