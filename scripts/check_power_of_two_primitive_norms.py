"""Check primitive translate and norm chains of sparse Frobenius polynomials."""

from collections import Counter
from functools import cache

from flint import fmpz

from check_factor_base import polynomial


@cache
def order_primes(degree):
    order = 2**degree-1
    factors = fmpz(order).factor()
    if not all(p.is_prime() for p, _ in factors):
        raise ArithmeticError("order factorization contains a nonprime")
    return [int(p) for p, _ in factors]


def primitive(element, degree, modulus):
    order = 2**degree-1
    return (element.pow_mod(order, modulus) == 1
            and all(element.pow_mod(order//p, modulus) != 1 for p in order_primes(degree)))


def check_case(a, b, expected_chain, expected_tetranomial):
    k = a+b
    base = a*b
    degree = 4*base if k%2 == 0 else 2*base
    x = polynomial(2)
    f = x**(2**k)+x**(2**a)+x**(2**b)+x+1
    r = (f+1)//x
    if r.degree() != 2**k-1 or r.gcd(r.derivative()) != 1:
        raise ArithmeticError("incorrect tetranomial degree or squarefreeness")

    primitive_factors = pairs = chains = 0
    for h, multiplicity in f.factor()[1]:
        if multiplicity != 1:
            raise ArithmeticError("repeated pentanomial factor")
        if h.degree() != degree or not primitive(x, degree, h):
            continue
        primitive_factors += 1
        omega = (x.pow_mod(2**base, h)+x) % h
        if (omega**2+omega+1)%h != 0:
            raise ArithmeticError("incorrect translation under base Frobenius")
        z = (x**2+x)%h
        if z.pow_mod(2**base, h) != z+1:
            raise ArithmeticError("incorrect quadratic conjugate of the product")
        if not primitive(x+1, degree, h):
            continue
        pairs += 1
        if not primitive(z, 2*base, h):
            continue
        chains += 1
        for t in (omega, omega+1):
            if f.compose_mod(x+t, h) != 0 or not primitive(x+t, degree, h):
                raise ArithmeticError("missing primitive translate")
        small = (z**2+z)%h
        if r.compose_mod(z, h) != 0 or r.compose_mod(small, h) != 0 or not primitive(small, base, h):
            raise ArithmeticError("primitive norm does not satisfy the tetranomial")
        eta = x.pow_mod(2**(degree//2), h)+x
        norm = x.pow_mod(2**(degree//2)+1, h)
        if not primitive(norm, degree//2, h):
            raise ArithmeticError("quadratic norm lost primitivity")
        if k%2 == 0:
            if eta != 1 or norm != z:
                raise ArithmeticError("incorrect even-parity norm")
        else:
            other = (x+1).pow_mod(2**base+1, h)
            if eta != omega or (other+norm+eta**2)%h != 0 or (other*norm)%h != small:
                raise ArithmeticError("incorrect odd-parity norm pair")
            if not primitive(other, base, h):
                raise ArithmeticError("translated quadratic norm lost primitivity")

    counts = Counter()
    for h, multiplicity in r.factor()[1]:
        if multiplicity != 1 or (2*base)%h.degree() != 0:
            raise ArithmeticError("incorrect splitting field for the tetranomial")
        if h.degree() in (base, 2*base) and primitive(x, h.degree(), h):
            counts[h.degree()] += 1
            if h.degree() == 2*base:
                exponents = (2**base-1, 2**k-2, 2**a-2, 2**b-2, 0)
                if sum((x.pow_mod(e, h) for e in exponents), 0*x):
                    raise ArithmeticError("degree-changing pentanomial fails at the primitive root")
    if (primitive_factors, pairs, chains) != expected_chain or counts != expected_tetranomial:
        raise ArithmeticError("primitive factor counts disagree")
    print(f"(a,b)=({a},{b}): primitive / translate / product factors {expected_chain},"
          f" tetranomial primitive factors {dict(sorted(counts.items()))}")


def check_prime_power():
    q = 2**7
    h = polynomial(0x779e1e6f21546464ea6c9c79d)
    x = polynomial(2)
    if h.degree() != 98 or h.factor()[1] != [(h, 1)] or not primitive(x, 98, h):
        raise ArithmeticError("the degree-98 factor is not primitive")
    if x.pow_mod(q**7, h) != x+1:
        raise ArithmeticError("incorrect trace-one identity")
    exponents = (q**7-1, q**5-2, q**2-2, q-2, 0)
    if sum((x.pow_mod(e, h) for e in exponents), 0*x):
        raise ArithmeticError("the prime-power pentanomial is not divisible by the factor")
    print("Verified the degree-98 primitive factor at degree 2^49-1.")


if __name__ == "__main__":
    check_case(5, 3, (1, 1, 1), {15: 5, 30: 1})
    check_case(5, 6, (10, 6, 2), {30: 17, 60: 7})
    check_prime_power()
