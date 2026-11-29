"""Replay finite checks for sparse polynomials composed with an odd binomial."""

import csv
from fractions import Fraction
from math import gcd, prod

from flint import fmpz

from check_factor_base import DATA, irreducible, polynomial
from check_product_range import verify_primitive_modulus


def check_examples():
    x = polynomial(2)
    for a, b, k in ((5, 13, 2), (7, 13, 4)):
        h = x**a + x**b
        f = h**k + h + 1
        order = (1 << (b*k)) - 1
        factors = fmpz(order).factor()
        if (not irreducible(f) or prod(p**v for p, v in factors) != order
                or not all(p.is_prime() for p, _ in factors)):
            raise ArithmeticError(f"invalid irreducibility or group order in degree {b*k}")
        verify_primitive_modulus(f, [int(p) for p, _ in factors])


def check_small_outer_degrees(max_b=27, max_k=14):
    # A coefficient mask represents a polynomial over F_2. Multiplying by H
    # takes two shifts. Adding one outer monomial takes one XOR.
    outers = [m for m in range(5, 2 << max_k, 2) if irreducible(polynomial(m))]
    count = 0
    for b in range(3, max_b+1, 2):
        for a in range(1, b, 2):
            if gcd(a, b) != 1:
                continue
            powers = [1]
            for _ in range(max_k):
                powers.append((powers[-1] << a) ^ (powers[-1] << b))
            for m in outers:
                f = 0
                bits = m
                while bits:
                    bit = bits & -bits
                    f ^= powers[bit.bit_length()-1]
                    bits ^= bit
                if f.bit_count() > 5 or not irreducible(polynomial(f)):
                    continue
                count += 1
                k = m.bit_length()-1
                if m in (0b111, 0b10011) or (a, b, m) == (1, 3, 0b1011):
                    continue
                s = b+1
                if a == 1 and s.bit_count() == 1 and k == s+1 and m == (1 << k)+9:
                    continue
                raise ArithmeticError(f"unclassified irreducible composition {a}, {b}, {m}")
    print(f"Checked all coprime odd binomials through degree {max_b} and outer degrees "
          f"2 through {max_k}, including {count} irreducible sparse compositions.")



def check_exceptional_divisors():
    """A residue d modulo j determines evaluation on every degree-j root."""
    x = polynomial(2)
    period = 5_405_400
    # Entries index d/2 in one period of the even parameters.
    survivors = bytearray([1]) * (period//2)
    prime_residues = {}
    finite = set()
    with (DATA / "odd-binomial-composition-divisors.csv").open() as handle:
        for row in csv.DictReader(handle):
            j, i = int(row["degree"]), int(row["residue"])
            f = polynomial(int(row["divisor_hex"], 16))
            if not (f.degree() == j and 0 <= i < j and irreducible(f)):
                raise ArithmeticError("invalid divisor or residue")
            s = 1 << i
            if row["polynomial"] == "composition":
                y = x + x.pow_mod(s-1, f)
                full_degree = lambda d: (1 << (2*d))-1
            elif row["polynomial"] == "outer":
                y = x
                full_degree = lambda d: (1 << d)+1
            else:
                raise ValueError(row["polynomial"])
            if (y.pow_mod(s+1, f) + y.pow_mod(3, f) + 1) % f != 0:
                raise ArithmeticError(f"invalid factor in residue {i} modulo {j}")
            finite.update(d for d in range(2, 44, 2) if d % j == i and j < full_degree(d))
            if period % j == 0:
                if j % 2:
                    step, start = j, (i * pow(2, -1, j)) % j
                elif i % 2 == 0:
                    step, start = j//2, i//2
                else:
                    continue
                survivors[start::step] = bytes(period//(2*step))
            elif gcd(j, period) == 1 and fmpz(j).is_prime():
                prime_residues.setdefault(j, set()).add(i)
    if finite != set(range(2, 44, 2)):
        raise ArithmeticError("missing small even parameter")
    remaining = Fraction(sum(survivors), len(survivors))
    for j, residues in prime_residues.items():
        remaining *= Fraction(j-len(residues), j)
    if remaining >= Fraction(1, 10):
        raise ArithmeticError("density bound failed")
    print(f"All even parameters below 44 give reducible compositions. "
          f"The certified progressions cover at least {float(1-remaining):.6%} of even parameters.")


if __name__ == "__main__":
    check_examples()
    check_exceptional_divisors()
    check_small_outer_degrees()
