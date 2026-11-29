"""Verify two successor swaps giving a nonzero cycle of length 2^1229-1."""

import json
from math import prod

from flint import fmpz

from check_factor_base import DATA, polynomial


N = 1229
TAP = 133
DEGREE = N-2
M = 2**DEGREE-1


def advance(state):
    """Bit i stores c_i; c_0 exits and the feedback bit enters at bit N-1."""
    feedback = (state ^ (state >> TAP)) & 1
    return (state >> 1) | (feedback << (N-1))


def apply(polynomial_coeffs, state):
    total = 0
    for coefficient in polynomial_coeffs:
        if coefficient:
            total ^= state
        state = advance(state)
    return total


def main():
    x = polynomial(2)
    small = x**2+x+1
    large, remainder = divmod(x**N+x**TAP+1, small)
    if remainder or large.degree() != DEGREE:
        raise ArithmeticError("incorrect factorization")
    if x.pow_mod(2**DEGREE, large) != x:
        raise ArithmeticError("failed full Frobenius test")
    for prime in (3, 409):
        if (x.pow_mod(2**(DEGREE//prime), large)+x).gcd(large) != 1:
            raise ArithmeticError("reducible degree-1227 quotient")
    factors = json.loads((DATA / "mersenne-1207-1228-factors.json").read_text())[str(DEGREE)]
    if prod(factors) != M or not all(fmpz(p).is_prime() for p in factors):
        raise ArithmeticError("invalid multiplicative group factorization")
    if any(x.pow_mod(M//p, large) == 1 for p in factors):
        raise ArithmeticError("nonprimitive large factor")
    if M%3 != 1 or small.factor()[1] != [(small, 1)]:
        raise ArithmeticError("invalid three-cycle component")

    suffixes = ("110"*409+"1", "0"*1226+"11")
    cycles = []
    for word in suffixes:
        if len(word) != N-1 or "1" not in word:
            raise ArithmeticError("invalid suffix")
        suffix = int(word[::-1], 2)
        pair = (suffix << 1, (suffix << 1)+1)
        if advance(pair[0]) ^ advance(pair[1]) != 1 << (N-1):
            raise ArithmeticError("toggling feedback does not swap successors")
        orders = []
        for state in pair:
            has_small = bool(apply(large, state))
            has_large = bool(apply(small, state))
            orders.append((3 if has_small else 1)*(M if has_large else 1))
        cycles.append(tuple(orders))
    if cycles != [(3, M), (3*M, M)]:
        raise ArithmeticError("the two switches do not join all three cycles")
    if 3+M+3*M != 2**N-1:
        raise ArithmeticError("incorrect total cycle length")
    print("Verified two suffix swaps on the cycles of lengths 3, M, and 3M for M=2^1227-1.")
    print("The zero state stays fixed and the nonzero cycle has length 2^1229-1.")


if __name__ == "__main__":
    main()
