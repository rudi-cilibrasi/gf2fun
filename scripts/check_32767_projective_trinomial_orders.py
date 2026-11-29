"""Replay the 23 order projections for X^32767+X+1 using its additive Frobenius orbit."""
import hashlib
import json
from math import gcd, prod

from flint import fmpz

from check_factor_base import DATA


N = 32767
GROUP = (1 << N) - 1
DEGREES = (1, 7, 31, 151, 217, 1057, 4681, N)


def conjugates():
    """The mask of sum c_j X^(2^j) doubles via T^15=T+1 under Frobenius."""
    result = []
    mask = 1
    for _ in range(N):
        result.append(tuple(1 << j for j in range(15) if mask >> j & 1))
        carry = mask >> 14
        mask = ((mask << 1) & ((1 << 15) - 1)) ^ (3 * carry)
    if mask != 1 or len(set(result)) != N:
        raise ArithmeticError("the nonzero linearized polynomials do not form one Frobenius orbit")
    return result


def field_power(exponent, orbit):
    bits = exponent.to_bytes((N + 7) // 8, "little")
    value = 1
    for i, exponents in enumerate(orbit):
        if not ((bits[i // 8] >> (i % 8)) & 1):
            continue
        product = 0
        for shift in exponents:
            product ^= value << shift
        upper = product >> N
        value = (product & GROUP) ^ upper ^ (upper << 1)
    return value


def main():
    receipt = json.loads((DATA / "degree-32767-projective-trinomial-orders.json").read_text())
    primes = receipt["known_primes"]
    if (receipt["degree"] != N or primes != sorted(set(primes)) or len(primes) != 21
            or not all(fmpz(p).is_prime() for p in primes)):
        raise ArithmeticError("incorrect list of certified primes")
    phi = {}
    for degree in DEGREES:
        phi[degree] = ((1 << degree) - 1) // prod(value for d, value in phi.items() if degree % d == 0)
    for p in primes:
        degrees = [d for d, value in phi.items() if value % p == 0]
        if len(degrees) != 1:
            raise ArithmeticError("order prime shared between cyclotomic components")
        phi[degrees[0]] //= p
    components = [(d, value) for d, value in phi.items() if value > 1]
    if ([(d, value.bit_length()) for d, value in components]
            != [(row["index_degree"], row["bits"]) for row in receipt["components"]]
            or prod(primes) * prod(value for _, value in components) != GROUP
            or gcd(prod(primes), prod(value for _, value in components)) != 1):
        raise ArithmeticError("incorrect group-order decomposition")
    if any((prod(primes) % ((1 << d) - 1)) for d in (217, 1057)):
        raise ArithmeticError("missing a prime factor from a full subfield norm")
    orbit = conjugates()
    digest = hashlib.sha256()
    for factor in [*primes, *(value for _, value in components)]:
        residue = field_power(GROUP // factor, orbit)
        if residue in (0, 1):
            raise ArithmeticError("an order projection vanishes or is the identity")
        digest.update(residue.to_bytes((N + 7) // 8, "little"))
    if digest.hexdigest() != receipt["ordered_residue_sha256"]:
        raise ArithmeticError("the independent polynomial-basis projection digest differs")
    print(f"All 23 powers agree. The {prod(primes).bit_length()}-bit product of 21 primes divides the order.")
    print("The field norms to degrees 217 and 1057 are primitive; both remaining projections are nonidentity.")


if __name__ == "__main__":
    main()
