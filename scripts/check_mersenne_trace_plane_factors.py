"""Verify the degree-2520 primitive factor in a Mersenne-degree pentanomial."""

import json
from math import prod
from pathlib import Path

from flint import fmpz, fmpz_mod_poly_ctx

from check_product_range import prime_index_powers


# Bit i is the coefficient of X^i in the monic irreducible factor.
FACTOR_MASK = int(
    "13300bb58d522b2e74bdce653a9b2625da6ec7095566251597f466eaa32464dc7afdf3dc"
    "3969d51ac392b486cc95685ea664803ccab8a8753dba742dd0add87c8583e0dc7ee6f96d"
    "3fefdd537e344d51633902384717fd322ffd23dd41072bbe1e996f04a268a12ae30992a1"
    "12d94aad8b1280c78c86682fd7861c99d0514b19aaf49abded2112dec3119f047fd93cdd"
    "4fd515c0b8075a2e9c647ba3fe4accf7740d97de009c67853af79aa4ca0e8e39405c642b"
    "2a7b19cd633727bba45a8f6bb50685b0f68dc6db78a560194b608a65b516fb7b80fd3ba6"
    "50937ada8b1ce2b8b80bb6b89c4959f641c7515b8375c07bec167fa67e3c11fb7c0bc7ad"
    "12afe8dfbba2e992c1029a8b9ee23809ff88695521ee0968edb0777d4aca90a041fe4b74"
    "ffbafb0dc29d6e415d7973a3f991e2886cfeab3952fd01ffab90849",
    16,
)
ROOT = Path(__file__).resolve().parents[1]
RING = fmpz_mod_poly_ctx(2)
X = RING.gen()


def main():
    feedback = (1 + X**40 + X**80) * (1 + X**8 + X**48)
    assert feedback == 1 + X**8 + X**40 + X**80 + X**128
    degree = 2520
    assert X.pow_mod(degree, feedback).is_one()
    assert all(not X.pow_mod(degree // p, feedback).is_one() for p in (2, 3, 5, 7))

    factor = RING([(FACTOR_MASK >> i) & 1 for i in range(FACTOR_MASK.bit_length())])
    assert factor.degree() == degree and factor.is_irreducible()
    # Multiplication of the pentanomial by X gives the linearized feedback.
    terms = [X.pow_mod(1 << j, factor) for j in (0, 8, 40, 80, 128)]
    assert sum(terms, RING.zero()).is_zero() and factor[0] == 1

    order = (1 << degree) - 1
    factors = json.loads((ROOT / "data/mersenne-2417-2560.json").read_text())[str(degree)]
    assert prod(factors) == order
    primes = sorted(set(factors))
    assert len(primes) == 85 and all(fmpz(p).is_prime() for p in primes)
    assert X.pow_mod(order, factor).is_one()
    for p, value in prime_index_powers(X, order, primes, factor):
        if value.is_one():
            raise ValueError(f"root order is missing the full {p}-part")
    print("Degree 2^128 - 1: primitive factor of largest degree 2520; 85 prime-index powers verified.")


if __name__ == "__main__":
    main()
