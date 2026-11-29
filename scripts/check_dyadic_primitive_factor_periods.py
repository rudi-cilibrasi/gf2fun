"""Replay ordinary trinomial periods and a degree-1488 primitive factor."""

from math import lcm, prod

from flint import fmpz, fmpz_mod_poly_ctx


RING = fmpz_mod_poly_ctx(2)
X = RING.gen()
FACTOR_MASK = int(
    "17fee15542aa95450510f152d2a2440e07992009e6a12440ab0db06600dd1676c"
    "3438217446ba7d111dc95e00d51bc1c3aeb38a0776ace3d5e0286db7a595b7a"
    "593bbdb694d396f2d3ed3b6de905ba619cc14070e8108e17701c6ce3b72b151d"
    "86e7af7d32d590db793d039efa96bd9cab801091d7b4f57513703b0bf8fd5aad"
    "9732d58fc75d5a2601d48fcf2257df20b42a132f4c9413adb6deb2cada049302c"
    "4e518dd8e32867fef4b2698997d193ba1a3d21bb1f1a32008a3f",
    16,
)
# Distinct Cunningham factors. Only 3 has multiplicity two.
PRIMES = (
    3, 5, 7, 13, 17, 97, 241, 257, 373, 673, 1489, 5581, 8681, 8929,
    29761, 49477, 290657, 384773, 529510939, 715827883, 2147483647,
    2903110321, 3770202641, 951088215727633, 22415398357688737,
    658812288653553079, 4611545283086450689, 1141629180401976895873,
    91556187016478788158721, 1889440425670100451996180195442651130966948029537,
    2295529738871686782981597056268590225067747577438438859809,
    14911468993018761610566038693597520506995519642626592916547722209,
    197107422273014301919781414466039325387889623676342705850752210599969,
)


def check_period(A, r):
    source = X**(A + 1) + X**2 + 1
    h = 8 * (A - 1)
    feedback = (X**h + 1) * source**8
    assert feedback == X**(16 * A) + X**h + X**16 + 1
    assert source.gcd(X**h + 1).is_one()
    assert X.pow_mod(r, source).is_one()
    for p, _ in fmpz(r).factor():
        assert not X.pow_mod(r // int(p), source).is_one()
    print(f"A={A}, ordinary period {r}, lcm period {lcm(2 * h, r)}.")


def check_factor():
    factor = RING([(FACTOR_MASK >> i) & 1 for i in range(FACTOR_MASK.bit_length())])
    assert factor.degree() == 1488 and factor.is_irreducible()
    assert (X.pow_mod(2**64, factor) + X.pow_mod(2**24, factor)
            + X.pow_mod(2**16, factor) + X + 1).is_zero()
    order = 2**1488 - 1
    assert len(PRIMES) == len(set(PRIMES)) == 33
    assert all(fmpz(p).is_prime() for p in PRIMES)
    assert 3 * prod(PRIMES) == order and X.pow_mod(order, factor).is_one()
    assert all(not X.pow_mod(order // p, factor).is_one() for p in PRIMES)
    print("Degree 2^64: the displayed factor is primitive of degree 1488.")


if __name__ == "__main__":
    for A, r in ((4, 31), (8, 465), (16, 114681), (32, 408944445)):
        check_period(A, r)
    check_factor()
