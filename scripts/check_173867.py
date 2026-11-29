"""Verify the primitive pentanomial of degree 173867 and, optionally, its integer chain receipt."""

import argparse
import gzip
from hashlib import sha256
from math import isqrt
from pathlib import Path

from check_prime_cofactor_five_term_orders import (
    prime_divisors, read_records, trinomial_divisor, x_power,
)


DEGREE = 173867
SMALL = 52536637502689
LARGE, REMAINDER = divmod((1 << DEGREE) - 1, SMALL)
TAPS = (73, 76, 77)
TERMINAL = 816236532060129629
CERT_SHA256 = "8b7a36018bb89175952def5d47f220cb42aaf777640efea166b01dc1397f929f"


def verify_field():
    assert not REMAINDER and LARGE > SMALL
    assert prime_divisors(DEGREE) == [DEGREE] and prime_divisors(SMALL) == [SMALL]
    assert DEGREE % 8 == 3 and trinomial_divisor(DEGREE, 0x67)
    assert x_power(DEGREE, TAPS, 1 << DEGREE) == 2
    powers = [
        (SMALL, 86784, "6de415a2a22464fd990309401d83339697dc373a80b1d9ca83b57b7539a99637"),
        (LARGE, 86810, "bc725a40d5874b4dc04288bcb0dfb91948fc207da29470ce4b52ea8fbc8cb1b2"),
    ]
    for exponent, weight, expected in powers:
        value = x_power(DEGREE, TAPS, exponent)
        assert value.bit_count() == weight
        digest = sha256(value.to_bytes((DEGREE+7)//8, "little")).hexdigest()
        assert digest == expected
        print(f"Prime-index power weight {weight}, SHA-256 {digest}")
    print("Full Frobenius power, both prime-index powers and trinomial exclusion passed.")


def verify_chain(path):
    digest = sha256()
    parent = LARGE
    steps = 0
    increases = []
    number = lambda token: int(token.replace("$", "0x"), 0)
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rb") as cert:
        for name, values in read_records(cert, digest):
            if name == "PRIMO - Primality Certificate":
                assert int(values["Format"]) == 4 and int(values["TestCount"]) == 3115
            elif name == "Candidate":
                assert number(values["N"]) == LARGE
            elif name.isdecimal():
                steps += 1
                assert int(name) == steps
                assert set(values) in ({"J","S","T","W"}, {"A","B","S","T","W"})
                scale = number(values["S"])
                assert scale > 0
                child, rem = divmod(parent + 1 - number(values["W"]), scale)
                assert rem == 0 and child > 1 and (isqrt(child)-1)**4 > parent
                if child >= parent:
                    increases.append(steps)
                parent = child
    assert steps == 3115 and increases == [593, 2198, 2666]
    assert parent == TERMINAL and digest.hexdigest() == CERT_SHA256
    # 2 generates a subgroup of order TERMINAL-1, which proves TERMINAL prime.
    assert pow(2, TERMINAL-1, TERMINAL) == 1
    assert all(pow(2, (TERMINAL-1)//p, TERMINAL) != 1 for p in prime_divisors(TERMINAL-1))
    print(f"Original certificate digest, {steps} elliptic chain links and terminal prime passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, help="audit the original raw or gzipped ECPP file")
    args = parser.parse_args()
    verify_field()
    if args.certificate:
        verify_chain(args.certificate)
