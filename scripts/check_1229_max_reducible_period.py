"""Verify a degree-1229 pentanomial attaining the largest reducible period."""

import argparse
from math import gcd, lcm

from flint import fmpz

from check_factor_base import modulus, polynomial


# The same primes have Lean certificates in GF2Sparse/Witnesses609To624.lean.
ORDER_PRIMES = {
    614: (
        3, 14608903, 85798519, 1249678499, 23487583303, 78952752017,
        4315199443523, 210708825063558235331,
        76490150923395684178472404003401860286655314439889,
        112177476474470525577861298937835338545723093134076373561,
    ),
    615: (
        7, 31, 151, 1231, 13367, 49201, 2940521, 3887047, 164511353,
        70171342151, 92757531554705041, 177722253954175633,
        3427007094604641668368081, 3655725065508797181674078959681,
        188089893911024068187126343999359519615500901401,
    ),
}


def primitive(h):
    x = polynomial(2)
    order = 2**h.degree()-1
    return x.pow_mod(order, h) == 1 and all(
        x.pow_mod(order//p, h) != 1 for p in ORDER_PRIMES[h.degree()]
    )


def check_span(backend):
    from check_66981_tap_span import CudaPowers, flint_powers, sieve
    powers = CudaPowers() if backend == "cuda" else flint_powers
    rows = sieve(1229, 114)
    splits = {}
    for first in range(0, len(rows), 1024):
        taps_batch = rows[first:first+1024]
        residues = powers(1229, taps_batch, [2]*len(taps_batch), 614)
        for taps, residue in zip(taps_batch, residues, strict=True):
            f = modulus(1229, taps)
            g = f.gcd(polynomial(residue ^ 2))
            if g.degree() != 614:
                continue
            h = f//g
            if g.factor()[1] == [(g, 1)] and h.factor()[1] == [(h, 1)]:
                splits[taps] = (primitive(g), primitive(h))
    if splits != {(6, 86, 113): (False, False), (64, 65, 114): (True, True)}:
        raise ArithmeticError("unexpected balanced factor census")
    print(f"Of {len(rows)} sieve survivors through tap 114, only (64,65,114) is optimal.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--least-span", choices=("flint", "cuda"), help="also repeat the support census")
    args = parser.parse_args()
    for degree, primes in ORDER_PRIMES.items():
        order = 2**degree-1
        rest = order
        for p in primes:
            if not fmpz(p).is_prime() or rest % p:
                raise ArithmeticError(f"failed prime factor at {p}")
            while rest % p == 0:
                rest //= p
        if rest != 1:
            raise ArithmeticError("incomplete order-prime list")
    orders = [2**d-1 for d in ORDER_PRIMES]
    for taps in ((64, 65, 114), (17, 19, 484)):
        unit, factors = modulus(1229, taps).factor()
        if unit != 1 or sorted((h.degree(), e) for h, e in factors) != [(614, 1), (615, 1)]:
            raise ArithmeticError("unexpected factorization of the pentanomial")
        if not all(primitive(h) for h, _ in factors):
            raise ArithmeticError("a factor is not primitive")
        print(f"Taps {taps}: two primitive factors of degrees 614 and 615.")
    loss = (1 << 1229)-1-lcm(*orders)
    if gcd(*orders) != 1 or loss != 3*(1 << 614)-2:
        raise ArithmeticError("incorrect maximal reducible period")
    print("Quotient-ring period is (2^614-1)(2^615-1), short of 2^1229-1 by 3*2^614-2.")
    if args.least_span:
        check_span(args.least_span)


if __name__ == "__main__":
    main()
