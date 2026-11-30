"""Verify the one-place representatives of the two Seroussi dyadic norms.

Each receipt supplies the full scalar logarithm and one explicit prime over
GF(2^20), in the basis with modulus X^20+X^3+1. The option --rebuild-places
also constructs the two original norms in the height-two model.
"""

import argparse
from collections import Counter
from itertools import combinations
import json
from math import gcd, prod

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_cubic_constant_descent import coefficient_norm
from check_1229_height_two import quadratic_constants, scalar
from check_1229_seroussi_norm_coordinates import check as rebuild_places
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def smooth_log(value, logarithms):
    exponent = 0
    for factor, multiplicity in value.factor()[1]:
        mask = mask_of(factor)
        require(mask in logarithms, "factor missing from the complete logarithm table")
        exponent += multiplicity * logarithms[mask]
    return exponent


def check(rebuild=False):
    if rebuild:
        rebuild_places()
    records = json.loads((DATA / "degree-1229-seroussi-dyadic-one-place.json").read_text())
    norms = json.loads((DATA / "degree-1229-seroussi-two-norm-coordinates.json").read_text())["norms"]
    primary = json.loads((DATA / "degree-1229-seroussi-dyadic-primary.json").read_text())
    certificate = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    modulus = polynomial(int(certificate["modulus_hex"], 16))
    g = polynomial(2)
    small = prod(PRIMES[:3])
    require(primary["modulus"] == small and set(records) == {"A", "D"},
            "unexpected projected modulus or target set")
    floor = json.loads((DATA / "degree-1229-selective-floor.json").read_text())["floor"]
    require((int(floor) + 1) ** 14 > COFACTOR, "the certified prime floor allows fourteen factors")
    logarithms = full_logarithms()
    constants, ring = quadratic_constants()
    distinct = set()
    for name, rows in records.items():
        target = polynomial(int(norms[name]["g_coordinate"], 16))
        degrees = Counter()
        offsets = []
        for row in rows:
            denominator = polynomial(int(row["denominator"], 16))
            smooth = polynomial(int(row["known_numerator"], 16))
            residual = polynomial(int(row["binary_prime"], 16))
            require(row["binary_prime"] == hex(mask_of(residual)) and row["binary_prime"] not in distinct,
                    "noncanonical or repeated binary prime")
            distinct.add(row["binary_prime"])
            shift = row["shift"]
            require(shift >= 0 and denominator.degree() <= 29 and denominator.degree() >= 0
                    and (smooth * residual).degree() <= 1209
                    and (smooth * residual).gcd(denominator).is_one(), "invalid reduced binary fraction")
            require(target * g.pow_mod(shift, modulus) * denominator % modulus == smooth * residual % modulus,
                    "binary reconstruction identity failed")
            c = (smooth_log(smooth, logarithms) - smooth_log(denominator, logarithms) - shift) % GROUP
            require(c == row["scalar_log_g"] and gcd(c, GROUP) == 1
                    and g.pow_mod(c, modulus) * residual % modulus == target,
                    "full scalar logarithm or original-field identity failed")
            coefficients = row["relative_prime_coefficients"]
            require(all(isinstance(a, int) and 0 <= a < 1 << 20 for a in coefficients)
                    and coefficients[-1] == 1, "invalid constant-field coefficients")
            prime = ring([scalar(a, constants) for a in coefficients])
            require(irreducible(residual) and residual.degree() == 20 * prime.degree()
                    and prime.is_irreducible() and coefficient_norm(prime, 20) == residual,
                    "incorrect relative prime or binary coefficient norm")
            residue = (primary["norms"][name]["log_g_mod_three"] - c) % small
            require(residue == row["residual_log_g_mod_three"] and gcd(residue, small) == 1
                    and residual.pow_mod(GROUP // small, modulus)
                    == g.pow_mod(residue * (GROUP // small), modulus), "incorrect residual logarithm")
            require(not residual.pow_mod(GROUP // PRIMES[3], modulus).is_one(),
                    "residual lost the fourth known prime")
            degrees[prime.degree()] += 1
            offsets.append(c)
        expected = {60: 16, 59: 1} if name == "A" else {60: 16, 59: 1, 58: 1}
        require(degrees == expected
                and all(gcd(a-b, GROUP) == 1 for a, b in combinations(offsets, 2)),
                "unexpected place counts or nonprimitive quotient")
        print(f"w({name}) verified relative degrees and counts {dict(degrees)}. "
              f"At least {len(rows)-13} of these individual prime norms are primitive.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild-places", action="store_true")
    check(parser.parse_args().rebuild_places)
