"""Verify whole-root norm quotients with two different constant fields, in model 21149."""
import json
from itertools import combinations
from math import gcd

from check_1229_quaternary_fibre_logs import NORM, absolute_value, require, unpack
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA, modulus, polynomial


def load(name):
    return json.loads((DATA / f"degree-1229-{name}.json").read_text())


def main():
    receipt = load("weight99-mixed-places")
    model = next(row for row in load("quaternary-models") if row["id"] == 21149)
    field = polynomial(int(model["binary_modulus_hex"], 16))
    omega = polynomial(int(model["constant_generator_hex"], 16))
    anchor = polynomial(2).pow_mod(NORM, field)
    common_generator = polynomial(int(load("quaternary-anchor-bridge")["g_in_quaternary_hex"], 16))
    beta = polynomial(int(load("weight99-circle")["beta_hex"], 16)).compose_mod(common_generator, field)
    require(modulus(N, (3, 9, 768)).compose_mod(beta, field) == 0 and
            beta.pow_mod(1 << N, field) == beta, "wrong original sparse root")
    require((omega*omega+omega+1) % field == 0, "wrong quaternary constant")

    def value(key):
        return absolute_value(int(key, 16), omega, field)

    small_logs = {key: int(e) for key, e in receipt["small_norm_logs"].items()}
    small_values = {key: value(key) for key in small_logs}
    for key, exponent in small_logs.items():
        factor = unpack(int(key, 16))
        require(factor.is_irreducible() and factor.is_monic() and 1 <= factor.degree() <= 5 and
                0 <= exponent < GROUP and
                small_values[key].pow_mod(NORM, field) == anchor.pow_mod(exponent, field),
                f"incorrect numerical logarithm for {key}")

    def side(row, degree):
        key = row["large"]
        large = unpack(int(key, 16))
        require(large.degree() == degree and large.is_monic() and large.is_irreducible(),
                f"incorrect degree-{degree} factor")
        large_value = value(key)
        product = large_value
        exponent = 0
        keys = {p for p, _ in row["small"]}
        require(len(keys) == len(row["small"]), "duplicate factor")
        for p, e in row["small"]:
            require(e > 0, "nonpositive multiplicity")
            product = product*small_values[p].pow_mod(e, field) % field
            exponent += e*small_logs[p]
        return large_value, product, exponent, keys

    shifts = []
    offsets = [0]
    companion_weights = []
    used = set()
    small_classes = (polynomial(1), omega, omega+1)
    for equation in receipt["equations"]:
        j = equation["j"]
        require(0 <= j < N and j not in shifts, "repeated conjugate")
        shifts.append(j)
        p, lhs, num, num_keys = side(equation["numerator"], 640)
        q, rhs, den, den_keys = side(equation["denominator"], 576)
        require(num_keys.isdisjoint(den_keys), "unreduced quotient")
        used.update(num_keys | den_keys)
        beta_j = beta.pow_mod(1 << j, field)
        require(any(lhs*c % field == rhs*beta_j % field for c in small_classes),
                "false original-field quotient")
        exponent = int(equation["offset"])
        require(exponent == (num-den) % GROUP, "wrong signed offset")
        require(beta_j*beta_j*q.pow_mod(NORM, field) % field ==
                anchor.pow_mod(exponent, field)*p.pow_mod(NORM, field) % field,
                "false full norm identity")
        offset = exponent*pow(2, -j-1, GROUP) % GROUP
        offsets.append(offset)
        normalized = beta*anchor.pow_mod(-offset % GROUP, field) % field
        mask = int(equation["normalized_minpoly_hex"], 16)
        minimal = polynomial(mask)
        # The nonzero companion lies in the prime-degree field H. Only 1
        # can have smaller degree, so a vanishing monic degree-N polynomial is minimal.
        require(not normalized.is_zero() and not normalized.is_one() and minimal.degree() == N and
                minimal.compose_mod(normalized, field) == 0, "incorrect companion minimal polynomial")
        companion_weights.append(mask.bit_count())
    require(used == small_logs.keys(), "unused numerical logarithm")

    require(all(gcd(s-t, GROUP) == 1 for s, t in combinations(offsets, 2)),
            "a difference of normalized offsets is a nonunit")
    for prime in PRIMES:
        root_component = beta.pow_mod(GROUP//prime, field)
        generator_component = anchor.pow_mod(GROUP//prime, field)
        require(all(generator_component.pow_mod(t % prime, field) != root_component
                    for t in offsets), f"a translated root fails at {prime}")
    require(len(shifts) == 24, "wrong witness count")
    require((min(companion_weights), max(companion_weights)) == (587, 663),
            "unexpected companion weights")
    print(f"Checked all 24 companion minimal polynomials, of weights 587 through 663.")
    print(f"Checked {len(shifts)} whole-root quotients and {len(small_logs)} full numerical norm logs.")
    print(f"All {len(offsets)*(len(offsets)-1)//2} quotients of normalized entries are primitive.")
    print(f"At least {len(offsets)-13} of the {len(offsets)} entries are primitive by the cofactor bound.")


if __name__ == "__main__":
    main()
