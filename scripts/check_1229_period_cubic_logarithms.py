"""Verify projected logarithms at two sparse roots, their cubic parameters and the Gauss period."""
import json
from math import gcd, prod

from check_1229_period_units import conductors, trace_units
from check_1229_three_prime_logarithms import check_collision, require
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import coordinate, frobenius_indices, mask_of, period_polynomial


def trace_translates(masks, indices):
    # In the signed period basis the sum of all basis vectors is the scalar one.
    # The coefficients of (z + 1/z)^j are symmetric about the central bit N.
    powers = []
    laurent = 1 << N
    for _ in range(N):
        word = GROUP if laurent & (1 << N) else 0
        positive = laurent >> (N+1)
        while positive:
            bit = positive & -positive
            word ^= 1 << indices[bit.bit_length()]
            positive -= bit
        powers.append(word)
        laurent = (laurent << 1) ^ (laurent >> 1)

    def normal_code(mask):
        result = 0
        while mask:
            bit = mask & -mask
            result ^= powers[bit.bit_length()-1]
            mask -= bit
        return result

    def least_rotation(word):
        least = word
        for _ in range(1, N):
            word = ((word << 1) & GROUP) | (word >> (N-1))
            least = min(least, word)
        return least

    modulus = period_polynomial(N)
    orbits = set()
    for mask in masks.values():
        inv = polynomial(mask).xgcd(modulus)[1] % modulus
        orbits.update(least_rotation(normal_code(v)) for v in (mask, mask_of(inv)))
    pairs = set()
    for word in orbits:
        successor = least_rotation(GROUP ^ word)
        if successor in orbits:
            pairs.add(tuple(sorted([word, successor])))
    require(len(orbits) == 2294 and pairs == {(1, least_rotation(GROUP ^ 1))},
            "unexpected translates among the cyclotomic orbits")


def trace_statistics(period_log, group, check_value, period, field):
    rows = conductors()
    require(len(rows) == 1593, "incorrect conductor count")
    indices = frobenius_indices(N)
    exponents = {}
    for conductor, _, primes in rows:
        shift = indices[(conductor // prod(primes)) % (2*N+1)]
        exponent = (1 << shift) * prod((1 << indices[p])-1 for p in primes) * pow(2, -1, GROUP) % GROUP
        require(gcd(exponent, GROUP) == 1, "trace value does not generate the period subgroup")
        exponents[conductor] = exponent

    def counts(modulus):
        values = {exponent % modulus for exponent in exponents.values()}
        direct, reciprocal = set(), set()
        for value in values:
            smallest = largest = value
            for _ in range(1, N):
                value = 2*value % modulus
                smallest, largest = min(smallest, value), max(largest, value)
            direct.add(smallest)
            reciprocal.add(min(smallest, modulus-largest))
        return len(values), len(direct), len(reciprocal)

    full = counts(GROUP)
    require(full == counts(PRIMES[2]) == (1593, 1230, 1147), "trace power-orbit counts differ")
    masks = trace_units(rows)
    trace_translates(masks, indices)
    for conductor in (3, 983):
        value = polynomial(masks[conductor]).compose_mod(period, field)
        check_value(value, exponents[conductor]*period_log % group)
    return full


def check():
    certificate = json.loads((DATA / "degree-1229-period-cubic-logarithms.json").read_text())
    model = next(row for row in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
                 if row["q"] == 1024)
    anchor = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    require(model["modulus_hex"] == anchor["modulus_hex"], "different field for the primitive generator")
    field = polynomial(int(model["modulus_hex"], 16))
    period = polynomial(int(model["period_hex"], 16))
    primes = PRIMES[:3]
    group = prod(primes)
    require(certificate["modulus"] == group and certificate["primes"] == list(primes),
            "incorrect projection order")
    base = polynomial(2).pow_mod(GROUP // group, field)
    require(base.pow_mod(group, field) == 1 and
            all(base.pow_mod(group // p, field) != 1 for p in primes), "incorrect generator order")

    def check_value(value, exponent):
        require(0 <= exponent < group and
                value.pow_mod(GROUP // group, field) == base.pow_mod(exponent, field),
                "projected field power does not match the logarithm")

    def check_receipt(value, row):
        exponent = row["logarithm"]
        residues = [exponent % p for p in primes]
        require(residues == row["component_logs"], "incorrect component logarithms")
        check_collision(row["collision"], residues[-1], primes[-1])
        check_value(value, exponent)
        return exponent

    period_log = check_receipt(period, certificate["period"])
    require(gcd(period_log, group) == 1, "period does not generate the projected group")
    powers = tuple(pow(2, j, group) for j in range(N))
    counts = trace_statistics(period_log, group, check_value, period, field)
    require(certificate["trace_log_counts"] == list(counts), "incorrect archived trace counts")
    print(f"The Gauss period has logarithm {period_log} modulo {group}.")
    print("The 1593 trace values form 1230 Frobenius orbits and 1147 orbits up to inversion.")

    rows = certificate["cubic_models"]
    require([(row["u"], row["v"]) for row in rows] == [(29, 400), (461, 256)], "incorrect pair of models")
    for row in rows:
        u, v = row["u"], row["v"]
        root = polynomial(int(row["root_hex"], 16))
        sparse = modulus(N, (u, 2*u, v))
        require(sparse.compose_mod(root, field) == 0 and coordinate(sparse).compose_mod(root, field) == period,
                "wrong pentanomial or fixed Gauss embedding")
        b, t = root.pow_mod(u, field), root.pow_mod(v, field)
        divisor = (t*t+t+1) % field
        require(divisor != 0, "undefined rational parameter")
        w = (b+t)*divisor.xgcd(field)[1] % field
        require(w*w*(w+1) % field == b and (w*w+w+1) % field == (t*w) % field,
                "incorrect inverse parametrization")
        root_log = check_receipt(root, row["root"])
        w_log = check_receipt(w, row["parameter"])
        d = v & -v
        require(row["d"] == d, "incorrect Frobenius power")
        successor_log = (u*root_log-2*w_log) % group
        derived = {"w_plus_one": (w+1, successor_log),
                   "w_squared_plus_w_plus_one": ((w*w+w+1) % field, (v*root_log+w_log) % group),
                   "one_plus_root_to_v_over_d": (1+root.pow_mod(v//d, field),
                                                 (2*successor_log-w_log)*pow(d, -1, group) % group)}
        require(row["derived_logs"] == {name: exponent for name, (_, exponent) in derived.items()},
                "incorrect derived logarithms")
        for value, exponent in derived.values():
            check_value(value, exponent)
        ratio = root_log * pow(period_log, -1, group) % group
        height = min(min(x, group-x) for x in (ratio*r % group for r in powers))
        require(row["minimum_relative_residue"] == height, "incorrect least signed Frobenius residue")
        print(f"For (u,v)=({u},{v}), the root logarithm is {root_log} and the parameter logarithm is {w_log}.")


if __name__ == "__main__":
    check()
