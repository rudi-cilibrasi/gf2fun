"""Replay the root and rational-parameter logs for the (26, 51, 615) pentanomial."""

import json
from math import gcd, prod

from check_1229_three_prime_logarithms import check_collision, require
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import coordinate


def main():
    receipt = json.loads(
        (DATA / "degree-1229-monomial-root-logarithms.json").read_text()
    )
    taps = (26, 51, 615)
    census = json.loads((DATA / "degree-1229-quadratic-curve-census.json").read_text())
    places = census["roots"]
    (entry,) = [row for row in places if row["taps"] == list(taps)]
    require(
        [589, -1, 1177, -26, 1, list(taps)] in entry["models"],
        "incorrect quadratic model",
    )
    (model,) = [
        r
        for r in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
        if r["q"] == 1024
    ]
    primitive = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    require(
        model["modulus_hex"] == primitive["modulus_hex"], "wrong certified generator"
    )
    f = polynomial(int(model["modulus_hex"], 16))
    r = polynomial(int(receipt["root_hex"], 16))
    sparse = modulus(N, taps)
    require(
        receipt["taps"] == list(taps)
        and receipt["gauss_embedding_shift"] == 0
        and sparse.compose_mod(r, f) == 0
        and coordinate(sparse).compose_mod(r, f)
        == polynomial(int(model["period_hex"], 16)),
        "incorrect root or Gauss embedding",
    )
    denominator = 1 + r.pow_mod(589, f)
    factor = r.pow_mod(26, f) * denominator % f
    require(factor != 0, "undefined rational parameter")
    w = factor.xgcd(f)[1] % f
    require(r * w * (w + 1) % f == 1, "incorrect Artin–Schreier equation")
    primes = PRIMES[:3]
    m = prod(primes)
    require(
        receipt["modulus"] == m and receipt["primes"] == list(primes),
        "different projected group",
    )
    base = polynomial(2).pow_mod(GROUP // m, f)
    archive = json.loads(
        (DATA / "degree-1229-height-two-gauss-bridge.json").read_text()
    )
    anchor = next(row for row in archive["elements"] if row["name"] == "W0")
    require(
        gcd(anchor["logarithm"], m) == 1
        and polynomial(int(anchor["power_basis_hex"], 16)).pow_mod(GROUP // m, f)
        == base.pow_mod(anchor["logarithm"], f),
        "incorrect height-two anchor",
    )
    require(
        base.pow_mod(m, f) == 1 and all(base.pow_mod(m // p, f) != 1 for p in primes),
        "incorrect projected order",
    )

    def check(value, row):
        exponent = row["logarithm"]
        require(
            0 <= exponent < m
            and value.pow_mod(GROUP // m, f) == base.pow_mod(exponent, f),
            "logarithm fails original-field exponentiation",
        )
        require(
            row["log_to_height_two_anchor"]
            == exponent * pow(anchor["logarithm"], -1, m) % m,
            "incorrect anchor normalization",
        )
        require(
            row["known_prime_order_tests"]
            == [value.pow_mod(GROUP // p, f) != 1 for p in PRIMES]
            and row["nontrivial_cofactor_projection"]
            == (value.pow_mod(prod(PRIMES), f) != 1),
            "incorrect order-component test",
        )
        return exponent

    logs = []
    require(set(receipt["direct"]) == {"r", "W"}, "incorrect direct entries")
    for name, value in [("r", r), ("W", w)]:
        row = receipt["direct"][name]
        exponent = check(value, row)
        require(
            row["residues"] == [exponent % p for p in primes], "incorrect CRT residues"
        )
        check_collision(row["collision"], exponent % primes[-1], primes[-1])
        logs.append(exponent)
        print(f"{name} has logarithm {exponent} modulo {m}.")
    root_log, w_log = logs
    terms = {
        "W+1": (w + 1, -root_log - w_log),
        "1+r^589": (denominator, -26 * root_log - w_log),
    }
    require(set(terms) == set(receipt["derived"]), "incorrect derived entries")
    for name, (value, exponent) in terms.items():
        require(
            check(value, receipt["derived"][name]) == exponent % m,
            "incorrect derived exponent",
        )
    print(
        "Verified both derived logarithms, the common Gauss embedding and all four sets of order tests."
    )


if __name__ == "__main__":
    main()
