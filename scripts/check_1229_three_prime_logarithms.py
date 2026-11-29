"""Verify actual sparse-root logarithms modulo three certified factors of 2^1229-1.

check_1229_q1024_logs.py certifies the primitive generator X in this model.
Given the three residues, all computations here reduce to field exponentiation.
"""
import json
from math import prod

from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import CANDIDATES


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check_collision(witness, logarithm, prime):
    baby = witness["baby_index"]
    giant = witness["giant_index"]
    shift = witness["frobenius"]
    sign = witness["sign"]
    stride = witness["stride"]
    eta = witness.get("eta", 1)
    twist = witness.get("twist", 0)
    require(baby >= 0 and giant >= 0 and 0 <= shift < N and sign in (-1, 1)
            and 0 < stride < prime and 0 <= twist < 12, "invalid collision parameters")
    require(witness["prime"] == prime and witness["log"] == logarithm,
            "collision record differs from logarithm")
    if eta != 1:
        quotient = 24*N
        require((prime-1) % quotient == 0 and eta == pow(7, (prime-1)//quotient, prime),
                "incorrect multiplier defining the additional symmetry")
        signed_frobenius = {s*pow(2, k, prime) % prime for s in (1, -1) for k in range(N)}
        require(len(signed_frobenius) == 2*N and pow(eta, 12, prime) in signed_frobenius
                and all(pow(eta, j, prime) not in signed_frobenius for j in (4, 6)),
                "incorrect order of the multiplier modulo signed Frobenius")
    else:
        require(twist == 0, "unexpected twist for conventional Frobenius collision")
    found = sign*(1 << shift)*pow(eta, twist, prime)*(2*baby+1)-stride*giant
    require(found % prime == logarithm, "incorrect collision exponent")


def main():
    receipt = json.loads((DATA / "degree-1229-three-prime-logarithms.json").read_text())
    certificate = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    models = json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
    model = next(row for row in models if row["q"] == 1024)
    require(int(certificate["modulus_hex"], 16) == int(model["modulus_hex"], 16),
            "the two field records differ")
    f = polynomial(int(model["modulus_hex"], 16))
    g = polynomial(2)
    primes = PRIMES[:3]
    m = prod(primes)
    require(receipt["modulus"] == m and receipt["primes"] == list(primes) and GROUP % m == 0,
            "incorrect logarithm modulus")
    require(set(receipt["roots"]) == {"product", "seroussi"}, "unexpected set of roots")
    projected = {}
    for name, record in receipt["roots"].items():
        r = polynomial(int(model["sparse_root_hex"][name], 16))
        require(modulus(N, CANDIDATES[name]).compose_mod(r, f) == 0, f"incorrect root for {name}")
        residues = record["component_logs"]
        require(len(residues) == len(primes), "incorrect number of residues")
        for p, e in zip(primes, residues):
            base = g.pow_mod(GROUP//p, f)
            require(base != 1 and 0 < e < p and base.pow_mod(e, f) == r.pow_mod(GROUP//p, f),
                    f"incorrect logarithm at prime {p} for {name}")
        projected[name] = r.pow_mod(GROUP//m, f)
        check_collision(record["search_witness"], residues[-1], primes[-1])
        combined = sum(e*(m//p)*pow(m//p, -1, p) for p, e in zip(primes, residues)) % m
        require(combined == record["logarithm_modulo_product"]
                and g.pow_mod(combined*(GROUP//m) % GROUP, f) == projected[name],
                "CRT field verification failed")
        print(f"{name} has logarithm {combined} modulo {m}, with prime residues {residues}.")

    v = g.pow_mod(GROUP//m, f)
    require(projected["product"].pow_mod(14825003305, f) * v.pow_mod(7851671285, f) % f
            == projected["seroussi"].pow_mod(1168805533, f), "joint short relation failed")


if __name__ == "__main__":
    main()
