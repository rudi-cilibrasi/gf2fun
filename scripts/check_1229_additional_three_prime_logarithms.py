"""Verify three additional sparse-root logarithms in the fixed q=1024 Gauss field.

Run with uv run --no-project --with python-flint==0.9.0 python
scripts/check_1229_additional_three_prime_logarithms.py. All collision
certificates reduce to exact field exponentiation; no search table is needed.
"""
import csv
import gzip
import json
from math import prod

from check_1229_sparse_frobenius import SUPPORTS
from check_1229_three_prime_logarithms import check_collision, require
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import coordinate

TAPS = ((77, 646, 861), (166, 249, 332), (332, 726, 1089))


def main():
    receipt = json.loads((DATA / "degree-1229-additional-three-prime-logarithms.json").read_text())
    models = json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
    model = next(row for row in models if row["q"] == 1024)
    certified = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    require(int(model["modulus_hex"], 16) == int(certified["modulus_hex"], 16), "field mismatch")
    f = polynomial(int(model["modulus_hex"], 16))
    period = polynomial(int(model["period_hex"], 16))
    g = polynomial(2)
    primes = PRIMES[:3]
    m = prod(primes)
    require(receipt["primes"] == list(primes) and receipt["modulus"] == m, "modulus mismatch")
    records = receipt["roots"]
    require([tuple(r["taps"]) for r in records] == list(TAPS), "unexpected supports")
    rows = {r["common_row"] for r in records}
    with gzip.open(SUPPORTS, "rt") as fp:
        archive = {j: tuple(int(row[k]) for k in ("a", "b", "c"))
                   for j, row in enumerate(csv.DictReader(fp)) if j in rows}
    known = next(row for row in json.loads((DATA / "degree-1229-three-place-quotients.json").read_text())
                 if row.get("taps") == list(TAPS[0]))
    require(int(known["root_hex"], 16) == int(records[0]["root_hex"], 16)
            and known["common_row_rep"] == records[0]["common_row"], "three-place root differs")

    basis = []
    conj = period
    for _ in range(N):
        basis.append(conj)
        conj = conj*conj % f
    roots, logs = [], []
    for r in records:
        support = archive[r["common_row"]]
        side = r["orientation"]
        require(side in (0, 1), "invalid reciprocal orientation")
        taps = tuple(N-a for a in reversed(support)) if side else support
        require(taps == tuple(r["taps"]), "wrong common support row")
        code = int(r["normal_code_hex"], 16)
        require(0 < code < 2**N, "invalid normal-basis coefficient vector")
        root = polynomial(0)
        for j, element in enumerate(basis):
            if (code >> j) & 1:
                root += element
        require(root == polynomial(int(r["root_hex"], 16)), "incorrect fixed-coordinate root")
        sparse = modulus(N, taps)
        require(sparse.compose_mod(root, f) == 0 and coordinate(sparse).compose_mod(root, f) == period,
                "wrong sparse polynomial or Gauss embedding")
        residues = r["component_logs"]
        require(len(residues) == len(primes), "incorrect number of residues")
        for p, e in zip(primes, residues):
            b = g.pow_mod(GROUP//p, f)
            require(b != 1 and 0 < e < p and b.pow_mod(e, f) == root.pow_mod(GROUP//p, f),
                    f"incorrect field logarithm for {taps} at {p}")
        check_collision(r["search_witness"], residues[-1], primes[-1])
        log = sum((m//p)*e*pow(m//p, -1, p) for p, e in zip(primes, residues)) % m
        require(log == r["logarithm_modulo_product"] and
                g.pow_mod((GROUP//m)*log, f) == root.pow_mod(GROUP//m, f),
                f"incorrect combined logarithm for {taps}")
        print(f"{taps} has logarithm {log} modulo {m}, with prime residues {residues}.")
        roots.append(root)
        logs.append(log)

    shift = receipt["seventh_power_frobenius"]
    require(0 <= shift < N and roots[1].pow_mod(7, f) == roots[2].pow_mod(2**shift, f),
            "incorrect full-field seventh-power identification")
    require((7*logs[1]-pow(2, shift, m)*logs[2]) % m == 0, "seventh-power logarithms differ")
    print(f"The seventh power of the second root is the 2^{shift}-th power of the third.")


if __name__ == "__main__":
    main()
