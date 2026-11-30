"""Verify the numerical logarithms of both Seroussi dyadic norms at the first three primes.

Requires python-flint. The --rebuild-places option also reconstructs both
original places and their norm coordinates from the degree-1229 sparse root.
"""

import argparse
import json
from math import gcd, prod
import os
from pathlib import Path
import subprocess

from check_1229_seroussi_norm_coordinates import check as rebuild_places
from check_1229_seven_integer_relations import get_field
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check(full, search, jobs):
    if full:
        rebuild_places()
    field, roots, sparse_logs, modulus = get_field()
    p = PRIMES[2]
    receipt = json.loads((DATA / "degree-1229-seroussi-dyadic-primary.json").read_text())
    coordinates = json.loads((DATA / "degree-1229-seroussi-two-norm-coordinates.json").read_text())
    bridge = json.loads((DATA / "degree-1229-height-two-gauss-bridge.json").read_text())
    w0_data, = [r for r in bridge["elements"] if r["name"] == "W0"]
    w0 = polynomial(int(w0_data["power_basis_hex"], 16))
    require(receipt["modulus"] == modulus == prod(PRIMES[:3]) and receipt["third_prime"] == p,
            "incorrect projected group")
    require(bridge["modulus"] == modulus and gcd(w0_data["logarithm"], modulus) == 1,
            "incorrect anchor residue")
    g, seroussi = roots[0], roots[2]
    projected = w0.pow_mod(GROUP//p, field)
    values = {key: polynomial(int(row["g_coordinate"], 16)) for key, row in coordinates["norms"].items()}
    require(values["A"] == values["D"] * seroussi.pow_mod(10 << 20, field) % field,
            "incorrect exact sparse-root quotient")

    i, j, u, sign = (receipt[name] for name in ("signed_baby", "giant", "frobenius", "sign"))
    stride = receipt["giant_stride"]
    require(0 <= i < receipt["search_babies"] and j >= 0 and 0 <= u < N and sign in (-1, 1),
            "invalid collision coordinates")
    require(receipt["trace_exponents"] == list(range(1, 112, 2)), "invalid trace channels")
    target = values["D"].pow_mod(GROUP//p, field)
    left = target * projected.pow_mod(j*stride % p, field) % field
    right_exponent = sign*(2*i+1)*pow(2, u, p) % p
    require(left == projected.pow_mod(right_exponent, field), "false signed Frobenius collision")
    recovered = (right_exponent-j*stride) % p
    require(recovered == receipt["norms"]["D"]["log_W0_mod_third"], "wrong denominator logarithm")
    if search:
        inputs = " ".join(str(mask_of(x)) for x in (field, projected, target)) + f" {p}\n"
        env = dict(os.environ, OMP_NUM_THREADS=str(jobs))
        subprocess.run([search, "18", "131072", "262144", "1", "--control"],
                       input=inputs, text=True, check=True, env=env)
        chunk = receipt["giant_chunk"]
        result = subprocess.run([search, "31", str(receipt["search_babies"]), str(chunk), str(j//chunk+1)],
                                input=inputs, text=True, check=True, env=env, stdout=subprocess.PIPE)
        require(result.stdout.split()[:2] == ["log", str(recovered)], "search replay disagrees")
    root_log = sparse_logs[2] * pow(w0_data["logarithm"], -1, modulus) % modulus
    require((recovered + (10<<20)*root_log) % p == receipt["norms"]["A"]["log_W0_mod_third"],
            "wrong numerator logarithm")

    for key, value in values.items():
        row = receipt["norms"][key]
        anchor_log, generator_log = row["log_W0_mod_three"], row["log_g_mod_three"]
        small = coordinates["norms"][key]["log_W0_small"]
        require(0 <= anchor_log < modulus and 0 <= generator_log < modulus and
                [anchor_log % prime for prime in PRIMES[:3]] == small+[row["log_W0_mod_third"]] and
                generator_log == anchor_log*w0_data["logarithm"] % modulus, "incorrect CRT lift")
        actual = value.pow_mod(GROUP//modulus, field)
        require(actual == w0.pow_mod((GROUP//modulus)*anchor_log, field)
                == g.pow_mod((GROUP//modulus)*generator_log, field),
                "projected powers disagree in the binary field")
        print(f"w({key}) has logarithm {anchor_log} to W0 and {generator_log} to g modulo {modulus}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild-places", action="store_true", help="also verify the original norm embeddings")
    parser.add_argument("--search", type=Path, metavar="BACKEND",
                        help="also replay the 16-GiB signed search with search_1229_signed_orbit_log.cpp")
    parser.add_argument("--jobs", type=int, default=2, help="threads for the optional search")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    check(args.rebuild_places, args.search.resolve() if args.search else None, args.jobs)
