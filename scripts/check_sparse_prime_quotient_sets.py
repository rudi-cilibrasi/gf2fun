"""Verify three minimum-weight witnesses and their rational images.

Without --backend, check the sparse-root order by independent packed binary
arithmetic. With --backend, also verify the entire rational-function result.
Use --prime-proof full to fetch and check the original integer certificates.
"""
import argparse
import hashlib
import json
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from flint import fmpz

from check_prime_cofactor_five_term_orders import require, trinomial_divisor, x_power
from check_primitive_low_tail_orbits import check_certificate
from check_1229_quaternary_norm_pairs import SUBSET


DATA = Path(__file__).resolve().parents[1] / "data/sparse-prime-quotient-sets.json"


def check_field(n, row, factors):
    taps = row["taps"]
    require(n % 8 in (3, 5) and trinomial_divisor(n, row["trinomial_divisor"]),
            "Swan exception lacks its stated factor")
    require(x_power(n, taps, 1 << n) == 2, "full Frobenius power failed")
    G = (1 << n)-1
    width = (n+7)//8
    for p, receipt in zip(factors, row["prime_index_powers"], strict=True):
        value = x_power(n, taps, G//p)
        digest = hashlib.sha256(value.to_bytes(width, "little")).hexdigest()
        require(value != 1 and [value.bit_count(), digest] == receipt, "incorrect prime-index power")
    print(f"{n}: minimum primitive weight five; {len(factors)} nonidentity prime-index powers.", flush=True)


def check_quotients(backend, n, row):
    height = row["height"]
    masks = row["seed_masks"]
    if masks == "all nonsquares":
        masks = [t for t in range(2, 1 << (height+1)) if t & 0xaaaaaaaa]
    require(2 in masks and len(masks) == len(set(masks)), "invalid seed masks")
    labels = (1 << (height+1))-1
    small = row["small_prime_factors"]
    inputs = [n, *row["taps"], height, len(small), len(masks), *small, *masks]
    run = subprocess.run([backend.resolve()], input=" ".join(map(str, inputs))+"\n",
                         text=True, capture_output=True, check=True)
    lines = [list(map(int, line.split())) for line in run.stdout.splitlines()]
    expected = [[row["irreducible_places"], 2*len(masks)]]
    expected.extend([labels, weight, tests] for (weight, digest), tests in
                    zip(row["prime_index_powers"], row["separating_trace_counts"], strict=True))
    require(lines == expected, "NTL projection census or power-trace signature mismatch")
    count = 1 + 2*n*len(masks)
    require(count == row["signed_set_size"] and (n != 84211 or count == min(small)),
            "wrong primitive-quotient set size")
    print(f"{n}: all {(1 << (2*height+1))-2} nonconstant rational functions of "
          f"height at most {height} primitive; primitive-quotient set of {count} elements.", flush=True)


def check_completion_1229():
    n, size = 1229, 34413
    G = (1 << n)-1
    data = json.loads(DATA.with_name("degree-1229-quaternary-full-fibres-9-10.json").read_text())
    logs = {int(row["mask"], 16): int(row["exponent"]) for row in data["actual"]}
    values = [pow(logs[mask], n, G) for mask in SUBSET]
    require(len(values) == 14 and all(gcd(v, G) == 1 for v in values), "incorrect initial norms")
    require(all(gcd((a-b)*(a+b), G) == 1 for a, b in combinations(values, 2)),
            "initial signed orbits intersect at an order prime")

    def completes(k):
        v = pow(k, n, G)
        return gcd(k, G) == 1 and all(gcd((v-b)*(v+b), G) == 1 for b in values)

    require(next(k for k in range(1, 22) if completes(k)) == 21, "incorrect least exponent")
    p, q = 36871, 46703
    rest, remainder = divmod(G, p*q)
    require(remainder == 0 and gcd(rest, p*q) == 1, "small prime factors have unexpected multiplicity")
    require(all(rest % t for t in range(2*n+1, 10**8+1, 2*n)), "additional small factor")
    lower = G*Fraction(p-size,p)*Fraction(q-size,q)*(1-Fraction(47*size,10**8))
    require(2**1223 < lower and 2**1211 < lower/(2*n), "extension count failed")
    print("1229: exponent 21 completes 36871 elements; more than 2^1211 completions.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, help="compiled check_sparse_prime_quotient_sets.cpp")
    parser.add_argument("--degree", type=int, choices=(64381, 84211, 105269))
    parser.add_argument("--prime-proof", choices=("suffix", "full"))
    parser.add_argument("--cache", type=Path, help="directory for the downloaded PRIMO certificates")
    parser.add_argument("--gp", default="gp", help="PARI/GP executable for certificate arithmetic")
    args = parser.parse_args()
    sys.set_int_max_str_digits(0)
    rows = json.loads(DATA.read_text())
    require(set(rows) == {"64381", "84211", "105269"}, "incorrect list of degrees")
    check_completion_1229()
    with TemporaryDirectory() as tmp:
        for key, row in rows.items():
            n = int(key)
            if args.degree and n != args.degree:
                continue
            small = row["small_prime_factors"]
            P, rem = divmod((1 << n)-1, prod(small))
            require(not rem and P > max(small) and len(set(small)) == len(small)
                    and all(fmpz(p).is_prime() for p in [n, *small])
                    and len(str(P)) == row["cofactor_decimal_digits"], "incorrect factorization")
            require(gcd(*(p-1 for p in [*small, P])) == row["power_symmetry_max"],
                    "incorrect automorphism-group order")
            check_field(n, row, [*small, P])
            if args.backend:
                check_quotients(args.backend, n, row)
            if args.prime_proof:
                steps = check_certificate(P, row, args.cache or Path(tmp), args.gp, args.prime_proof)
                print(f"{n}: checked all {row['certificate_steps']} links, terminal prime "
                      f"and {steps} arithmetic steps.", flush=True)


if __name__ == "__main__":
    main()
