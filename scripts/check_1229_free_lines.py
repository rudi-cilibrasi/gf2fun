"""Check geometric halving on all third-round inputs in the paired descents.

Run check_1229_paired_descents.py first for the parent identities and degrees.
Pass builds of degree_1229_dyadic.cpp and check_1229_free_lines.cpp.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import json
from math import comb, gcd
from pathlib import Path
import subprocess

from check_1229_complete_factor_base_logs import GROUP, PRIMES
from check_1229_product_lines import children, require
from check_factor_base import DATA


def bounds():
    q, Q, S = 1024, 2**140, 2**70
    d = 24*q*(q*q-1)
    genus = 1+(q+2)*d
    require(d == 25769779200 and S*S == Q, "cover parameters")
    require(PRIMES[:2] == (36871, 46703) and min(PRIMES[2:]) > 2**71,
            "known prime sizes")
    require(gcd(GROUP, Q-1) == 1, "infinity ramification")
    # The twelve-factor theorem and prime floor are used as proved in the text.
    rho = Fraction(1, 36871)+Fraction(1, 46703)+Fraction(14, 2**71)
    lost = 4*1029*((Q+1)*rho+16*(2*genus+1229*(d//4))*S)
    require(7+4*71*1025*(1+S) < 2**91 and 280*2**32 < 2**42, "mask exclusions")
    available = (Q+1-2*genus*S-lost)/d - 2**91 - 2**42
    require(available > 2**105, "insufficient parameters")
    counts = [comb(3, j)*1025**(3-j)*4**j for j in range(4)]
    require(counts == [1076890625, 12607500, 49200, 64]
            and 3*sum(counts) == 3268642167 < 2**32, "support size")
    v = 1025-4*q
    require(560*q**3+280*q**2*v+140*q*v*v == 1051679928320, "denominator")
    print("available parameters per line >=", int(available), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True)
    parser.add_argument("--check", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    bounds()
    model = json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())
    modulus = int(model["modulus_hex"], 16)
    rows = json.loads((DATA/"degree-1229-paired-descents.json").read_text())
    require(len(rows) == 3, "row count")

    def verify(block):
        text = "".join(f"{p} {j}\n" for p, j in block)
        proc = subprocess.run([args.check.resolve()], text=True, input=text,
                              stdout=subprocess.PIPE, check=True)
        require(proc.stdout == "".join(f"{p} 1029\n" for p, _ in block), "coverage")
        return len(block)*1029

    for i, row in enumerate(rows, 1):
        parents = children(args.dyadic, modulus, int(row["hit"][-1], 16), row["first"])
        pairs = list(zip(parents, row["last"], strict=True))
        with ThreadPoolExecutor(args.jobs) as pool:
            total = sum(pool.map(verify, [pairs[k:k+8] for k in range(0, len(pairs), 8)]))
        require(total == 1058841, "total")
        print(i, total, "geometric tests passed", flush=True)


if __name__ == "__main__":
    main()
