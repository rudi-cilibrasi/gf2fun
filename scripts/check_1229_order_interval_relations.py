"""Certify an interval for the order of the projected Seroussi root.

Build with c++ -O3 -march=native -std=c++17 -fopenmp scripts/check_1229_order_interval_relations.cpp -lntl -o /tmp/order-interval.
Run with uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_order_interval_relations.py /tmp/order-interval.
The default run uses an 8 GiB Bloom filter. The larger Seroussi interval uses
16 GiB with --baby-bits 31 --giant-bits 35. Set OMP_NUM_THREADS to choose the thread count.
"""

import argparse
import subprocess
from math import gcd, prod
from pathlib import Path

from check_1229_power_images import SOURCE, verify_pair
from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, check_known_order
from check_factor_base import irreducible, modulus
from period_coordinate import CANDIDATES


def run(backend, taps, b, j, mode):
    source = " ".join(map(str, (KNOWN,*taps)))
    subprocess.run([backend.resolve(),str(b),str(j),mode], input=source, text=True, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--plain", action="store_true", help="use all baby positions without wheeling")
    parser.add_argument("--control-only", action="store_true", help="only check the planted interior collisions")
    parser.add_argument("--baby-bits", type=int, default=30, choices=range(10,32), metavar="B",
                        help="use a Bloom filter with 2^B eight-byte entries")
    parser.add_argument("--giant-bits", type=int, default=32, choices=range(10,45), metavar="J",
                        help="test 2^J giant positions")
    parser.add_argument("--taps", type=int, nargs=3, metavar=("A","B","C"), default=CANDIDATES["seroussi"])
    args = parser.parse_args()
    taps = tuple(args.taps)
    if not 0 < taps[0] < taps[1] < taps[2] < N:
        raise ValueError("expected three distinct increasing interior exponents")
    f = modulus(N,taps)
    if not irreducible(f):
        raise ArithmeticError("the specified pentanomial is reducible")
    check_known_order(f)
    if taps == SOURCE:
        verify_pair()
    for mode in ("control","wheel-control"):
        run(args.backend,taps,20,21,mode)
    if args.control_only:
        return
    primes = (3,5,7,11,13,17)
    if gcd(GROUP,prod(primes)) != 1:
        raise ArithmeticError("the wheel contains a possible order prime")
    period = 4*prod(primes)
    allowed = 2*prod(p-1 for p in primes)
    b, j = args.baby_bits, args.giant_bits
    plain = args.plain
    if not plain and 1 << b < allowed:
        parser.error("the baby table is too small for one complete wheel period")
    width = (1<<b) if plain else period*((1<<b)//allowed)
    bound = 1+2*N*width*(1<<j)
    if gcd(COFACTOR,bound) != 1:
        raise ArithmeticError("the first remaining progression term divides the cofactor nontrivially")
    run(args.backend,taps,b,j,"actual" if plain else "wheel")
    print(f"For taps {taps}, ord(r^K) > {bound}, and ord(r) > 2^{(KNOWN*bound).bit_length()-1}.")


if __name__ == "__main__":
    main()
