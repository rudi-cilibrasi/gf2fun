"""Replay signed binary rotation bounds on degree-1229 pentanomial root orders.

Build with c++ -O3 -march=native -std=c++17 -fopenmp scripts/check_1229_necklace_order_bounds.cpp -lntl -o /tmp/necklace-orders.
Run with uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_necklace_order_bounds.py /tmp/necklace-orders.
Set OMP_NUM_THREADS to select the number of threads. A full run uses about 6.3 GiB.
"""

import argparse
import subprocess
from math import gcd
from pathlib import Path

from check_1229_power_images import SOURCE, verify_pair
from check_degree_1229 import KNOWN, N, check_known_order
from check_factor_base import irreducible, modulus


CASES = {"seventh": SOURCE, "third": (77, 646, 861), "elliptic": (136, 683, 819)}


def orbit_count(b):
    fixed = 0
    for shift in range(b):
        cycles = gcd(b, shift)
        fixed += (1 << cycles) * (1 + (b // cycles % 2 == 0))
    return fixed // (2 * b) - 1


def verify_small_radices():
    for b in range(8, 17):
        radix = (1 << b) - 1
        half = (b + 1) // 2
        padding = 1 << half
        covered = bytearray(radix)
        covered[0] = 1
        count = 0
        for first in range(1, radix // 3 + 1, 2):
            unsigned = [first * (1 << k) % radix for k in range(b)]
            orbit = [min(v, radix - v) for v in unsigned]
            if min(orbit) != first:
                continue
            count += 1
            second = min(orbit[b // 2], orbit[b // 2 + 1])
            for raw in (first, second):
                h = (raw & -raw).bit_length() - 1
                odd = raw >> h
                for k in range(half + 1):
                    for sign in (-1, 1):
                        exponent = sign * (1 << (k + h)) * odd
                        quotient, residue = divmod(exponent, radix)
                        if abs(quotient) > padding or k + h > 2 * b:
                            raise ArithmeticError("residue exponent exceeds the searched range")
                        covered[residue] = 1
        if count != orbit_count(b) or not all(covered):
            raise ArithmeticError(f"incomplete signed orbit cover for b={b}")


def replay(backend, taps, b, jb, mode):
    mask = sum(1 << k for k in (0, *taps, N))
    command = [str(backend.resolve()), str(b), str(jb), mode]
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True, bufsize=1) as process:
        process.stdin.write(f"{mask} {KNOWN}\n")
        process.stdin.close()
        lines = []
        for line in process.stdout:
            print(line, end="", flush=True)
            lines.append(line.split())
        if process.wait():
            raise ArithmeticError(f"backend failed in {mode} mode for taps {taps}")
    check_result(lines, b, jb, mode)


def check_result(lines, b, jb, mode):
    if not lines or lines[0][::2] != ["necklaces", "anchors", "capacity"]:
        raise ArithmeticError("missing orbit census")
    first = list(map(int, lines[0][1::2]))
    if first[0] != orbit_count(b):
        raise ArithmeticError("incorrect signed orbit count")
    if mode == "scan":
        limit = (1 << b) - 1
        baby_count = (limit // 3 + 1) // 2
        giant_count = (1 << jb) + 2 * (1 << ((b + 1) // 2)) + 1
        if first != [130150587, 260279317, 536870912]:
            raise ArithmeticError("incorrect number of stored anchors")
        last_baby = [line for line in lines if line[0] == "baby"][-1]
        if last_baby[1:3] != [f"{baby_count}/{baby_count}", str(first[1])]:
            raise ArithmeticError("incomplete baby table")
        last = lines[-1]
        if (last[:3] != ["giant", f"{giant_count}/{giant_count}", str(first[1])]
                or last[-2:] != ["0", "0"]):
            raise ArithmeticError("incomplete giant scan")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--candidate", choices=(*CASES, "both", "all"), default="both",
                        help="'both' replays the original seventh and third cases")
    parser.add_argument("--control-only", action="store_true")
    args = parser.parse_args()
    verify_small_radices()
    for name, taps in CASES.items():
        if args.candidate != "all" and args.candidate != name and not (
                args.candidate == "both" and name in ("seventh", "third")):
            continue
        if taps == SOURCE:
            verify_pair()
        else:
            f = modulus(N, taps)
            if not irreducible(f):
                raise ArithmeticError("candidate is reducible")
            check_known_order(f)
        replay(args.backend, taps, 19, 20, "control")
        if args.control_only:
            continue
        b, jb = 33, 32
        replay(args.backend, taps, b, jb, "scan")
        bound = 1 + 2 * N * ((1 << b) - 1) * (1 << jb)
        if (KNOWN * bound)**10000 <= 1 << 3627409:
            raise ArithmeticError("the claimed lower bound on the full order is too large")
        print(f"For taps {taps}, ord(r^K) > {bound} and ord(r) > 2^362.7409.")


if __name__ == "__main__":
    main()
