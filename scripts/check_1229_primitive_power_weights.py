"""Check explicit primitive degree-1229 polynomials in the certified q=1024 field.

Run with python-flint. The full independent certificate for the original
generator is replayed by check_1229_q1024_logs.py.
"""
import argparse
import json
import subprocess
from math import gcd, isqrt
from pathlib import Path

from check_degree_1229 import GROUP, N
from check_factor_base import polynomial

DATA = Path(__file__).resolve().parents[1] / "data"


def scan(backend, shift, first, last, modulus, minima):
    if not (0 <= shift < N and 1 <= first <= last <= 9999999 and first % 2 and last % 2):
        raise ValueError("scan bounds must be positive odd integers through 9,999,999")
    count = (last-first)//2 + 1
    expected_units = count
    for p in (36871, 46703):
        expected_units -= ((last//p+1)//2 - ((first-1)//p+1)//2)
    result = subprocess.run([backend.resolve()], input=f"{modulus} {shift} {first} {last}\n",
                            check=True, capture_output=True, text=True)
    total, units, weight, odd, unit_weight, unit_odd = map(int, result.stdout.split())
    if (total, units) != (count, expected_units):
        raise ArithmeticError("incomplete power scan")
    if first == 1 and last == 9999999 and shift in minima:
        if (weight, odd) != minima[shift] or (unit_weight, unit_odd) != (weight, odd):
            raise ArithmeticError("the complete scan disagrees with the archived minimum")
    print(f"Checked {total} minimal polynomials. Minimum weight {weight} at {odd}.")
    if units:
        print(f"Of these, {units} are primitive. Minimum primitive weight {unit_weight} at {unit_odd}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", type=Path, help="also enumerate a range with the NTL backend")
    parser.add_argument("--shift", type=int, default=83, help="use multiplier 2^shift+1, or 1 at zero")
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--last", type=int, default=9999999)
    args = parser.parse_args()
    archive = json.loads((DATA / "degree-1229-primitive-power-weights.json").read_text())
    certificate = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    modulus = polynomial(int(certificate["modulus_hex"], 16))
    if archive["field_certificate"] != "degree-1229-q1024-certificate.json" or modulus.degree() != N:
        raise ArithmeticError("incorrect certified generator field")
    minima = {shift: (weight, odd) for shift, weight, odd in archive["block_minima"]}
    shifts = {0} | {t for t in range(53, 282) if all(t % j for j in range(2, isqrt(t)+1))}
    if (len(archive["block_minima"]) != len(minima) or set(minima) != shifts
            or any(not (1 <= m <= 9999999 and m % 2 and gcd(m, GROUP) == 1) for _, m in minima.values())
            or min(w for w, _ in minima.values()) != archive["least_recorded_weight"]):
        raise ArithmeticError("inconsistent search ranges or recorded minima")
    if args.scan:
        scan(args.scan, args.shift, args.first, args.last, int(certificate["modulus_hex"], 16), minima)
    seen = set()
    for row in archive["witnesses"]:
        shift, multiplier = row["shift"], row["odd_multiplier"]
        if shift <= 0 or multiplier <= 0 or multiplier % 2 != 1:
            raise ArithmeticError("invalid exponent parameters")
        exponent = ((1 << shift) + 1) * multiplier
        if gcd(exponent, GROUP) != 1:
            raise ArithmeticError("the exponent does not preserve primitivity")
        root = polynomial(2).pow_mod(exponent, modulus)
        mask = int(row["minimal_polynomial_hex"], 16)
        if (mask in seen or mask.bit_length() != N+1 or not mask & 1
                or mask.bit_count() != row["weight"] or polynomial(mask).compose_mod(root, modulus) != 0):
            raise ArithmeticError("incorrect coefficient mask, weight, or root")
        seen.add(mask)
        print(f"Verified primitive degree {N}, weight {mask.bit_count()}, "
              f"exponent {multiplier}*(2^{shift}+1).")
    if not seen or min(row["weight"] for row in archive["witnesses"]) != archive["least_recorded_weight"]:
        raise ArithmeticError("incorrect reported minimum among the recorded polynomials")


if __name__ == "__main__":
    main()
