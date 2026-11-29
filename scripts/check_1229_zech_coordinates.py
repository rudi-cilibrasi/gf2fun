"""Verify the quartic Zech coordinate, its octic norm and the translated orders.

Build scripts/census_1229_factor_base.cpp with NTL and OpenMP and pass the
executable as the sole argument. Python requires python-flint and numpy.
"""

import argparse
import json
import subprocess
from collections import Counter
from math import gcd, prod
from pathlib import Path

from check_1229_factor_base_orders import EXPECTED_DEGREES
from check_1229_subspace_partners import certificate_field
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of


B = polynomial(0x1B)
P = polynomial(0x15F)
CUBIC = polynomial(0xD)
PHI3 = polynomial(7)


def check_torus(field):
    model, = (m for m in json.loads((DATA / "degree-1229-quaternary-models.json").read_text())
              if m["id"] == 21149)
    ambient = polynomial(int(model["binary_modulus_hex"], 16))
    g = polynomial(int(model["certified_generator_hex"], 16))
    omega = polynomial(int(model["constant_generator_hex"], 16))
    b, y = B.compose_mod(g, ambient), P.compose_mod(g, ambient)
    if field.compose_mod(g, ambient) or (omega**2+omega+1) % ambient:
        raise ArithmeticError("the binary generator or quaternary constant fails its equation")
    q = GROUP+2
    primes = json.loads((DATA / "degree-2458-projective-orders.json").read_text())["relative_primes"]
    if prod(primes) != q or len(set(primes)) != 4:
        raise ArithmeticError("incorrect relative-group factorization")
    z = b+omega
    if z.pow_mod(q, ambient) != y or z.pow_mod(q-1, ambient) != z+1:
        raise ArithmeticError("incorrect norm or conjugate")
    u = z*(z+1).xgcd(ambient)[1] % ambient
    if u.pow_mod(q//3, ambient) != omega:
        raise ArithmeticError("the distinguished cube root has the wrong orientation")
    expected = (polynomial(1), b**2 % ambient, (b+1)**2 % ambient)
    for j, (index, numerator) in enumerate(zip((1, 3, 1), expected, strict=True)):
        t = u*omega**j % ambient
        if t.pow_mod(q, ambient) != 1:
            raise ArithmeticError("element outside the norm-one torus")
        if prod(p for p in primes if t.pow_mod(q//p, ambient) == 1) != index:
            raise ArithmeticError("unexpected relative order")
        if (t+t.pow_mod(q-1, ambient))*y % ambient != numerator:
            raise ArithmeticError("the torus traces do not match their numerators")


def normalized_rows():
    field, g, base, logs = certificate_field()
    if (not irreducible(P) or B != (g+1)**2*PHI3 or B+1 != g*CUBIC
            or P != B**2+B+1 or B**3+1 != (B+1)*P):
        raise ArithmeticError("a Zech coordinate identity fails")
    exponent = (2*logs[3]+logs[7]) % COFACTOR
    if (gcd(exponent, COFACTOR) != 1 or B.pow_mod(KNOWN, field) != base.pow_mod(exponent, field)
            or any(B.pow_mod(GROUP//p, field) == 1 for p in PRIMES)):
        raise ArithmeticError("the quartic residue is not certified primitive")
    if len({pow(2, j, 1229) for j in range(1228)}) != 1228:
        raise ArithmeticError("incorrect cyclotomic degree")
    half_trace, power = polynomial(0), P
    for _ in range(615):
        half_trace += power
        power = power.pow_mod(4, field)
    if half_trace != B:
        raise ArithmeticError("the octic half-trace does not give the primitive quartic")

    linear_base = {h for h in logs if 20 % (h.bit_length()-1) == 0}
    if Counter(h.bit_length()-1 for h in linear_base) != EXPECTED_DEGREES:
        raise ArithmeticError("incomplete binary linear-norm base")
    b_logs, b_split, residues = {}, set(), {}
    for h in sorted(linear_base):
        f = polynomial(h)(B)
        factors = [(mask_of(t), e) for t, e in f.factor()[1]]
        missing = {t for t, e in factors if t not in logs}
        if h in (3, 7) and missing != ({0xD} if h == 3 else {0x15F}):
            raise ArithmeticError("a Zech direction leaves unexpected inputs")
        if missing:
            continue
        if all(t in linear_base for t, _ in factors):
            b_split.add(h)
        value = sum(e*logs[t] for t, e in factors) % COFACTOR
        b_logs[h] = value
        residues[mask_of(f)] = value
    counts = Counter(h.bit_length()-1 for h in b_logs)
    if counts != {1: 1, 5: 4, 10: 42, 20: 2155}:
        raise ArithmeticError(f"incorrect quartic-coordinate counts {counts}")

    p_logs = {}
    for h in sorted(linear_base):
        # F(P) = (F(Phi_3))(B). If every root is in the constant field,
        # each intermediate Phi_3-preimage also lies in that field.
        factors = [(mask_of(t), e) for t, e in polynomial(h)(PHI3).factor()[1]]
        if not all(t in b_split for t, _ in factors):
            continue
        value = sum(e*b_logs[t] for t, e in factors) % COFACTOR
        f = polynomial(h)(P)
        if f.gcd(f.derivative()) != 1:
            raise ArithmeticError("unexpected ramified split fibre")
        p_logs[h] = value
        residue = mask_of(f)
        if residue in residues and residues[residue] != value:
            raise ArithmeticError("two representations give different logs")
        residues[residue] = value
    if Counter(h.bit_length()-1 for h in p_logs) != {5: 4, 10: 7, 20: 42}:
        raise ArithmeticError("incorrect octic split-fibre census")
    return field, b_logs, p_logs, residues


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    args = parser.parse_args()
    field, b_logs, p_logs, residues = normalized_rows()
    check_torus(field)
    data = [" ".join(map(str, (mask_of(field), *PRIMES)))]
    data.extend(f"{m} {e}" for m, e in residues.items())
    proc = subprocess.run([args.backend.resolve(), "--residues"], input="\n".join(data)+"\n",
                          text=True, capture_output=True, check=True)
    rows = [tuple(map(int, line.split())) for line in proc.stdout.splitlines()]
    if [m for m, _, _ in rows] != list(residues):
        raise ArithmeticError("incomplete field replay")
    flags = {m: flag for m, _, flag in rows}
    for name, source, logs in (("quartic", B, b_logs), ("octic", P, p_logs)):
        counts = Counter(flags[mask_of(polynomial(h)(source))] for h in logs)
        print(f"{name}: {len(logs)} unit projected logarithms, known-index masks {dict(counts)}")
        exceptional = {h: flags[mask_of(polynomial(h)(source))] for h in logs
                       if flags[mask_of(polynomial(h)(source))]}
        if exceptional != ({0x1E7BE9: 2} if name == "quartic" else {}):
            raise ArithmeticError("unexpected individual index")
    print("Verified a primitive quartic coordinate and torus indices 1, 3 and 1.")


if __name__ == "__main__":
    main()
