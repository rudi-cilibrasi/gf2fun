"""Replay the degree-1229 Dickson norms and all split q=4096 circles through the octic.

Build check_1229_dihedral_norms.cpp with -O3 -march=native -fopenmp -lntl and
check_1229_octic_norm_circles.cpp with -O3 -march=native. Pass the executables
in that order, followed by the --export-laws CSV from the combined partner verifier.
"""

import argparse
import csv
import gzip
import subprocess
from collections import Counter
from functools import cache
from math import gcd
from pathlib import Path

from check_1229_factor_base_orders import read_logs, read_table
from check_1229_partner_differences import read_offsets
from check_1229_power_images import split_log_table
from check_1229_subspace_partners import OCTIC, coefficient_degree
from check_1229_terminal_census import RECORD, TABLES, catalogue
from check_degree_1229 import COFACTOR
from check_factor_base import DATA


PENCILS = DATA / "degree-1229-dihedral-norms.csv.gz"


def multiply16(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return value


@cache
def dickson_at(m, c):
    if m < 2:
        return m * c
    u = dickson_at(m // 2, c)
    return multiply16(u, dickson_at(m // 2 + 1, c)) ^ c if m % 2 else multiply16(u, u)


def read_pencils():
    with gzip.open(PENCILS, "rt", newline="") as stream:
        reader = csv.DictReader(stream)
        if (
            reader.fieldnames
            != "j a b c alpha beta gamma delta d m_plus m_minus".split()
        ):
            raise ValueError("unexpected Dickson pencil header")
        rows = [tuple(int(row[k]) for k in reader.fieldnames) for row in reader]
    if len(rows) != 619 or len(set(rows)) != len(rows):
        raise ValueError("incorrect Dickson archive size")
    for j, a, b, c, alpha, beta, gamma, delta, d, mp, mm in rows:
        coefficients = (c, alpha, beta, gamma, delta)
        if (
            not 1 <= j <= 14
            or min(coefficients) < 0
            or max(coefficients) >= 16
            or a < 1
            or b < 1
            or mp != (a << j) + b
            or mm != abs((a << j) - b)
            or not mm
            or d != coefficient_degree(coefficients)
            or multiply16(alpha, delta) == multiply16(beta, gamma)
        ):
            raise ValueError("invalid Dickson pencil")
        for m in (mp, mm):
            if not any(
                v % m == 0 and dickson_at(v // m, c) == 0
                for v in (2**8 - 1, 2**8 + 1, 2**20 - 1, 2**20 + 1)
            ):
                raise ArithmeticError("the listed torus cannot supply the split fiber")
    return rows


def coefficients(source, numerator, multiplier):
    law = Counter(source)
    law.subtract({p: multiplier * e for p, e in numerator.items()})
    return {p: e for p, e in law.items() if e}


def pencil_equations(backend, modulus):
    rows = read_pencils()
    data = f"{modulus}\n{len(rows)}\n" + "".join(
        " ".join(map(str, row)) + "\n" for row in rows
    )
    run = subprocess.run(
        [backend, "pencils"], input=data, stdout=subprocess.PIPE, text=True, check=True
    )
    equations = {}
    for line in run.stdout.splitlines():
        i, k, *f = map(int, line.split())
        if (
            i in equations
            or not 0 <= i < len(rows)
            or len(f) < 2 * k + 1
            or len(f) != 2 * k + 1 + 2 * f[2 * k]
        ):
            raise ValueError("invalid Dickson factorization record")
        source = dict(zip(f[: 2 * k : 2], f[1 : 2 * k : 2]))
        numerator = dict(zip(f[2 * k + 1 :: 2], f[2 * k + 2 :: 2]))
        if any(8 % (p.bit_length() - 1) and 20 % (p.bit_length() - 1) for p in source):
            raise ArithmeticError("unexpected source factor degree")
        equations[i] = coefficients(source, numerator, 1 << min(rows[i][0], 10))
        if OCTIC not in equations[i]:
            raise ArithmeticError("the octic cancels from a claimed equation")
    if len(equations) != len(rows):
        raise ArithmeticError("incomplete Dickson replay")
    return [equations[i] for i in range(len(rows))]


def circle_equations(backend, field_backend, modulus):
    run = subprocess.run([backend], stdout=subprocess.PIPE, text=True, check=True)
    subprocess.run(
        [field_backend, "circles"],
        input=f"{modulus}\n" + run.stdout,
        text=True,
        check=True,
    )
    equations = {}
    centers = set()
    for line in run.stdout.splitlines():
        b, r, d, k, *f = map(int, line.split())
        if b in centers or not 0 <= b < 2**24 or not r or 24 % d or len(f) % 2:
            raise ArithmeticError("invalid split center")
        centers.add(b)
        source = dict(zip(f[: 2 * k : 2], f[1 : 2 * k : 2]))
        numerator = dict(zip(f[2 * k :: 2], f[2 * k + 1 :: 2]))
        if (
            sum((p.bit_length() - 1) * e for p, e in source.items()) != 4097 * d
            or sum((p.bit_length() - 1) * e for p, e in numerator.items()) != 9 * d
        ):
            raise ArithmeticError("incomplete circle factorization")
        law = coefficients(source, numerator, 1024)
        if not law.get(OCTIC):
            raise ArithmeticError("circle is missing its octic coefficient")
        equations[tuple(sorted(law.items()))] = law
    if len(centers) != 72 or len(equations) != 27:
        raise ArithmeticError("incorrect number of centers or norm equations")
    return list(equations.values())


def fixed_masks():
    masks = set(split_log_table()[1])
    for _, path, n, digest in TABLES:
        masks.update(p for p, _, _ in RECORD.iter_unpack(catalogue(path, n, digest)))
    linearized = dict(read_logs(DATA / "degree-1229-linearized-logs.csv.gz"))
    if len(linearized) != 173:
        raise ArithmeticError("incomplete additional logarithm table")
    masks.update(linearized)
    # The omitted H1 and N(gamma*T + delta) terms split in F16.
    if not {2, 3, 7, 19, 25, 31} <= masks:
        raise ArithmeticError("missing a fixed denominator logarithm")
    return masks


def variation(equations, fixed, prescribed):
    # Solve for a homogeneous perturbation which changes L(P) by one. Each
    # pivot is a unit modulo the *unfactored* C and is inverted only after a gcd.
    pivots = {}
    for law in equations:
        row = {
            p: e % COFACTOR
            for p, e in law.items()
            if p not in fixed and p not in prescribed and e % COFACTOR
        }
        rhs = -sum(e * prescribed.get(p, 0) for p, e in law.items()) % COFACTOR
        while row:
            p = max(row)
            c = row.pop(p)
            if p not in pivots:
                if gcd(c, COFACTOR) != 1:
                    raise ArithmeticError("nonunit pivot in the homogeneous system")
                inv = pow(c, -1, COFACTOR)
                pivots[p] = (
                    {a: v * inv % COFACTOR for a, v in row.items()},
                    rhs * inv % COFACTOR,
                )
                break
            other, target = pivots[p]
            rhs = (rhs - c * target) % COFACTOR
            for a, v in other.items():
                coeff = (row.get(a, 0) - c * v) % COFACTOR
                if coeff:
                    row[a] = coeff
                else:
                    row.pop(a, None)
        else:
            if rhs:
                raise ArithmeticError(
                    "the prescribed octic perturbation is inconsistent"
                )
    delta = dict(prescribed)
    for p, (row, rhs) in sorted(pivots.items()):
        delta[p] = (rhs - sum(v * delta.get(a, 0) for a, v in row.items())) % COFACTOR
    if (
        delta[OCTIC] != 1
        or set(delta) & fixed
        or any(
            sum(e * delta.get(p, 0) for p, e in row.items()) % COFACTOR
            for row in equations
        )
    ):
        raise ArithmeticError("the reconstructed null variation failed")
    return len(pivots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pencil_backend", type=Path)
    parser.add_argument("circle_backend", type=Path)
    parser.add_argument(
        "laws", type=Path, help="CSV exported by the combined octic partner verifier"
    )
    args = parser.parse_args()
    read_offsets(args.laws)
    with args.laws.open(newline="") as stream:
        prescribed = {
            int(row["mask"]): -int(row["slope"]) % COFACTOR
            for row in csv.DictReader(stream)
        }
    prescribed[OCTIC] = 1
    field, _ = read_table()
    pencils = pencil_equations(args.pencil_backend.resolve(), field)
    circles = circle_equations(
        args.circle_backend.resolve(), args.pencil_backend.resolve(), field
    )
    fixed = fixed_masks()
    used = fixed | set(prescribed) | {p for row in pencils for p in row}
    occurrences = Counter(p for row in circles for p in row)
    private = [
        sum(
            p.bit_length() == 25
            and p not in used
            and occurrences[p] == 1
            and gcd(e, COFACTOR) == 1
            for p, e in row.items()
        )
        for row in circles
    ]
    if (min(private), max(private)) != (612, 3711):
        raise ArithmeticError("incorrect private degree-24 factor counts")
    rank = variation(pencils + circles, fixed, prescribed)
    if rank != 629:
        raise ArithmeticError("incorrect count of unit pivots")
    print(
        f"Verified {len(pencils)} Dickson equations and {len(circles)} distinct equations from 72 split circles."
    )
    print(
        f"Private degree-24 factors per circle equation range from {min(private)} to {max(private)}."
    )
    print(
        f"The homogeneous perturbation changes the octic logarithm by one and uses {rank} unit pivots."
    )


if __name__ == "__main__":
    main()
