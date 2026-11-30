"""Reconstruct the 24 X_1(2,10) ECM starts on the degree-1229 cofactor.

The default checks the modular points, torsion, specializations and order of
the stage-two control. Pass --ecm /path/to/ecm to repeat all three controls
and the 24 production runs serially with GMP-ECM 7.0.5.
"""
import argparse
import hashlib
import json
from math import gcd, prod
import os
from pathlib import Path
import re
import subprocess

from flint import fmpz

from check_degree_1229 import COFACTOR, N, PRIMES
from check_1229_quadratic_elliptic_cardinalities import add, check, multiply


RECEIPT = Path(__file__).resolve().parents[1] / "data" / "degree-1229-quadratic-torsion-ecm.json"


def unit(value, n):
    divisor = gcd(value, n)
    if divisor != 1:
        raise ArithmeticError(f"nonunit modulo {n} with gcd {divisor}")
    return value % n


def division(a, b, n):
    return a * pow(unit(b, n), -1, n) % n


def modular_points(n, count):
    """Multiples of the quadratic Gauss-sum seed on s²=t³+t²−t."""
    tau = sum((1 if pow(j, (N-1)//2, N) == 1 else -1) << j for j in range(1, N)) % n
    check(tau*tau % n == N % n, "incorrect quadratic Gauss sum")
    t = division(N, 144, n)
    s = division(1291*tau, 1728, n)
    shift = division(1, 3, n)
    # Replacing t with X−1/3 gives the short Weierstrass coefficient −4/3.
    seed = (t+shift) % n, s
    point = None
    for _ in range(count):
        point = add(point, seed, -4*shift, n)
        check(point is not None, "the modular point reached infinity")
        t, s = (point[0]-shift) % n, point[1]
        check((s*s-t*(t*t+t-1)) % n == 0, "incorrect modular-curve point")
        yield t, s


def torsion_curve(t, s, n):
    """Translate the nonzero two-torsion point 5T to the origin."""
    den = t*t-4*t-1
    a = division(t**3+t*t-5*t-1, den, n)
    b = division(-t*(t-1)*(t+1)**3, den**2, n)
    a2, a4, a6 = (a*a+4*b) % n, 8*a*b % n, 16*b*b % n
    shift = division(a2, 3, n)
    short_a = (a4-a2*shift) % n
    point = shift, unit(4*b, n)
    fifth = multiply(5, point, short_a, n)
    check(fifth is not None and fifth[1] == 0, "T does not have order ten")
    e = (fifth[0]-shift) % n
    check((e**3+a2*e**2+a4*e+a6) % n == 0, "incorrect two-torsion abscissa")

    A, B = (3*e+a2) % n, (3*e**2+2*a2*e+a4) % n
    gap = division(16*t*t*s, den*den, n)
    check((A*A-4*B-gap*gap) % n == 0, "quadratic two-torsion factor does not split")
    unit(B*gap, n)
    j = division(256*(A*A-3*B)**3, B*B*(A*A-4*B), n)
    return A, B, j


def starts(n, count=8):
    """Return triples of (short coefficient, start x, start y, twist parameter)."""
    invariants = []
    triples = []
    for k, (t, s) in enumerate(modular_points(n, count), 1):
        A, B, j = torsion_curve(t, s, n)
        for previous in invariants:
            unit(j-previous, n)
        invariants.append(j)

        def cubic(x):
            return x*(x*x+A*x+B) % n

        x0 = N+k
        d0 = unit(cubic(x0), n)
        x1 = division(-A, 1+4*d0, n)
        x2 = 4*d0*x1 % n
        triple = []
        for x in (x0, x1, x2):
            d = unit(cubic(x), n)
            linear, quadratic = d*d*B % n, d*A % n
            shift = division(quadratic, 3, n)
            short_a = (linear-quadratic*shift) % n
            short_b = (2*shift**3-linear*shift) % n
            X, Y = (d*x+shift) % n, d*d % n
            check((Y*Y-X**3-short_a*X-short_b) % n == 0, "invalid ECM starting point")
            unit(4*short_a**3+27*short_b**2, n)
            triple.append((short_a, X, Y, d))
        check(triple[2][3] == 4*d0*triple[1][3] % n, "incorrect three-twist identity")
        triples.append(triple)
    return triples


def check_control_order(row, control):
    prime = PRIMES[2]
    a, x, y, d = row
    check(pow(d, (prime-1)//2, prime) == 1, "control is on the other twist")
    order = control["point_order"]
    factors = control["order_factorization"]
    check(len({p for p, e in factors}) == len(factors), "duplicate order prime")
    check(all(fmpz(p).is_prime() and e > 0 for p, e in factors), "invalid order factor")
    check(prod(p**e for p, e in factors) == order, "incorrect order product")
    check(multiply(order, (x, y), a, prime) is None, "control point fails order test")
    for p, _ in factors:
        check(multiply(order//p, (x, y), a, prime) is not None, "control point has smaller order")
    check([p**e for p, e in factors if p**e > control["B1"]] == [809231],
          "unexpected stage-one residual prime power")


def run_ecm(executable, n, row, b1, b2, factor=0, stage=0):
    a, x, y, _ = row
    cmd = [str(executable), "-param", "5", "-A", str(a), "-x0", str(x), "-y0", str(y), str(b1)]
    result = subprocess.run(cmd, input=f"{n}\n", text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, env={**os.environ, "OMP_NUM_THREADS": "1"})
    log = result.stdout
    check("GMP-ECM 7.0.5 " in log and f"Input number is {n} " in log, log)
    check(f"Using B1={b1}, B2={b2}," in log and f"Weierstrass(A={a},y={y})" in log, log)
    matches = re.findall(r"Factor found in step (\d+): (\d+)", log)
    if factor:
        check(result.returncode > 0 and matches == [(str(stage), str(factor))], log)
    else:
        check(result.returncode == 0 and not matches, log)
    for i in range(1, (stage or 2)+1):
        check(re.search(rf"^Step {i} took \d+ms$", log, re.MULTILINE), log)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ecm", type=Path, help="GMP-ECM 7.0.5 executable for a full replay")
    args = parser.parse_args()
    record = json.loads(RECEIPT.read_text())
    production = record["production"]
    rows = starts(COFACTOR)
    digest = hashlib.sha256()
    for k, triple in enumerate(rows, 1):
        for i, row in enumerate(triple):
            digest.update((",".join(map(str, (k, i, *row)))+"\n").encode("ascii"))
    check(digest.hexdigest() == production["parameter_records_sha256"], "changed parameters")
    check((production["modular_indices"], production["probe_indices"]) == ([1,8], [0,1,2]),
          "incorrect parameter ranges")
    check(production["two_stage_completions"] == sum(map(len, rows)) == 24
          and production["proper_factors"] == [], "incorrect production receipt")

    for p in PRIMES:
        prime_rows = starts(p)
        squares = [sum(pow(row[3], (p-1)//2, p) == 1 for row in triple) for triple in prime_rows]
        check(squares == record["square_twists_at_known_primes"][str(p)], "changed twist characters")
        check(set(squares) <= {1,3}, "all three twists missed the torsion curve")
        if p == PRIMES[2]:
            check_control_order(prime_rows[7][2], record["controls"][2])
    print("Validated 8 modular multiples, 24 starts, primewise distinct j and the 74-bit control point order.")
    if args.ecm:
        executable = args.ecm.resolve()
        for prime, control in zip(PRIMES[:3], record["controls"], strict=True):
            k, i = control["modular_index"], control["probe_index"]
            check(control["factor"] == prime, "incorrect planted factor")
            n = COFACTOR*prime
            row = starts(n, k)[k-1][i]
            run_ecm(executable, n, row, control["B1"], control["B2"], prime, control["stage"])
            print(f"Recovered {prime} in stage {control['stage']}.", flush=True)
        for k, triple in enumerate(rows, 1):
            for row in triple:
                run_ecm(executable, COFACTOR, row, production["B1"], production["B2"])
            print(f"Completed all three starts for modular multiple {k}.", flush=True)
        print("All 24 production starts completed both stages without splitting C.")


if __name__ == "__main__":
    main()
