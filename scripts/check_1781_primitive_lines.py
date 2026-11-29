"""Certify primitive affine spaces and a projective orbit through the degree-1781 pentanomial.

Build the NTL backend from check_1781_primitive_lines.cpp and pass its pathname
to this script. The Python checks use NumPy and python-flint.
"""
import argparse
from collections import Counter
import hashlib
import json
from math import gcd, prod
import os
from pathlib import Path
import subprocess
import tempfile

from flint import fmpz, fmpz_mod_poly_ctx
import numpy as np

from check_factor_base import DATA


N = 1781
Q = 8192
K_MODULUS = 0x365b
FIELD_MODULUS = sum(1 << e for e in (0, 446, 669, 889, N))
F2 = fmpz_mod_poly_ctx(2)
WIDTH = (N + 7) // 8
CERT = DATA / "degree-1781-primitive-lines.json"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def poly(mask):
    return F2([(mask >> i) & 1 for i in range(mask.bit_length())])


def mask_of(value):
    return sum(int(c) << i for i, c in enumerate(value))


def constants():
    power = np.empty(Q - 1, dtype=np.int32)
    logs = np.full(Q, -1, dtype=np.int32)
    a = 1
    for j in range(Q - 1):
        require(logs[a] == -1, "short subfield orbit")
        power[j], logs[a] = a, j
        a <<= 1
        if a & Q:
            a ^= K_MODULUS
    require(a == 1 and min(logs[1:]) >= 0, "incomplete constant-field table")
    return power, logs


def read_projections(path, cert):
    raw = path.read_bytes()
    stride = 2 + 3 * WIDTH
    require(len(raw) == Q * stride and hashlib.sha256(raw).hexdigest() == cert["projection_sha256"],
            "incorrect field projections")
    norms = np.empty(Q, dtype=np.int32)
    projected = [set() for _ in range(3)]
    bases = []
    for a in range(Q):
        row = raw[a*stride:(a+1)*stride]
        norms[a] = int.from_bytes(row[:2], "little")
        for j, column in enumerate(projected):
            code = row[2+j*WIDTH:2+(j+1)*WIDTH]
            value = int.from_bytes(code, "little")
            require(value > 1 and value.bit_length() <= N, "nonprimitive large-prime projection")
            column.add(value)
            if a == 0:
                bases.append(value)
    require(all(len(values) == Q for values in projected), "two translates have the same large-prime projection")
    require(0 < min(norms) and max(norms) < Q and norms[0] == 2, "incorrect root norm")
    return norms, projected, bases


def check_plane(norms, power, logs, cert):
    all_codes = np.arange(Q, dtype=np.int32)
    rhs = logs[norms]
    bad_slopes = power[(-rhs * pow(137, -1, Q-1)) % (Q-1)]
    bad_intercepts = power[(logs[bad_slopes]+logs[all_codes]) % (Q-1)]
    bad_intercepts[0] = 0
    bad = set(zip(map(int, bad_slopes), map(int, bad_intercepts), strict=True))
    require(len(bad) == Q, "incorrect affine-plane failure graph")
    failed_root = np.flatnonzero(norms == 1).tolist()
    require(failed_root == cert["root_exceptions"] == [0x1eb9], "incorrect exceptional translate")
    require((failed_root[0] & 8) and (1 & 8) == 0, "incorrect twelve-dimensional hyperplane")
    witness = cert["dimension_18"]
    generators = witness["slope_generators"]
    require(len(generators) == 6 and witness["intercept_functional"] % 2 == 0,
            "invalid dimension-18 witness")
    slopes = [1]
    for v in generators:
        slopes.extend(a ^ v for a in tuple(slopes))
    require(len(set(slopes)) == 64 and min(slopes) > 0 and max(slopes) < Q, "dependent slope directions")
    backwards = {a: z for z, a in enumerate(slopes)}
    for a, b in bad:
        if a in backwards:
            parity_b = (b & witness["intercept_functional"]).bit_count() % 2
            parity_z = (backwards[a] & witness["parameter_functional"]).bit_count() % 2
            require(parity_b != parity_z, "dimension-18 family contains a bad point")
    require(0 < witness["intercept_functional"] < Q and 0 <= witness["parameter_functional"] < 64,
            "incorrect parity masks")
    print("The native A-line has 8,191 primitive elements. Its largest primitive subspace through r and r+1 "
          "has dimension 12. The ambient plane contains a certified dimension-18 space through both.")


def check_projective(norms, power, logs, cert):
    q1 = Q-1
    nlog = logs[norms]
    nonzero = np.arange(1, Q, dtype=np.int32)
    reciprocal = power[(-logs[nonzero]) % q1]
    histogram = Counter()
    per_pole = hashlib.sha256()
    unscaled = 0
    first_reciprocal = None

    def add_line(values):
        classes = np.bincount(values, minlength=q1)
        failures, counts = np.unique(classes, return_counts=True)
        histogram.update({int(k): int(v) for k,v in zip(failures, counts, strict=True)})
        return int(np.count_nonzero(classes == 0)), int(classes[0])

    original_missing, exceptions = add_line(nlog)
    require((original_missing, exceptions) == (3073, 1), "incorrect scalar translates of the native line")
    for a in range(Q):
        values = np.empty(Q, dtype=np.int32)
        values[0] = -nlog[a]
        values[1:] = 137*logs[nonzero] + nlog[a ^ reciprocal] - nlog[a]
        missing, exceptions = add_line(values % q1)
        if a == 0:
            require((missing, exceptions) == (2977, 2), "incorrect reciprocal line")
        if exceptions == 0:
            unscaled += 1
            if first_reciprocal is None:
                first_reciprocal = a
        per_pole.update(missing.to_bytes(2, "little") + exceptions.to_bytes(2, "little"))
    require(histogram == {int(k): v for k,v in cert["coset_failures_histogram"].items()}
            and sum(histogram.values()) == Q*Q-1 and sum(k*v for k,v in histogram.items()) == Q*(Q+1)
            and unscaled == cert["entire_unscaled_lines"] and first_reciprocal == 1
            and per_pole.hexdigest() == cert["reciprocal_census_sha256"], "incorrect projective orbit census")
    print(f"The projective orbit contains {(Q+1)*Q*(Q-2):,} primitive points. "
          f"Exactly {histogram[0]:,} of its {Q*Q-1:,} A-cosets are entirely primitive.")


def check_through_root(norms, projected, bases, primes, cert):
    moduli = [poly(K_MODULUS)] + [poly(FIELD_MODULUS)] * 3
    groups = [set(map(int,norms)), *projected]
    generators = [poly(2), *map(poly,bases)]
    for i in cert["frobenius_line_parameters"]:
        for p, field, generator, column in zip(primes, moduli, generators, groups, strict=True):
            target = generator.pow_mod((1-pow(2, -i, p)) % p, field)
            require(mask_of(target) not in column, f"bad point on the Frobenius line {i}")
    require(cert["frobenius_line_parameters"] == [2, 7], "unexpected Frobenius line parameters")
    failures = []
    for field, generator, column in zip(moduli, generators, groups, strict=True):
        inverse = generator.inverse_mod(field)
        target = poly(1)
        failed = set()
        for j in range(N):
            if mask_of(target) in column:
                failed.add(-j % N)
            target = ((target * target % field) * inverse) % field
        require(target == poly(1), "Frobenius target orbit did not close")
        failures.append(failed)
    good = set(range(N)).difference(*failures)
    residues = cert["frobenius_good_residues_modulo_13"]
    require(not any(failures[1:]) and residues == [2, 7, 9, 12]
            and good == {i for i in range(N) if i % 13 in residues},
            "incorrect complete Frobenius line census")
    print(f"Exactly {len(good)} of the {N} Frobenius lines through r are entirely primitive. "
          "Their indices equal 2, 7, 9, or 12 modulo 13.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path, help="NTL executable compiled from check_1781_primitive_lines.cpp")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    cert = json.loads(CERT.read_text())
    require(cert["degree"] == N and cert["taps"] == [446, 669, 889]
            and int(cert["subfield_modulus_hex"], 16) == K_MODULUS, "incorrect field metadata")
    primes = json.loads((DATA / "mersenne-odd-1537-1791.json").read_text())[str(N)]
    require(len(primes) == 4 and prod(primes) == (1 << N)-1 and all(fmpz(p).is_prime() for p in primes)
            and primes[0] == Q-1 and primes[1]*primes[2] == (1 << 137)-1 and gcd(137, Q-1) == 1,
            "incorrect group factorization")
    with tempfile.TemporaryDirectory() as tmp:
        raw = Path(tmp) / "projections.bin"
        subprocess.run([args.backend.resolve(), raw], check=True, env={**os.environ, "OMP_NUM_THREADS": str(args.jobs)})
        norms, projected, bases = read_projections(raw, cert)
    power, logs = constants()
    check_plane(norms, power, logs, cert)
    check_projective(norms, power, logs, cert)
    check_through_root(norms, projected, bases, primes, cert)


if __name__ == "__main__":
    main()
