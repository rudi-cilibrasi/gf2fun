"""Verify the single-prime fractions using the calibrated (6,246) quartic norms.

Requires CPython 3.11, python-flint 0.9.0, NumPy and SymPy. Supply --orders
built from check_1229_seroussi_quartic_orders.cpp (C++17, NTL, OpenMP).
Every compact norm is evaluated by the native backend. FLINT separately
reconstructs the large B-primes and the exact identities before taking norms.
--incidence PATH additionally replays all denominators through degree three with
check_1229_sparse_quartic_fraction_incidence.cpp (C++17, NTL, GMP).
"""

import argparse
import subprocess
from hashlib import sha256
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path

import numpy as np

from check_1229_height_two import binary_polynomial
from check_1229_height_two_norm_pairs import require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import BASE_LOGS
from check_1229_seroussi_eleven_circle_logs import direct
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import Q, packed, read_model, unpack
from check_1229_seroussi_quartic_root_lines import Pencil
from check_1229_seroussi_real_compact_catalogue import low_lookup
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import polynomial
from period_coordinate import mask_of

RECEIPT = "sparse-quartic-prime-fractions.json"
FAMILIES = {"seroussi": (2, 6, 15), "product": (27, 50, 77)}


def selected_primes(rows, field, scalars, root):
    """Return signed small factors of r^(2^j)/J and the actual monic J."""
    ring = field.context()
    x = ring.gen()
    shifts = {}
    results = []
    for j, quartic_mask, denominator_mask, degree in rows:
        if j not in shifts:
            shifts[j] = root.pow_mod(1 << j, field)
        numerator_root = shifts[j]
        quartic = unpack(quartic_mask, ring, scalars)
        den = unpack(denominator_mask, ring, scalars)
        require(quartic.degree() == 4 and quartic.is_irreducible()
                and den.degree() <= 4 and den.leading_coefficient().is_one(),
                "bad prescribed quartic or denominator")
        numerator = den * numerator_root % field
        high, rem = divmod(numerator, quartic)
        require(rem.is_zero() and numerator.gcd(den).is_one(), "unreduced fraction")
        leading = high.leading_coefficient()
        high = high.monic()
        small = (x.pow_mod(Q**2, high) + x).gcd(high)
        weights = Counter({quartic_mask: 1})
        for f, e in den.factor()[1]:
            require(f.degree() <= 2, "unlogged denominator")
            weights[packed(f)] -= e
        for f, _ in small.factor()[1]:
            require(f.degree() <= 2, "nonlinear/quadratic term in smooth part")
            while True:
                quo, rem = divmod(high, f)
                if not rem.is_zero():
                    break
                high = quo
                weights[packed(f)] += 1
        require(high.degree() == degree and high.is_irreducible(),
                "incorrect residual prime or degree")
        check = ring([leading]) * high
        for m, e in weights.items():
            if e > 0:
                check *= unpack(m, ring, scalars)**e
        require(check == numerator, "literal factorization failed")
        results.append((j, weights, high))
    require(len({packed(high) for _, _, high in results}) == len(rows),
            "duplicate large prime")
    return results


def compact_coordinates(backend, exponents):
    field, anchor = binary_field()
    inverse_norm_x = anchor.pow_mod((GROUP-1)//2, field)
    masks = sorted(exponents)
    pad = [4 - (m.bit_length()-1)//10 for m in masks]
    p_masks = [(m << (10*k),) for m, k in zip(masks, pad, strict=True)]
    p_logs = b"".join(((exponents[m] + k*pow(2,-1,COFACTOR)) % COFACTOR)
                      .to_bytes(118, "little") for m, k in zip(masks, pad, strict=True))
    buf, _ = direct(backend, p_masks, p_logs)
    out = {}
    for i, (m, k) in enumerate(zip(masks, pad, strict=True)):
        z = polynomial(int.from_bytes(buf[160*i:160*(i+1)], "little"))
        out[m] = z * inverse_norm_x.pow_mod(k, field) % field
    return out


def incidence(backend, name, model, quartics, expected):
    args = [int(model["relative_modulus_packed_hex"], 16),
            int(model["sparse_root_hex"][name], 16), *sorted(quartics)]
    raw = subprocess.run([backend.resolve()], input=(" ".join(map(str, args))+"\n").encode(),
                         capture_output=True, check=True).stdout
    rows = [list(map(int, row.split())) for row in raw.splitlines()]
    require(sha256(raw).hexdigest() == expected["sha256"]
            and [sum(row[2] == d for row in rows) for d in range(4)] == expected["degrees"]
            and [r for r in rows if r[2] == 2] == expected["quadratics"],
            "the denominator census differs")
    print(f"{name}: {len(rows)} minimum denominators through degree three", flush=True)


def signed_comparisons(labels, field, backend=None):
    """Exclude both signs at every Frobenius rotation on the C component."""
    if backend:
        # An independent NTL calculation compares the minimal polynomials up to reciprocity.
        args = [mask_of(field), *(mask_of(z) for _, z in labels)]
        count = subprocess.run([backend.resolve(), "--signed-orbits"],
                               input=" ".join(map(str, args))+"\n", text=True,
                               capture_output=True, check=True).stdout
        require(int(count) == 4*len(labels), "native signed orbit count differs")
    labels = [((label, power), z.pow_mod(power, field))
              for label, z in labels for power in (1, 3, 5, 7)]
    forbidden = []
    for label, initial in labels:
        require(initial != 1, f"identity in the cofactor projection: {label}")
        current = initial
        for shift in range(1229):
            require(current not in forbidden, f"signed Frobenius coincidence: {label} at {shift}")
            current = current * current % field
        require(current == initial, "incomplete Frobenius orbit")
        forbidden.extend([initial, initial.xgcd(field)[1] % field])
    print(f"{len(labels)} pairwise disjoint signed Frobenius orbits on the cofactor component "
          "for powers 1, 3, 5 and 7.")


def check():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--orders", required=True, type=Path)
    ap.add_argument("--incidence", type=Path, help="optional exhaustive denominator census")
    ap.add_argument("--root", choices=FAMILIES, help="verify just this sparse root")
    args = ap.parse_args()
    record = read_data(RECEIPT)
    model, field, sc, _, _ = read_model()
    ring = field.context()
    binary, anchor = binary_field()
    common, = [f for f in read_data("frobenius-models.json") if f["q"] == Q]
    derived = {row[0] for row in read_data("seroussi-quartic-sibling-logs.json.gz")["rows"]}
    logs = {int(m): int(e) for m, e in record["quartic_logs"]}
    require(logs.keys() <= derived and all(0 <= e < COFACTOR for e in logs.values()),
            "quartic outside the 1508 certified places")
    from_scalars = low_lookup(Pencil().table, np.array(cofactor_exponents(BASE_LOGS), dtype=object))
    binary_ext = polynomial(int(model["binary_modulus_hex"], 16))
    generator_ext = polynomial(int(model["certified_generator_hex"], 16))
    cases = {}
    for name, taps in FAMILIES.items():
        if args.root and name != args.root:
            continue
        if args.incidence:
            incidence(args.incidence, name, model, derived, record["incidences"][name])
        require(len(record[name]) == 37, "incorrect number of selected one-place identities")
        mask = sum(1 << k for k in (*taps, 0, 1229))
        root = binary_polynomial(int(model["sparse_root_hex"][name], 16), ring) % field
        require(binary_polynomial(mask, ring).compose_mod(root, field).is_zero(),
                "wrong sparse root in the relative model")
        rb = polynomial(int(common["sparse_root_hex"][name], 16))
        require(polynomial(mask).compose_mod(rb, binary).is_zero(), "wrong root in H")
        require(rb.compose_mod(generator_ext, binary_ext) ==
                polynomial(int(model["sparse_root_hex"][name], 16)),
                "the two coordinate systems select different conjugates")
        degrees = ((2, 1, 5, 3, 9, 10, 7) if name == "product"
                   else (1, 0, 2, 5, 14, 7, 8))
        require(Counter(r[3] for r in record[name]) ==
                Counter(dict(zip(range(1218, 1225), degrees, strict=True))),
                "wrong distribution of residual prime degrees")
        cases[name] = (rb, selected_primes(record[name], field, sc, root))
        for _, weights, _ in cases[name][1]:
            for m in weights:
                if m not in logs:
                    require(m.bit_length() <= 21 and from_scalars[m] is not None,
                            "unlogged small factor")
                    logs[m] = int(from_scalars[m])
    coords = compact_coordinates(args.orders, logs)
    projected = [("W0", anchor.pow_mod(KNOWN, binary))]
    for name, (rb, rows) in cases.items():
        projected.append((name, rb.pow_mod(KNOWN, binary)))
        # Normalize both sides to r = K_norm * w(J)_norm.
        require(gcd(10, GROUP) == 1, "nonunit normalization")
        offsets, primaries, residuals = [], [], []
        for j, weights, _ in rows:
            undo = pow(10 << j, -1, GROUP)
            kappa = polynomial(1)
            e = 0
            for m, weight in weights.items():
                z = coords[m] if weight >= 0 else coords[m].xgcd(binary)[1]
                kappa = kappa * z.pow_mod(abs(weight), binary) % binary
                e += weight * logs[m]
            kappa = kappa.pow_mod(undo, binary)
            v = rb * kappa.xgcd(binary)[1] % binary
            projected.append(((name, len(offsets)), v.pow_mod(KNOWN, binary)))
            e = e * undo % COFACTOR
            require(kappa.pow_mod(KNOWN, binary) == anchor.pow_mod(e*KNOWN, binary),
                    "calibrated multiplier failed in H")
            offsets.append(e)
            primaries.append(tuple(mask_of(kappa.pow_mod(GROUP//p, binary)) for p in PRIMES))
            residuals.append(tuple(mask_of(v.pow_mod(GROUP//p, binary)) for p in PRIMES))
        require(all(gcd(s * pow(2, t, GROUP) - 1, GROUP) == 1
                    for s in (-1, 1) for t in range(1229) if (s, t) != (1, 0)),
                "signed conjugate coefficients collide")
        require(all(gcd(a-b, COFACTOR) == 1 for a, b in combinations([0]+offsets, 2)),
                "two offsets coincide at a cofactor prime")
        require(all(len({1, *(row[i] for row in primaries)}) == len(rows)+1 for i in range(4))
                and all(1 not in row for row in residuals)
                and all(not rb.pow_mod(GROUP//p, binary).is_one() for p in PRIMES),
                "primary failure for a multiplier, ratio, residual or sparse root")
        print(f"{name}: {len(rows)} one-place equations, {len(rows)*(len(rows)-1)//2} primitive ratios,"
              f" at least {len(rows)-13} primitive prime norms", flush=True)

    signed_comparisons(projected, binary, args.incidence)


if __name__ == "__main__":
    check()
