"""Check binary rational relations between the 34 degree-1229 quadratic parameters.

Build check_1229_quadratic_parameter_relations.cpp with -O3 -std=c++17 -fopenmp
and link NTL and GMP. Supply the executable for the complete rank census.
Without it the script checks the field embeddings and the exceptional tensors.
"""
import argparse
from collections import Counter
import json
from math import gcd
import os
from pathlib import Path
import subprocess

from check_1229_three_prime_logarithms import require
from check_degree_1229 import GROUP, N
from check_factor_base import DATA, modulus, polynomial
from check_quadratic_pentanomial_curves import MIXED_MODELS, verify_parameter
from period_coordinate import coordinate, mask_of

HEIGHT = 20
SIDE = HEIGHT+1
FULL = SIDE*SIDE
RECEIPT = DATA / "degree-1229-quadratic-parameter-relations.json"
EXCEPTIONS = {
    (643, 774, 1172): {3: 3},
    (711, 1036, 1166): {3: 381, 5: 186, 6: 15816},
    (402, 715, 1028): {2: 21, 4: 42},
}
DOUBLE = (310, 620, 919)
POSITIVE = (402, 715, 1028)


def kernel(columns):
    """Binary relations among the packed columns, as masks in column order."""
    pivots = {}
    relations = []
    for i, column in enumerate(columns):
        vector = 1 << i
        while column and column.bit_length() in pivots:
            value, relation = pivots[column.bit_length()]
            column ^= value
            vector ^= relation
        if column:
            pivots[column.bit_length()] = (column, vector)
        else:
            relations.append(vector)
    return relations


def parameter_fields(receipt):
    binary = next(row for row in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
                  if row["q"] == 1024)
    field = polynomial(int(binary["modulus_hex"], 16))
    period = polynomial(int(binary["period_hex"], 16))
    certificate = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
    require(binary["modulus_hex"] == certificate["modulus_hex"], "unexpected generator field")
    census = json.loads((DATA / "degree-1229-quadratic-curve-census.json").read_text())
    params, taps_list, roots = [], [], {}
    expected_images = set()
    for entry in census["roots"]:
        for d, s, t, u, v, raw_taps in entry["models"]:
            taps = tuple(raw_taps)
            sparse = modulus(N, taps)
            key = ",".join(map(str, taps))
            if taps not in roots:
                r = polynomial(int(receipt["roots"][key], 16))
                require(sparse.compose_mod(r, field) == 0 and
                        coordinate(sparse).compose_mod(r, field) == period, "incorrect Gauss embedding")
                roots[taps] = r
            value = verify_parameter((d, s, t), u, v, taps).compose_mod(roots[taps], field)
            i, j = len(params), list(roots).index(taps)
            if v & (v-1) == 0:
                a = polynomial(7 if (d,s,t) in MIXED_MODELS else 1)
                b = polynomial(6)
                for step in range(4):
                    expected_images.add((i, j, v.bit_length()-1+step, mask_of(a), mask_of(b)))
                    a, b = a*a, b*b
            if taps == (478, 635, 1188):
                a, b = polynomial(0x33), polynomial(0xaa08)
                z = polynomial(2)
                require(a == (z+1)**5 and b == z**3*((z*(z+1))**3+1)**2
                        and a.gcd(b) == 1 and b.degree() == 15
                        and a.compose_mod(value, field) ==
                        b.compose_mod(value, field)*roots[taps].pow_mod(512, field) % field,
                        "incorrect height-fifteen sparse image")
                expected_images.add((i, j, 9, 0x33, 0xaa08))
            params.append(value)
            taps_list.append(taps)
    require(len(roots) == len(receipt["roots"]) == 33 and len(params) == 34,
            "incomplete quadratic parameter catalogue")
    double = [i for i, taps in enumerate(taps_list) if taps == DOUBLE]
    require(len(double) == 2, "incorrect repeated presentation")
    x, y = (params[i] for i in double)
    require(x*y % field == x+y and x+1 == roots[DOUBLE].pow_mod(310, field)
            and y+1 == roots[DOUBLE].pow_mod(GROUP-310, field), "incorrect Mobius relation")
    return field, period, roots, taps_list, params, tuple(double), expected_images


def exceptional_tensors(field, roots, taps_list, params):
    ranks = {}
    for taps, expected in EXCEPTIONS.items():
        index = taps_list.index(taps)
        parameter = params[index]
        powers = []
        value = polynomial(1)
        for _ in range(65*HEIGHT+1):
            powers.append(mask_of(value))
            value = value*parameter % field
        basis = kernel([powers[64*b+a] for b in range(SIDE) for a in range(SIDE)])
        histogram = Counter()
        rank_two = set()
        coefficients = 0
        for j in range(1, 1 << len(basis)):
            coefficients ^= basis[(j & -j).bit_length()-1]
            rows = [(coefficients >> (SIDE*b)) & ((1 << SIDE)-1) for b in range(SIDE)]
            rank = SIDE-len(kernel(rows))
            histogram[rank] += 1
            if rank == 2:
                rank_two.add(coefficients)
        require(histogram == expected, f"incorrect ranks of the tensors for {taps}")
        ranks[index] = FULL-len(basis)
        if taps != POSITIVE:
            continue

        r = roots[taps]
        q = (parameter**2 + parameter + 1) % field
        p = (parameter**9*(parameter+1)**5*q**2) % field
        denominator = (parameter**3*q**8) % field
        numerator = ((parameter+1)**13) % field
        require(denominator != 0 and numerator == denominator*r.pow_mod(GROUP-66, field) % field
                and p == r.pow_mod(GROUP-4224, field) and gcd(4224, GROUP) == 1,
                "incorrect Frobenius functions or sparse-root order")
        # D(X) B(Y)+A(Y), with masks listed constant first.
        mask_d, mask_b, mask_a = 0x79e00, 0x80808, 0x3333
        require(polynomial(mask_a).gcd(polynomial(mask_b)) == 1, "unreduced right side")
        require(polynomial(mask_d).compose_mod(parameter, field) == p
                and polynomial(mask_a).compose_mod(parameter, field) == numerator
                and polynomial(mask_b).compose_mod(parameter, field) == denominator,
                "incorrect binary masks for the rational correspondence")
        relation = sum((((mask_a >> b) & 1) ^ (((mask_b >> b) & 1)*mask_d)) << (SIDE*b)
                       for b in range(SIDE))
        products = set()
        for a in range(1, 8):
            for b in range(1, 4):
                product = 0
                for i in range(3):
                    for j in range(2):
                        if ((a >> i) & (b >> j) & 1):
                            product ^= relation << (i+SIDE*j)
                products.add(product)
        require(len(products) == 21 and rank_two == products, "unexpected rank-two equation")
    return ranks


def full_census(backend, jobs, field, sources, double, self_ranks):
    env = dict(os.environ, OMP_NUM_THREADS=str(jobs))
    payload = "\n".join(str(mask_of(p)) for p in [field, *sources])+"\n"
    result = subprocess.run([backend.resolve()], input=payload, capture_output=True, text=True,
                            check=True, env=env)
    pairs, deficient = {}, {}
    for line in result.stdout.splitlines():
        kind, i, j, k, rank = line.split()
        i, j, k, rank = map(int, (i, j, k, rank))
        if kind == "pair":
            require((i, j) not in pairs and k == N and 0 <= rank <= N, "invalid pair census")
            pairs[i, j] = k
        else:
            require(kind == "rank" and (i, j, k) not in deficient and 0 <= rank < FULL,
                    "unexpected deficient-rank record")
            deficient[i, j, k] = rank
    required = {(i, j) for i in range(36) for j in range(i, 36) if i != j or i < 34}
    require(set(pairs) == required, "missing or repeated pairs")
    expected = {}
    for a, b in sorted({(i, i) for i in range(34)} | {double}):
        for step in range(5):
            for k in {step, (-step) % N}:
                expected[a, b, k] = FULL-HEIGHT*(SIDE-(1 << step))
    for i, rank in self_ranks.items():
        for k in (6, N-6):
            expected[i, i, k] = rank
    require(deficient == expected, "unexpected bivariate relation")
    print(f"{sum(v for (a,b),v in pairs.items() if a!=b):,} off-diagonal configurations "
          f"and {34*N:,} parameter self-configurations verified at height {HEIGHT}.")


def check_sparse_images(backend, jobs, field, params, roots, expected):
    payload = "\n".join(str(mask_of(p)) for p in [field, *params, *roots.values()])+"\n"
    result = subprocess.run([backend.resolve(), "--images"], input=payload, capture_output=True,
                            text=True, check=True, env=dict(os.environ, OMP_NUM_THREADS=str(jobs)))
    sweeps, images = set(), []
    for line in result.stdout.splitlines():
        kind, *fields = line.split()
        row = tuple(map(int, fields))
        if kind == "image":
            images.append(row)
        else:
            require(kind == "sweep" and row not in sweeps, "invalid sparse-image sweep")
            sweeps.add(row)
    require(sweeps == {(i,j,N) for i in range(34) for j in range(33)}, "incomplete sparse-image census")
    require(len(images) == len(expected) == 65 and set(images) == expected, "unexpected sparse rational image")
    print("All 1,378,938 sparse-root configurations give precisely 65 fractions through height 20.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", nargs="?", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--images-only", action="store_true", help="require the backend and skip the large rank scan")
    args = parser.parse_args()
    if args.jobs <= 0:
        parser.error("--jobs must be positive")
    receipt = json.loads(RECEIPT.read_text())
    if args.images_only and not args.backend:
        parser.error("--images-only requires the native backend")
    field, period, roots, taps, params, double, images = parameter_fields(receipt)
    ranks = exceptional_tensors(field, roots, taps, params)
    require(sorted(ranks.values()) == [427, 435, 439], "incorrect exceptional nullities")
    print("Verified the 33 common-field roots, the double presentation and all 16,449 exceptional tensors.")
    print("The two rational functions at (402,715,1028) evaluate to r^(-4224) and r^(-66).")
    distinct = 33*2*(4**HEIGHT-4**(HEIGHT//2))-6
    require(receipt["height"] == HEIGHT and receipt["separable_orbits"] == distinct
            and receipt["conjugate_values"] == distinct*N and receipt["off_diagonal_tests"] == 630*N
            and receipt["parameter_self_tests"] == 34*N, "incorrect orbit arithmetic")
    if args.backend:
        check_sparse_images(args.backend, args.jobs, field, params, roots, images)
        if not args.images_only:
            full_census(args.backend, args.jobs, field, [*params, polynomial(2), period], double, ranks)
            print(f"{distinct:,} distinct Frobenius orbits, containing {distinct*N:,} field values.")


if __name__ == "__main__":
    main()
