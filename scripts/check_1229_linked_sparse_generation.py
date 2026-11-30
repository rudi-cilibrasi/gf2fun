"""Verify exact orders of linked sparse quotients and subgroups of their norm translates.

Uses python-flint, NumPy and SymPy. All inputs come from the public receipts.
"""
import argparse
import os
import subprocess
from collections import Counter
from math import comb, gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz_mod_poly_ctx

from check_1229_height_two_norm_pairs import load_json, valid
from check_1229_height_two_pair_orders import bank_columns
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import modulus, polynomial
from period_coordinate import mask_of


P, Q = PRIMES[:2]
SIGNED = 2 * N
COUNT = 6029474


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def exponents():
    # Equality of the powers is necessary for signed Frobenius equivalence.
    # Confirm sufficiency here by directly testing every candidate coincidence.
    representatives = {}
    signed = {sign * (1 << j) % GROUP for sign in (-1, 1) for j in range(N)}
    for j in range(N):
        for sign in (-1, 1):
            a = (1 + sign * (7 << j)) % GROUP
            require(gcd(a, GROUP) == 1, "mixed product can lose order")
            key = pow(a, SIGNED, GROUP)
            if key in representatives:
                require(a * pow(representatives[key], -1, GROUP) % GROUP in signed,
                        "equal powers without signed equivalence")
            representatives[key] = a
    require(len(signed) == SIGNED and len(representatives) * SIGNED == COUNT,
            "incorrect mixed exponent count")

    large = GROUP // (P * Q)
    ring = fmpz_mod_poly_ctx(large)
    nodes = [key % large for key in representatives]
    level = [ring([-node, 1]) for node in nodes]
    while len(level) > 1:
        level = [level[j] * level[j+1] if j+1 < len(level) else level[j]
                 for j in range(0, len(level), 2)]
    product = 1
    for value in level[0].derivative().multipoint_evaluate(nodes):
        product = product * int(value) % large
    require(gcd(product, large) == 1, "coincident signed orbits at a large prime")
    return list(representatives.values())


def signed_cosets(p, q):
    # x = representative * sign * 2^j at p. Record how to undo the same
    # signed shift at q. This determines an orbit of ordered residue pairs.
    table = {}
    shifts = [(sign * pow(2, j, p), sign * pow(2, -j, q))
              for sign in (-1, 1) for j in range(N)]
    for rep in range(1, p):
        if rep not in table:
            for s, inverse in shifts:
                table[rep*s % p] = (rep, inverse % q)
    require(len(table) == p-1, "incomplete nonzero signed cosets")
    return table


def original_field():
    records = load_json("degree-1229-additional-three-prime-logarithms.json")["roots"]
    first, second = (next(row for row in records if row["taps"] == taps)
                     for taps in ([166, 249, 332], [332, 726, 1089]))
    wrow = next(row for row in load_json("degree-1229-height-two-gauss-bridge.json")["elements"]
                if row["name"] == "W0")
    model = next(row for row in load_json("degree-1229-frobenius-models.json") if row["q"] == 1024)
    field = polynomial(int(model["modulus_hex"], 16))
    u, v = [polynomial(int(row["root_hex"], 16)) for row in (first, second)]
    w = polynomial(int(wrow["power_basis_hex"], 16))
    require(all(modulus(N, row["taps"]).compose_mod(z, field) == 0
                for row, z in ((first, u), (second, v)))
            and u.pow_mod(7, field) == v.pow_mod(1 << 284, field), "wrong linked roots")
    rlog, wlog = first["logarithm_modulo_product"], wrow["logarithm"]
    m = prod(PRIMES[:3])
    g = polynomial(2).pow_mod(GROUP//m, field)
    for z, log in ((u, rlog), (w, wlog)):
        require(gcd(log, m) == 1 and g.pow_mod(log, field) == z.pow_mod(GROUP//m, field),
                "invalid known logarithm at the first three primes")
    p = PRIMES[3]
    u, w = u.pow_mod(GROUP//p, field), w.pow_mod(GROUP//p, field)
    targets = set()
    for t in (w, w.pow_mod(p-1, field)):
        for _ in range(N):
            targets.add(mask_of(t))
            t = t*t % field
    require(len(targets) == SIGNED and u != 1, "short fourth-prime projection")
    for sign in (-1, 1):
        z = u.pow_mod(sign*7 % p, field)
        for _ in range(N):
            require(mask_of(u*z % field) not in targets, "unexpected W0 failure at the fourth prime")
            z = z*z % field
    return rlog, wlog


def split(size, a, b, both):
    return [size-a-b+both, a-both, b-both, both]


def anchor_product(paths, threads):
    """Run the released two-factor backend on W0, using the K-projected banks."""
    exe, sparse, norms = (path.resolve() for path in paths)
    width = 312
    require(valid(sparse, 639166*width, load_json("degree-1229-sparse-root-products.json")["projected_sha256"])
            and valid(norms, 524800*width, load_json("degree-1229-height-two-norm-pairs.json")["sha256"]["positive"]),
            "incorrect cofactor-projected sparse or norm bank")
    with norms.open("rb") as source:
        w0 = int.from_bytes(source.read(width), "little")
    env = {**os.environ, "OMP_NUM_THREADS": str(threads)}
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        sample, target = work / "sample.bin", work / "targets.txt"
        with sparse.open("rb") as source:
            sample.write_bytes(source.read(2*width))
        # The target one fixes both roots at every one of its Frobenius shifts.
        target.write_text("1\ncontrol 1\n")
        control = subprocess.run([exe, "scan", sample, target], env=env, check=True,
                                 capture_output=True, text=True)
        expected = {f"control {j} {i} {i} 0" for i in range(2) for j in range(N)}
        require(set(control.stdout.splitlines()) == expected and len(control.stdout.splitlines()) == 2*N,
                "two-factor backend failed its planted orbit control")
        target.write_text(f"1\nW0 {w0}\n")
        result = subprocess.run([exe, "scan", sparse, target], env=env, check=True,
                                stdout=subprocess.PIPE, text=True)
        require(not result.stdout.strip(), "W0 has a sparse two-factor decomposition")
    print("Verified W0 against the 785535014 signed sparse conjugates.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchor-product", type=Path, nargs=3, metavar=("BACKEND", "SPARSE", "POSITIVE"),
                        help="also use check_1229_quaternary_two_factor_search.cpp on the projected banks")
    parser.add_argument("--threads", type=int, default=1)
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    reps = exponents()
    rlog, wlog = original_field()
    dp, dq = signed_cosets(P, Q), signed_cosets(Q, P)

    def joint(a, b):
        rep, inverse = dp[a]
        return rep, inverse*b % Q

    left = Counter(dp[a % P][0] for a in reps)
    right = Counter(dq[a % Q][0] for a in reps)
    pairs = Counter(joint(a % P, a % Q) for a in reps)
    require(Counter(pairs.values()) == {1: 2445, 2: 4}, "wrong joint orbit multiplicities")
    # Together with zero the fifteen complete signed orbits attain the
    # upper bound P on a set with unit differences modulo the full group order.
    shifts = [(1, 1), (1, 2), (-1, 3), (1, 4), (-1, 5), (1, 5), (1, 6), (1, 7),
              (-1, 10), (-1, 12), (-1, 13), (-1, 15), (-1, 17), (-1, 18), (-1, 20)]
    chosen = [1 + s*(7 << j) for s, j in shifts]
    for p in (P, Q):
        require(len({pow(a, SIGNED, p) for a in chosen}) == 15, "small-prime coset collision")
    require(1 + len(chosen)*SIGNED == P, "incomplete unit-difference family")
    print("Uniform family with pairwise unit differences", P, "entries", comb(P, 2), "pairs")

    total = comb(COUNT, 2)
    loses = [SIGNED * sum(comb(v, 2) for v in counter.values()) for counter in (left, right, pairs)]
    unshifted = split(total, *loses)
    require(unshifted == [18176393855641, 492268576, 389209552, 9832], "wrong sparse quotient indices")
    print("Sparse quotients by index in <u>", unshifted)

    def failures(a, b):
        return (left[dp[a][0]] if a else 0, right[dq[b][0]] if b else 0,
                pairs[joint(a, b)] if a and b else 0)

    factors = [-wlog * pow(rlog, -1, p) % p for p in PRIMES[:3]]
    require(all(pow(a, SIGNED, PRIMES[2]) != pow(factors[2], SIGNED, PRIMES[2]) for a in reps),
            "unexpected W0 failure at the third prime")
    a, b, common = failures(*factors[:2])
    require((a, b, common) == (176, 122, 0), "wrong small-prime W0 failures")
    w0 = split(total, *(comb(t, 2) for t in (a, b, common)))
    print("Pairs translated by W0 by subgroup index", w0)
    print("Largest pairwise-generating W0 subset", COUNT-(a-1)-(b-1))
    print("Primitive W0 translates, lower bound", COUNT-a-b-13)

    _, linear, cubic = bank_columns()
    expected = [
        (524800, [9539434088941949134, 7005841473, 4374014191, 2], [223181, 365435]),
        (349867, [6359628785052132097, 4671240355, 2916278613, 2], [136995, 292438]),
    ]
    for name, bank, (rows, counts, exceptions) in zip(("linear", "cubic"), (linear, cubic), expected):
        require(all(len(column) == rows for column in bank), "incorrect norm count")
        columns = [(column.astype("int64") * factor % p).tolist()
                   for column, factor, p in zip(bank, factors, (P, Q))]
        totals = [0, 0, 0]
        double = []
        for i, (a, b) in enumerate(zip(*columns)):
            numbers = failures(a, b)
            if numbers[2] >= 2:
                double.append(i)
            for j, count in enumerate(numbers):
                totals[j] += comb(count, 2)
        actual = split(rows*total, *totals)
        require(actual == counts and double == exceptions, "incorrect translated subgroup indices")
        print(name, actual, "norm rows attaining the composite index", double)
    if args.anchor_product:
        anchor_product(args.anchor_product, args.threads)


if __name__ == "__main__":
    main()
