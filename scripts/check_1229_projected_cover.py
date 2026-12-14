"""Verify a projected-log cover, the corrections and the 448 sparse-root matches.

Run with python-flint 0.9.0. Optional --residue K constructs a representative
of maximal order above any given log modulo the first three known primes.
Full factor-base logarithms are inputs from check_1229_complete_factor_base_logs.
"""

import argparse
import json
from gzip import decompress
from itertools import combinations, product
from math import gcd, isqrt, prod

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_three_prime_logarithms import require
from check_degree_1229 import COFACTOR, GROUP, PRIMES, N
from check_factor_base import DATA, modulus, polynomial
from flint import fmpq, fmpq_mat, fmpz_mat

M = prod(PRIMES[:3])
DIM = 52
BLOCKS = [4, 4] + [5] * 8 + [4]
ARCHIVE = DATA / "degree-1229-projected-cover.json.gz"


def read(name):
    return json.loads((DATA / f"degree-1229-{name}.json").read_text())


def targets():
    model = next(row for row in read("frobenius-models") if row["q"] == 1024)
    first = read("three-prime-logarithms")["roots"]
    for name, taps in [("product", (27, 50, 77)), ("seroussi", (2, 6, 15))]:
        yield taps, model["sparse_root_hex"][name], first[name]["logarithm_modulo_product"]
    for row in read("additional-three-prime-logarithms")["roots"]:
        yield tuple(row["taps"]), row["root_hex"], row["logarithm_modulo_product"]
    row = read("elliptic-short-quotients")
    yield tuple(row["taps"]), row["root"], row["three_prime_logarithm"]["logarithm_modulo_product"]
    for row in read("period-cubic-logarithms")["cubic_models"]:
        yield (
            tuple(sorted((row["u"], 2 * row["u"], row["v"]))),
            row["root_hex"],
            row["root"]["logarithm"],
        )
    for row in read("quadratic-curve-logarithms")["rows"]:
        yield tuple(row["taps"]), row["root_hex"], row["receipts"]["root"]["exponent"]
    row = read("monomial-root-logarithms")
    yield tuple(row["taps"]), row["root_hex"], row["direct"]["r"]["logarithm"]
    row = next(
        r for r in read("quadratic-elliptic-orders")["rows"] if r["canonical_taps"][0] == 221
    )
    yield (
        (221, 442, 504),
        row["root_hex"],
        read("elliptic-generator-logarithms")["direct"]["r"]["exponent"],
    )
    row = read("weight99-circle")
    yield (3, 9, 768), row["beta_hex"], row["logarithms"]["root"]["exponent"]


def form(z, gram):
    return sum(x * y * a for x, row in zip(z, gram) if x for y, a in zip(z, row) if y)


def directions(gram):
    """One small vector per nonzero parity class. Only validity is needed."""
    n = len(gram)
    for i in range(n):
        yield gram[i][i], tuple(int(i == j) for j in range(n))
    best = {}
    for z in product(range(-2, 3), repeat=n):
        if not any(z):
            break
        bits = tuple(v % 2 for v in z)
        if sum(bits) < 2:
            continue
        choice = (form(z, gram), z)
        if bits not in best or choice < best[bits]:
            best[bits] = choice
    yield from sorted(best.values())


def vertices(gram, cuts):
    """Clip the initial box. Last coordinate is a positive denominator."""
    n = len(gram)
    active = {}
    for signs in product((-1, 1), repeat=n):
        point = tuple(s * gram[j][j] for j, s in enumerate(signs)) + (1,)
        active[point] = sum(1 << (2 * i + int(s == 1)) for i, s in enumerate(signs))
    k = 2 * n
    for bound, z in cuts[n:]:
        for sign in (-1, 1):
            c = tuple(sign * x for x in z) + (-bound,)
            keep, above, below = {}, [], []
            for v, mask in active.items():
                u = sum(a * b for a, b in zip(c, v))
                if u <= 0:
                    keep[v] = mask | ((1 << k) if u == 0 else 0)
                if u > 0:
                    above.append((v, mask, u))
                if u < 0:
                    below.append((v, mask, u))
            for v, m, a in above:
                for w, l, b in below:
                    # Every crossing edge shares at least n-1 active planes.
                    if (m & l).bit_count() < n - 1:
                        continue
                    y = [a * t - b * s for s, t in zip(v, w)]
                    g = gcd(*y)
                    p = tuple(t // g for t in y)
                    keep[p] = keep.get(p, 0) | (1 << k) | (m & l)
            active = keep
            k += 1
    return active


def integers(a):
    return [[int(x) for x in row] for row in a.tolist()]


def cover(rows):
    ext = [r + [-sum(r)] for r in rows]
    i = 0
    total = 0
    blocks = []
    for n in BLOCKS:
        b = fmpz_mat(ext[: i + n])
        inv = (b * b.transpose()).inv()
        # The inverse of this trailing submatrix is the projected Gram matrix.
        proj_inv = fmpq_mat([[inv[j, k] for k in range(i, i + n)] for j in range(i, i + n)])
        h, d = proj_inv.inv().numer_denom()
        u, v = proj_inv.numer_denom()
        H, U = integers(h), integers(u)
        cuts = list(directions(H))
        points = vertices(H, cuts)
        r = max(fmpq(form(p[:-1], U), p[-1] ** 2) for p in points) / (4 * v * d * d)
        blocks.append((i, n, b.transpose() * inv, H, cuts))
        total += r
        i += n
    require(i == DIM and 11834 < total < 11835, "covering estimate")
    require(
        [isqrt(int((total + t) * (DIM + 1) / 4)) for t in (0, 4084)] == [395, 459],
        "height conversion",
    )
    return blocks


def reduce_residue(t, basis, blocks):
    w = [t % M] + [0] * (DIM - 1)
    for i, n, project, H, cuts in reversed(blocks):
        co = (fmpz_mat([w + [-sum(w)]]) * project).tolist()[0][i:]
        approx = [int((x + fmpq(1, 2)).floor()) for x in co]
        while True:
            y = [2 * sum((x - k) * a for x, k, a in zip(co, approx, row)) for row in H]
            for bound, z in cuts:
                value = sum(x * a for x, a in zip(y, z))
                if abs(value) > bound:
                    sign = 1 if value > 0 else -1
                    approx = [k + sign * a for k, a in zip(approx, z)]
                    break
            else:
                break
        for k, row in zip(approx, basis[i : i + n]):
            w = [x - k * a for x, a in zip(w, row)]
    require(sum(map(abs, w)) + abs(sum(w)) <= 790, "block rounding")
    return w


def shifts(w, corrections):
    yield w
    for v in corrections:
        dot = sum(a * b for a, b in zip(w, v)) + sum(w) * sum(v)
        sign = 1 if dot <= 0 else -1
        yield [a + sign * b for a, b in zip(w, v)]


def check_sparse(witnesses, parts):
    model = next(row for row in read("frobenius-models") if row["q"] == 1024)
    f = polynomial(int(model["modulus_hex"], 16))
    require(model["modulus_hex"] == read("q1024-certificate")["modulus_hex"], "generator")
    g = polynomial(2)
    base = g.pow_mod(GROUP // M, f)
    fourth = g.pow_mod(GROUP // PRIMES[3], f)
    require(len(witnesses) == 14, "root count")
    maxima = []
    for (taps, root, t), family in zip(targets(), witnesses, strict=True):
        r = polynomial(int(root, 16))
        require(
            modulus(N, taps).compose_mod(r, f) == 0
            and r.pow_mod(GROUP // M, f) == base.pow_mod(t, f),
            "sparse projection",
        )
        r4 = r.pow_mod(GROUP // PRIMES[3], f)
        exps = []
        require(len(family) == len({row[0] for row in family}) == 32, "shifts")
        for j, w, h, k in family:
            a, b = parts(w)
            require(
                0 <= j < N
                and sum(map(abs, w)) == h + k
                and sum(w) == h - k
                and gcd(a * b * (a - b), GROUP) == 1,
                "nonprimitive fraction or bad degrees",
            )
            e = (a - b) * pow(2, -j, GROUP) % GROUP
            require(e % M == t and fourth.pow_mod(e % PRIMES[3], f) != r4, "wrong offset")
            exps.append(e)
        require(
            all(gcd(a - b, GROUP) == M for a, b in combinations(exps, 2)), "sparse quotient index"
        )
        heights = [max(row[2:]) for row in family]
        maxima.append((min(heights), max(heights)))
        print(taps, min(heights), max(heights), flush=True)
    require(tuple(map(max, zip(*maxima))) == (153, 171), "sparse heights")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--residue", type=int)
    args = parser.parse_args()
    table = full_logarithms()
    masks = sorted(table)[:DIM]
    ds = [p.bit_length() - 1 for p in masks]
    logs = [table[p] for p in masks]
    require(logs[0] == 1 and gcd(M, GROUP // M) == 1 and COFACTOR < 2 ** (70 * 14), "group data")

    def parts(w):
        require(
            len(w) == DIM and all(type(x) is int and x % d == 0 for x, d in zip(w, ds)),
            "invalid degree coordinates",
        )
        return [
            sum(max(0, s * x // d) * l for x, d, l in zip(w, ds, logs)) % GROUP for s in (1, -1)
        ]

    def exponent(w):
        a, b = parts(w)
        return (a - b) % GROUP

    data = json.loads(decompress(ARCHIVE.read_bytes()))
    basis, corr = data["basis"], data["shifts"]
    require(
        len(basis) == DIM
        and abs(fmpz_mat(basis).det()) == M * prod(ds)
        and all(exponent(row) % M == 0 for row in basis),
        "relation basis",
    )
    blocks = cover(basis)
    require(
        len(corr) == 30 and max(sum(x * x for x in v) + sum(v) ** 2 for v in corr) == 4084,
        "correction sizes",
    )
    labels = [0] + [s * exponent(v) for v in corr for s in (1, -1)]
    require(all(gcd(x - y, GROUP) == M for x, y in combinations(labels, 2)), "correction index")
    print("Verified heights 395 and 459 and all signed differences.", flush=True)
    t = args.residue if args.residue is not None else next(targets())[2]
    w = reduce_residue(t, basis, blocks)
    choices = list(shifts(w, corr))
    require(
        all(exponent(v) % M == t % M and sum(map(abs, v)) + abs(sum(v)) <= 918 for v in choices),
        "lift mismatch",
    )
    good = [v for v in choices if gcd(exponent(v), GROUP) == gcd(t, M)]
    require(len(good) >= 17, "maximal lifts")
    if args.residue is None:
        check_sparse(data["witnesses"], parts)
    else:
        print(json.dumps({hex(p): x // d for p, x, d in zip(masks, good[0], ds) if x}))


if __name__ == "__main__":
    main()
