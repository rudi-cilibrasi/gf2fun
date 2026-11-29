"""Test short rational relations between the two pentanomial roots and the generator.

Pass the compiled scripts/check_1229_order_interval_relations.cpp as the
argument. Each rectangle compares two field progressions and recovers every
exact match, including the identity corresponding to the zero lattice vector.
"""
import argparse
from itertools import combinations, permutations, product
import json
from math import gcd, isqrt
from pathlib import Path
import re
import subprocess

from check_degree_1229 import GROUP, PRIMES
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import CANDIDATES, mask_of


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1]


def basis(logarithm, period):
    a, b = (1, logarithm), (0, period)
    while True:
        if dot(b, b) < dot(a, a):
            a, b = b, a
        norm = dot(a, a)
        q = (2*dot(a, b)+norm) // (2*norm)
        if q == 0:
            break
        b = (b[0]-q*a[0], b[1]-q*a[1])
    if abs(a[0]*b[1]-a[1]*b[0]) != period or any(
        (v-logarithm*u) % period for u, v in (a, b)
    ):
        raise ArithmeticError("invalid lattice basis")
    return a, b


def search(backend, field, a, b, offset, bits_i, bits_j):
    out = subprocess.run(
        [str(backend), str(bits_i), str(bits_j), "rectangle"],
        input=" ".join(str(mask_of(v)) for v in (field, a, offset, b))+"\n",
        text=True, capture_output=True, check=True,
    ).stdout.splitlines()
    matches = [tuple(map(int, line.split()[2:])) for line in out[1:]
               if line.startswith("rectangle match ")]
    m = re.fullmatch(r"(\d+) baby interval, (\d+) retained baby steps, (\d+) giant steps, "
                     r"(\d+) Bloom positives, (\d+) equal fingerprints, (\d+) field matches\.", out[0])
    if (not m or tuple(map(int, m.groups()[:3])) != (1<<bits_i, 1<<bits_i, 1<<bits_j)
            or int(m[6]) != len(matches) or len(out) != 1+len(matches)):
        raise ArithmeticError(f"unexpected rectangle report: {out}")
    return matches


def test_rectangle(backend, field, g):
    h = g.pow_mod((1<<80)+1, field)
    for i, j in ((0, 0), (0, 1023), (1023, 0), (1023, 1023), (219, 670)):
        offset = g.pow_mod(i, field)*h.pow_mod((-j) % GROUP, field) % field
        if search(backend, field, g, h, offset, 10, 10) != [(i, j)]:
            raise ArithmeticError(f"missed planted rectangle point {(i, j)}")


def test_three(backend, field, values, period, bits):
    from flint import fmpz_mat

    logs = [item[1] for item in values.values()]
    lattice = fmpz_mat([[period, 0, 0], [-logs[1], 1, 0], [-logs[2], 0, 1]]).lll()
    vectors = [[int(lattice[i, j]) for j in range(3)] for i in range(3)]
    if abs(lattice.det()) != period or any(
            sum(x*y for x, y in zip(row, logs)) % period for row in vectors):
        raise ArithmeticError("incorrect three-dimensional relation lattice")
    inv = lattice.inv()*period
    sums = [sum(abs(int(inv[i, j])) for i in range(3)) for j in range(3)]
    last_minimum = 28_569_617_994
    short_ranges = [range(-(last_minimum*s//period), last_minimum*s//period+1) for s in sums]
    short = []
    for coeff in product(*short_ranges):
        if not any(coeff) or next(x for x in coeff if x) < 0:
            continue
        w = [sum(coeff[i]*vectors[i][j] for i in range(3)) for j in range(3)]
        height = max(map(abs, w))
        if height <= last_minimum:
            short.append((height, w))
    independent, minima = [], []
    for height, w in sorted(short):
        if fmpz_mat([*independent, w]).rank() > len(independent):
            independent.append(w)
            minima.append(height)
    if minima != [14_825_003_305, 25_799_861_831, last_minimum] or abs(fmpz_mat(independent).det()) != period:
        raise ArithmeticError("incorrect successive minima of the projected relation lattice")
    print(f"Projected successive minima: {minima}.", flush=True)
    bounds = [(1<<bits)*s//period for s in sums]
    i_limit, j_limit, k_limit = bounds
    radix = isqrt(k_limit*j_limit//i_limit)+1
    elements = []
    for row in vectors:
        v = polynomial(1)
        for e, (root, _) in zip(row, values.values()):
            v = v*root.pow_mod(e % GROUP, field) % field
        elements.append(v)
    a, b, c = elements
    def power(base, exponent):
        return base.pow_mod(exponent % GROUP, field)

    def compare(left, right):
        data = [str(mask_of(field))]
        for step, row_step, start, width, rows in (left, right):
            data.append(" ".join(map(str, (mask_of(step), mask_of(row_step),
                                          mask_of(start), width, rows))))
        out = subprocess.run([str(backend), "grid"], input="\n".join(data)+"\n", text=True,
                             capture_output=True, check=True).stdout.splitlines()
        report = re.fullmatch(r"(\d+) left points, (\d+) right points, (\d+) distinct shared keys\.", out[0])
        if not report or (int(report[1]), int(report[2])) != (left[3]*left[4], right[3]*right[4]):
            raise ArithmeticError(f"unexpected grid dimensions: {out}")
        return [tuple(map(int, line.removeprefix("grid match ").split())) for line in out[1:]]

    # Plant a unique match at the last row and column of both grids.
    g = values["generator"][0]
    h = power(g, 1<<80)
    u = power(g, 1<<40)
    v = power(g, 1<<120)
    off = power(g, 90 + 6*(1<<40) - 64*(1<<80) - 2*(1<<120))
    if compare((g, u, polynomial(1), 91, 7), (h, v, off, 65, 3)) != [(6, 90, 2, 64)]:
        raise ArithmeticError("missed planted two-dimensional field match")

    left = (a, b, power(a, -i_limit), 2*i_limit+1, radix)
    right = (power(c, -1), power(b, -radix), power(c, k_limit),
             2*k_limit+1, j_limit//radix+1)
    matches = compare(left, right)
    if matches != [(0, i_limit, 0, k_limit)]:
        raise ArithmeticError(f"three-element field relations found: {matches}")
    print(f"Three-element relations: height 2^{bits}, coefficient bounds {bounds}, "
          f"radix {radix}, {left[3]*left[4]} by {right[3]*right[4]} points; only (0,0,0).",
          flush=True)


def test_integer(backend, field, values, period, bits=54):
    for source, target in permutations(values, 2):
        a, l_a = values[source]
        b, l_b = values[target]
        residue = (l_b*pow(l_a, -1, period)) % period
        if 2*residue > period:
            residue -= period
        base = a.pow_mod(period, field)
        wanted = b*a.pow_mod((-residue) % GROUP, field) % field
        out = subprocess.run([str(backend), str(bits//2), str(bits-bits//2), "log"],
                             input=" ".join(str(mask_of(v)) for v in (field,base,wanted))+"\n",
                             text=True, capture_output=True, check=True).stdout.splitlines()
        if len(out) != 1 or not out[0].endswith(", 0 field matches."):
            raise ArithmeticError(f"{source}^(residue+M*t) to {target}: {out}")
        lower = period*((1 << (bits-1))-1)
        print(f"{source}^e={target}: |e| > 2^{lower.bit_length()-1}.", flush=True)


def test_orientations(backend, field, values, period):
    height = int(json.loads((DATA/"degree-1229-prime-pair-front.json").read_text())["floor"])
    for (name, (x, ell)), (other_name, (y, rho)) in combinations(values.items(), 2):
        lines = [" ".join(str(mask_of(t)) for t in (field, x, y))]
        steps = 0
        for _ in range(1229):
            a, b = basis(ell*pow(rho, -1, period) % period, period)
            i = height*sum(map(abs, b))//period
            j = height*sum(map(abs, a))//period
            lines.append(" ".join(map(str, (*a, *b, i, j))))
            steps += i + 2*j + 2
            rho = (2*rho) % period
        out = subprocess.run([str(backend), "orientations"], input="\n".join(lines)+"\n",
                             text=True, capture_output=True)
        expected = f"1229 orientations, {steps} progression points, only zero relations."
        if out.returncode or out.stdout.strip() != expected:
            raise ArithmeticError(f"{name}/{other_name}: {out.stdout} {out.stderr}")
        print(f"{name}/{other_name}: {expected}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--height-bits", type=int, default=78)
    parser.add_argument("--three-bits", type=int, default=51)
    parser.add_argument("--only", choices=("two", "three", "integer", "orientations"))
    args = parser.parse_args()
    backend = args.backend.resolve()
    model = next(m for m in json.loads((DATA/"degree-1229-frobenius-models.json").read_text())
                 if m["q"] == 1024)
    field = polynomial(int(model["modulus_hex"], 16))
    g = polynomial(2)
    cert = json.loads((DATA/"degree-1229-three-prime-logarithms.json").read_text())
    period = int(cert["modulus"])
    if (period != PRIMES[0]*PRIMES[1]*PRIMES[2] or GROUP % period or
            any(g.pow_mod(GROUP//p, field) == 1 for p in PRIMES[:3])):
        raise ArithmeticError("incorrect order of the projected generator")
    values = {"generator": (g, 1)}
    for name in ("product", "seroussi"):
        r = polynomial(int(model["sparse_root_hex"][name], 16))
        log = int(cert["roots"][name]["logarithm_modulo_product"])
        if (modulus(1229, CANDIDATES[name]).compose_mod(r, field) != 0
                or gcd(log, period) != 1
                or r.pow_mod(GROUP//period, field) != g.pow_mod((GROUP//period)*log, field)):
            raise ArithmeticError(f"incorrect projection for {name}")
        values[name] = r, log
    if args.only in (None, "orientations"):
        test_orientations(backend, field, values, period)
    if args.only in (None, "three"):
        test_three(backend, field, values, period, args.three_bits)
    if args.only in (None, "integer"):
        test_integer(backend, field, values, period)
    if args.only not in (None, "two"):
        return
    test_rectangle(backend, field, g)
    height = 1 << args.height_bits
    for first, second in combinations(values, 2):
        x, lx = values[first]
        y, ly = values[second]
        a, b = basis(lx*pow(ly, -1, period) % period, period)
        bound_i = height*(abs(b[0])+abs(b[1]))//period
        bound_j = height*(abs(a[0])+abs(a[1]))//period
        bits_i = max(10, bound_i.bit_length())
        bits_j = max(10, (2*bound_j).bit_length())
        midpoint = 1 << (bits_j-1)

        def value(v):
            return x.pow_mod(v[0] % GROUP, field)*y.pow_mod((-v[1]) % GROUP, field) % field

        left = value(a)
        right = value((-b[0], -b[1]))
        offset = right.pow_mod((-midpoint) % GROUP, field)
        hits = search(backend, field, left, right, offset, bits_i, bits_j)
        if hits != [(0, midpoint)]:
            points = [(i*a[0]+(j-midpoint)*b[0], i*a[1]+(j-midpoint)*b[1]) for i, j in hits]
            raise ArithmeticError(f"{first}/{second} field relations found: {points}")
        print(f"{first}/{second}: |u|,|v| <= 2^{args.height_bits}; "
              f"2^{bits_i} by 2^{bits_j} rectangle, only (0,0).", flush=True)


if __name__ == "__main__":
    main()
