"""Small factors of the exceptional odd binomial compositions, for even d.

Pass --backend with the compiled check_odd_binomial_orbits.cpp to reproduce
the exhaustive outer search. The default verifies divisibility, lifts each
factor through degree 200 and computes exact densities for the archive.
"""
import argparse
from collections import Counter
import csv
from fractions import Fraction
from functools import cache
from math import gcd, prod
from pathlib import Path
import subprocess

from check_factor_base import DATA, irreducible, polynomial


BOUND = 200


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def normalize(rows):
    reduced = []
    for j, r in sorted(set(rows)):
        if all(j % k or r % k != s for k, s in reduced):
            reduced.append((j, r))
    return tuple(reduced)


@cache
def primes(n):
    ans = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            ans.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ans.append(n)
    return ans


@cache
def survivor(rows):
    """Fraction of integers avoiding every forbidden residue."""
    if not rows:
        return Fraction(1)
    if rows[0][0] == 1:
        return Fraction(0)
    if len({j for j, r in rows}) == 1:
        return 1-Fraction(len(rows), rows[0][0])

    # Connected components under shared prime divisors are independent.
    components = []
    for j, r in rows:
        modulus, group = j, [(j, r)]
        for i in range(len(components)-1, -1, -1):
            if gcd(components[i][0], modulus) > 1:
                other, more = components.pop(i)
                modulus *= other
                group.extend(more)
        components.append((modulus, group))
    if len(components) > 1:
        return prod(survivor(tuple(sorted(group))) for _, group in components)

    counts = Counter(p for j, _ in rows for p in primes(j))
    p = max(counts, key=lambda q: Fraction(counts[q], q))
    total = 0
    for a in range(p):
        # Substitute d = p*u+a and solve the remaining congruences for u.
        total += survivor(normalize(
            (j//p, (r-a)//p) if j % p == 0 else (j, (r-a)*pow(p, -1, j) % j)
            for j, r in rows if j % p or r % p == a))
    return total/p


def kernel_dimension(j, r, f):
    """Linearized gcd over F_2[T]/f. Key i means exponent 2**i."""
    t, zero, one = polynomial(2), polynomial(0), polynomial(1)
    a = {j: one, 0: one}
    b = {1: one, 0: t}
    b[r] = b.get(r, zero) + one
    if not b[r]:
        del b[r]
    while b:
        degree = max(b)
        if degree == 0:
            return 0
        inv = b[degree].xgcd(f)[1]
        b = {i: c*inv % f for i, c in b.items()}
        # Reduce a by scalar multiples of Frobenius powers of b.
        shifts = [b]
        while a and max(a) >= degree:
            shift = max(a)-degree
            c = a.pop(degree+shift)
            while len(shifts) <= shift:
                shifts.append({i: v*v % f for i, v in shifts[-1].items()})
            for i, w in shifts[shift].items():
                if i == degree:
                    continue
                h = i+shift
                a[h] = a.get(h, zero)+c*w % f
                if not a[h]:
                    del a[h]
        a, b = b, a
    return max(a)


def lift(outer):
    result = Counter()
    for degree, residue, mask in outer:
        records = {}
        f = polynomial(mask)
        for j in range(degree, BOUND+1, degree):
            for r in range(residue, j, degree):
                if j % 2 == 0 and r % 2:
                    continue
                e = (1 << kernel_dimension(j, r, f))-1
                e -= sum(num for (k, s), num in records.items() if j % k == 0 and r % k == s)
                require(e >= 0 and e*degree % j == 0, "invalid exact-degree count")
                if e:
                    records[j, r] = e
                    result[j, r] += e*degree//j
        if mask == 0x2b49 and residue == 6:
            for m, count in [(1, 1), (2, 2), (3, 6), (4, 12), (6, 54), (12, 4020)]:
                require(records[13*m, 84 % (13*m)] == count, "wrong degree-13 fibre")
    return result


def load():
    with (DATA / "odd-binomial-orbits.csv").open() as handle:
        rows = [(int(row["degree"]), int(row["residue"]), int(row["mask_hex"], 16))
                for row in csv.DictReader(handle)]
    require(sorted(set(rows)) == rows, "repeated or unsorted row")
    x = polynomial(2)
    for j, r, mask in rows:
        f = polynomial(mask)
        require(f.degree() == j and 0 <= r < j and r % gcd(2, j) == 0 and irreducible(f),
                "invalid irreducible or residue")
        require((x.pow_mod((1 << r)+1, f) + x**3 + 1) % f == 0, "not an outer factor")
    return rows


def coverage(rows):
    # The extra forbidden class removes the odd parameters. Condition on even d.
    return 1 - 2*survivor(normalize(set(rows) | {(2, 1)}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, help="compiled check_odd_binomial_orbits.cpp")
    args = parser.parse_args()
    outer = load()
    small = [(j, r, mask) for j, r, mask in outer if j <= BOUND]
    if args.backend:
        lines = subprocess.check_output([str(args.backend.resolve()), str(BOUND)], text=True)
        actual = sorted(tuple(map(int, line.split())) for line in lines.splitlines())
        require(actual == small, "exhaustive small-factor list differs")
    require((13, 6, 0x2b49) in small, "missing special fibre")
    lifts = lift(small)
    all_rows = {(j, r) for j, r, mask in outer}
    small_rows = {(j, r) for j, r, mask in small}
    require((len(small), len(small_rows), len(lifts), sum(lifts.values())) == (109, 107, 223, 877),
            "wrong small-factor counts")
    require((len(outer), len(all_rows)) == (194, 192), "wrong archive counts")
    require(lifts.most_common(1) == [((156, 84), 335)], "incorrect maximum")
    rates = [coverage(small_rows), coverage(lifts), coverage(all_rows)]
    require([int(q*10**6) for q in rates] == [953052, 926774, 966608], "wrong coverage rates")
    for title, rate in zip(("outer through 200", "composition through 200", "all outer rows"), rates):
        print(f"{title}  {float(rate):.10%} of even d")
        print(rate)

    remaining = [d for d in range(6, 501, 2)
                 if not any(d % j == r and j < (1 << d)+1 for j, r in all_rows)]
    require(remaining == [44, 64, 98, 146, 184, 280, 388, 404, 424, 458, 470],
            "wrong finite survivors")
    print("Unexcluded even parameters from 6 through 500", remaining)


if __name__ == "__main__":
    main()
