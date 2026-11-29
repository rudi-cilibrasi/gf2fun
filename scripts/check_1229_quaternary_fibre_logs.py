"""Verify numerical norm logs and sparse-root factorizations in quaternary model 21149."""

import argparse
from array import array
from collections import Counter, defaultdict
import csv
import gzip
import hashlib
import json
from itertools import combinations
from math import gcd
import os
from pathlib import Path
import subprocess

from flint import fq_default_ctx, fq_default_poly_ctx

from check_degree_1229 import COFACTOR as C, GROUP, KNOWN as K, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import CANDIDATES, DEGREE

RECEIPT = DATA / "degree-1229-quaternary-fibre-logs.json"
F4 = fq_default_ctx(2, 2, "w")
RING = fq_default_poly_ctx(F4)
DIGITS = [F4([c & 1, c >> 1]) for c in range(4)]
NORM = (1 << DEGREE) + 1
ROOTS = ("product", "seroussi")


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def degree(mask):
    return (mask.bit_length()-1)//2


def unpack(mask):
    return RING([DIGITS[(mask >> (2*i)) & 3] for i in range(degree(mask)+1)])


def absolute_value(mask, omega, modulus):
    low = high = 0
    for i in range(degree(mask)+1):
        low |= ((mask >> (2*i)) & 1) << i
        high |= ((mask >> (2*i+1)) & 1) << i
    return (polynomial(low)+omega*polynomial(high)) % modulus


def direct(receipt, model):
    modulus = polynomial(int(model["binary_modulus_hex"], 16))
    omega = polynomial(int(model["constant_generator_hex"], 16))
    x = polynomial(2)
    g = unpack(int(model["relative_modulus_packed_hex"], 16))
    require(g.degree() == DEGREE and g.is_irreducible() and
            absolute_value(int(model["relative_modulus_packed_hex"], 16), omega, modulus) == 0
            and modulus.degree() == 2*DEGREE and modulus.factor()[1] == [(modulus, 1)]
            and (omega**2+omega+1) % modulus == 0,
            "invalid field models")
    base = x.pow_mod(NORM*K, modulus)
    incidences = defaultdict(list)
    indices = Counter()
    order_tests = []
    orbit_powers = []
    for entry in receipt["actual"]:
        p, e = int(entry["mask"], 16), int(entry["exponent"])
        f = unpack(p)
        require(f.is_irreducible() and f.is_monic(), "invalid sparse factor")
        v = absolute_value(p, omega, modulus).pow_mod(NORM, modulus)
        require(0 <= e < C and gcd(e, C) == 1 and
                v.pow_mod(K, modulus) == base.pow_mod(e, modulus), "false numerical log")
        powers = [v.pow_mod(GROUP//q, modulus) for q in PRIMES]
        order_tests.append(powers)
        orbit_powers.append(pow(e, DEGREE, C))
        omitted = tuple(q for q, power in zip(PRIMES, powers, strict=True) if power == 1)
        indices[omitted] += 1
        for typ, j in entry["locations"]:
            incidences[typ, j].append(f)
    equations = {(entry["type"], entry["j"]): entry for entry in receipt["equations"]}
    for typ, name in enumerate(ROOTS):
        binary_root = polynomial(int(model["sparse_root_hex"][name], 16))
        taps = CANDIDATES[name]
        require(1+sum((binary_root.pow_mod(i, modulus) for i in (*taps, DEGREE)),
                      polynomial(0)) == 0, "coordinate does not satisfy the sparse polynomial")
        r = RING([DIGITS[int(c)] for c in binary_root]) % g
        first = r
        for j in range(DEGREE):
            for f in incidences.get((typ, j), ()):
                require((r % f).is_zero(), "claimed factor absent from sparse conjugate")
            if (typ, j) in equations:
                entry = equations[typ, j]
                known = set(entry["known"])
                product = RING.one()
                unknown = polynomial(1)
                for key, multiplicity in entry["factors"]:
                    p = int(key, 16)
                    f = unpack(p)
                    require(multiplicity > 0 and f.is_monic() and f.is_irreducible(),
                            "incorrect witness irreducible")
                    product *= f**multiplicity
                    if key not in known:
                        v = absolute_value(p, omega, modulus)
                        unknown = (unknown*v.pow_mod(multiplicity, modulus)) % modulus
                require(r.monic() == product, "wrong complete sparse factorization")
                rhs = (base.pow_mod(int(entry["offset"]), modulus) *
                       unknown.pow_mod(NORM*K, modulus)) % modulus
                require(binary_root.pow_mod(K*((1 << (j+1)) % GROUP), modulus) == rhs,
                        "false projected equation in the original field")
            r = (r*r) % g
        require(r == first, "incomplete Frobenius orbit")
    require(all(gcd(u-v, C) == 1 for u, v in combinations(orbit_powers, 2)),
            "overlapping prime-factor Frobenius orbits")
    full_ratios = sum(all(x != y for x, y in zip(left, right, strict=True))
                      for left, right in combinations(order_tests, 2))
    require(full_ratios == len(order_tests)*(len(order_tests)-1)//2, "an ordinary norm quotient has deficient order")
    print(f"Verified {full_ratios} primitive quotients of two distinct factor norms.")
    print(f"Verified {len(receipt['actual'])} field logarithms, {sum(map(len, incidences.values()))} "
          f"sparse incidences and {len(equations)} complete projected factorizations.")
    print("Full indices of these factor norms:", dict(indices))
    return indices


class Constants:
    """Logarithm and power tables for the small constant fields only."""

    def __init__(self, m):
        self.q = 1 << m
        self.order = self.q**2-1
        self.powers = array("I", [0])*(2*self.order)
        self.logs = array("i", [-1])*(self.order+1)
        modulus = {9: 0x41403, 10: 0x100009}[m]
        v = 1
        for i in range(self.order):
            require(self.logs[v] == -1, "nonprimitive constant-field element")
            self.powers[i] = self.powers[i+self.order] = v
            self.logs[v] = i
            v <<= 1
            if v > self.order:
                v ^= modulus
        require(v == 1, "wrong constant-field modulus")
        self.omega = self.powers[self.order//3]

    def mul(self, a, b):
        return self.powers[self.logs[a]+self.logs[b]] if a and b else 0

    def power(self, a, n):
        return self.powers[self.logs[a]*n % self.order] if a else 0

    def pack(self, coefficients, conjugate=False):
        digits = {0: 0, 1: 1, self.omega: 3 if conjugate else 2,
                  self.omega ^ 1: 2 if conjugate else 3}
        return sum(digits[c] << (2*i) for i, c in enumerate(coefficients))

    def product(self, left, right):
        result = [0]*(len(left)+len(right)-1)
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                result[i+j] ^= self.mul(a, b)
        return result

    def load(self, initial, supplements=None):
        entries = {}
        modulus = C if supplements is None else GROUP
        inv = pow(C, -1, K) if supplements is not None else None
        used = 0
        with gzip.open(DATA / f"degree-1229-q{self.q}-quaternary-logs.csv.gz", "rt") as raw:
            for row in csv.DictReader(raw):
                u, e = int(row["mask"], 0), int(row["exponent"])
                require(0 <= e < C, "invalid projected exponent")
                if supplements is not None:
                    e += C * ((supplements[u]-e)*inv % K)
                    used += 1
                coeffs = [1]
                t = u
                while True:
                    require(t not in entries, "duplicate source orbit")
                    entries[t] = e
                    coeffs = self.product(coeffs, [t, 1])
                    t = self.power(t, 4)
                    if t == u:
                        break
                p = self.pack(coeffs)
                ell = (degree(p)*e) % modulus
                require(initial.setdefault(p, ell) == ell, "inconsistent source labels")
        require(supplements is None or used == len(supplements), "extra supplementary orbit labels")
        require(len(entries) == self.order+1, "incomplete constant-field log table")
        return entries

    def circle(self, spec, entries, denominator, modulus=C):
        m, t, line, b, d = spec
        q = self.q
        require(q == 1 << m and t in (2, 3) and m % t == 0 and
                self.power(b, 4**t) == b and self.power(d, 4**t) == d and
                self.power(d, q) == d and line in (0, 1), "incorrect circle field")
        bb = self.power(b, q)
        radius = self.mul(b, bb) ^ d
        if line:
            require(b != 0, "singular affine line")
            eta = next(x for x in range(1, self.order+1) if self.power(x, q) ^ x == 1)
            real = [0]+[self.powers[i*(q+1)] for i in range(q-1)]
            points = [self.mul(self.power(b, -1), z ^ self.mul(eta, d)) for z in real]
        else:
            require(radius != 0 and self.logs[radius] % (q+1) == 0, "singular Hermitian circle")
            root = self.logs[radius]//(q+1)
            points = [bb ^ self.powers[(root+i*(q-1)) % self.order] for i in range(q+1)]
        require(len(set(points)) == len(points), "repeated source")
        for v in points:
            vq = self.power(v, q)
            lhs = (0 if line else self.mul(v, vq)) ^ self.mul(b, v) ^ self.mul(bb, vq) ^ d
            require(lhs == 0, "point off its source circle")
        h0 = [1, self.omega ^ 1, 1, self.omega, self.omega]
        h1 = [0, 1, 1]
        left, right = [b, 1-line], [d, bb]
        s = 1 if m == 9 else 2
        if s == 2:
            h0 = [self.power(c, 2) for c in h0]
            left, right = self.product(left, left), self.product(right, right)
        first, second = self.product(left, h0), self.product(right, h1)
        for i, c in enumerate(second):
            first[i] ^= c
        norm = [1]
        for _ in range(t):
            norm = self.product(norm, first)
            first = [self.power(c, 4) for c in first]
        compact = unpack(self.pack(norm, conjugate=(m == 9)))
        scalar, factors = compact.factor()
        product = RING([scalar])
        terms = {}
        for f, mult in factors:
            p = sum((int(c.to_list()[0]) + 2*int(c.to_list()[1])) << (2*i)
                    for i, c in enumerate(f))
            terms[p] = mult
            product *= f**mult
        require(product == compact, "wrong compact circle factorization")
        rhs = t*(denominator+s*pow(q, -1, modulus)*sum(entries[z] for z in points)) % modulus
        return rhs, terms


def summarize(logs):
    digest = hashlib.sha256()
    for p, e in sorted(logs.items()):
        digest.update(f"{p:x},{e}\n".encode())
    return {"size": len(logs), "units": sum(gcd(e, C) == 1 for e in logs.values()),
            "degrees": {str(k): v for k, v in Counter(map(degree, logs)).items()},
            "sha256": digest.hexdigest()}


def solve(rows, logs, modulus=C):
    new = {}
    while True:
        pending = []
        before = len(logs)
        for rhs, terms in rows:
            missing = [p for p in terms if p not in logs]
            if len(missing) > 1:
                pending.append((rhs, terms))
                continue
            remainder = (rhs-sum(m*logs.get(p, 0) for p,m in terms.items())) % modulus
            if missing:
                p = missing[0]
                logs[p] = new[p] = remainder*pow(terms[p], -1, modulus) % modulus
            else:
                require(remainder == 0, "inconsistent known logarithms")
        if len(logs) == before:
            return new
        rows = pending


def run_backend(backend, mode, payload, jobs):
    result = subprocess.run([backend, mode], input=payload, text=True, stdout=subprocess.PIPE,
                            env=dict(os.environ, OMP_NUM_THREADS=str(jobs)), check=True)
    return result.stdout.splitlines()


def unpack_factors(values):
    require(len(values) % 2 == 0, "truncated factorization")
    factors = dict(zip(values[::2], values[1::2], strict=True))
    require(len(factors)*2 == len(values) and all(m > 0 for m in factors.values()),
            "invalid multiplicities")
    return factors


def catalogue(receipt, backend, jobs, supplements=None, extensions=(9, 10)):
    modulus = GROUP if supplements else C
    initial = {}
    circle_rows = []
    for m in extensions:
        field = Constants(m)
        entries = field.load(initial, supplements(m) if supplements else None)
        for spec in receipt["circles"]:
            if spec[0] == m:
                circle_rows.append(field.circle(spec, entries, initial[4]+initial[5], modulus))
    def projected(table):
        return {p: e % C for p, e in table.items()} if supplements else table
    complete = set(extensions) == {9, 10}
    if complete:
        require(summarize(projected(initial)) == receipt["tables"]["initial"], "wrong initial log table")
    logs = initial.copy()
    denominator = logs[4]+logs[5]
    lines = run_backend(backend, "pullbacks", "".join(f"{p}\n" for p in initial), jobs)
    rows, seen = [], set()
    for line in lines:
        p, *values = map(int, line.split())
        require(p in initial and p not in seen, "unexpected pullback")
        seen.add(p)
        rhs = (degree(p)*denominator+pow(512, -1, modulus)*initial[p]) % modulus
        rows.append((rhs, unpack_factors(values)))
    require(len(seen) == len(initial), "incomplete pullback table")
    pulled = solve(rows, logs, modulus)
    circles = solve(circle_rows, logs, modulus)
    if complete:
        for key, table in (("pullback", pulled), ("circle", circles)):
            require(summarize(projected(table)) == receipt["tables"][key], f"wrong {key} log table")
    new = pulled | circles
    for entry in receipt["actual"]:
        p = int(entry["mask"], 16)
        if complete or p in new:
            require(new[p] % C == int(entry["exponent"]), "wrong sparse factor log")
    print(f"Verified {len(pulled):,} pullback and {len(circles)} circle logarithms.", flush=True)
    return logs, new


def sparse_rows_digest(rows):
    digest = hashlib.sha256()
    for (typ, j), fs in sorted(rows.items()):
        text = ",".join(f"{p:x}^{m}" for p,m in sorted(fs.items()))
        digest.update(f"{typ},{j},{text}\n".encode())
    return digest.hexdigest()


def sparse_census(receipt, model, backend, jobs, logs, new):
    source = [model["relative_modulus_packed_hex"], *(model["sparse_root_hex"][s] for s in ROOTS)]
    lines = run_backend(backend, "conjugates", "".join(f"{int(s, 16)}\n" for s in source), jobs)
    rows, frequency = {}, Counter()
    locations = defaultdict(list)
    for line in lines:
        typ, j, *values = map(int, line.split())
        require(typ in (0, 1) and 0 <= j < DEGREE and (typ,j) not in rows, "invalid conjugate")
        factors = unpack_factors(values)
        rows[typ, j] = factors
        frequency.update(factors.keys())
        for p in factors.keys() & new.keys():
            locations[p].append([typ, j])
    require(len(rows) == 2*DEGREE, "missing sparse conjugates")
    require(sparse_rows_digest(rows) == receipt["sparse_rows_sha256"], "wrong sparse factorizations")
    actual = [{"mask": hex(p), "exponent": str(logs[p]), "locations": sorted(v)}
              for p,v in sorted(locations.items())]
    require(actual == receipt["actual"], "wrong census of sparse factors with new logarithms")
    for entry in receipt["equations"]:
        fs = rows[entry["type"], entry["j"]]
        known = sorted(p for p in fs if p in logs)
        require(entry["known"] == [hex(p) for p in known] and
                int(entry["offset"]) == sum(fs[p]*logs[p] for p in known) % C,
                "wrong decomposition of the known offset")
    best = {}
    private = []
    for (typ,j), fs in rows.items():
        unknown = [p for p in fs if p not in logs]
        degrees = sorted(map(degree, unknown), reverse=True)
        criteria = {"count": [len(degrees), sum(degrees), degrees],
                    "max": [max(degrees, default=0), len(degrees), degrees],
                    "total": [sum(degree(p)*fs[p] for p in unknown), len(degrees), degrees]}
        for scope in ("all", "uses_new"):
            if scope == "uses_new" and not any(p in new for p in fs):
                continue
            for name, metric in criteria.items():
                key = typ, scope, name
                if key not in best or (metric,j) < best[key]:
                    best[key] = metric, j
        private.append(max((degree(p) for p in unknown if frequency[p] == 1 and gcd(fs[p], C) == 1),
                           default=0))
    expected = {(typ,scope,name): (metric,j) for typ,scope,name,j,metric in receipt["best"]}
    require(best == expected and min(private) == receipt["smallest_largest_private_degree"],
            "wrong sparse residual or private-factor extremum")
    print(f"Verified all {len(rows)} conjugates and a private irreducible of degree at least "
          f"{min(private)} in each.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, help="also regenerate both complete censuses with NTL")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--export-logs", type=Path, help="write the verified combined mask,exponent CSV")
    args = parser.parse_args()
    if args.export_logs and not args.backend:
        parser.error("--export-logs requires --backend")
    receipt = json.loads(RECEIPT.read_text())
    model = next(row for row in json.loads((DATA/"degree-1229-quaternary-models.json").read_text())
                 if row["id"] == 21149)
    indices = direct(receipt, model)
    require(indices == {(): len(receipt["actual"])}, "a factor norm misses a known order projection")
    if args.backend:
        require(args.jobs > 0, "jobs must be positive")
        backend = args.backend.resolve()
        logs, new = catalogue(receipt, backend, args.jobs)
        if args.export_logs:
            with args.export_logs.open("w", newline="") as destination:
                writer = csv.writer(destination)
                writer.writerow(("mask", "exponent"))
                writer.writerows((hex(p), e) for p, e in sorted(logs.items()))
        sparse_census(receipt, model, backend, args.jobs, logs, new)
