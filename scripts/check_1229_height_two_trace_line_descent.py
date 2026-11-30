"""Reconstruct the two projective trace-line descents in the (6,246) model.

Run with NumPy, SymPy and python-flint. --cofactor accepts the compact .h2log
archive or its dense checkpoint. All finite geometry is regenerated.
"""

import argparse
import csv
import gzip
import hashlib
import json
import os
import subprocess
from math import gcd
from pathlib import Path

import numpy as np
from check_1229_height_two import binary_polynomial, scalar
from check_1229_height_two_cubic_census import circle_logs
from check_1229_height_two_norm_pairs import model_parameters, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_height_two_translated_circles import model, scalar_table
from check_1229_sparse_frobenius import SUPPORT_DIGEST, SUPPORTS
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from period_coordinate import CANDIDATES

Q = 1024
LAMBDA, MU = 713, 879
R, S, T = 161, 429, 41
ROWS = DATA / "degree-1229-height-two-trace-line-descent.json"


class CubicConstants:
    """B[z]/(z^3+z+1), coefficients packed in three ten-bit digits."""

    def __init__(self):
        _, self.table, self.squares, self.reciprocal, _ = scalar_table()
        # The q-Frobenius on z is z^2, since 10 = 1 mod 3.
        images = [int(self.mul(1 << j, 1 << j)) ^ (1 << j) for j in range(30)]
        basis = {}
        for j, image in enumerate(images):
            preimage = 1 << j
            while image and image.bit_length() in basis:
                other, lifted = basis[image.bit_length()]
                image ^= other
                preimage ^= lifted
            if image:
                basis[image.bit_length()] = image, preimage
        require(len(basis) == 29, "wrong Artin--Schreier rank")
        self.trace_mask = 0
        lifts = []
        for j in range(30):
            image, preimage = 1 << j, 0
            for pivot in sorted(basis, reverse=True):
                if (image >> (pivot - 1)) & 1:
                    image ^= basis[pivot][0]
                    preimage ^= basis[pivot][1]
            if image:
                self.trace_mask |= 1 << j
            lifts.append(preimage)
        self.lifts = np.zeros((4, 256), dtype=np.int32)
        for i in range(4):
            for j in range(8):
                if 8 * i + j < 30:
                    self.lifts[i, (np.arange(256) >> j) % 2 != 0] ^= lifts[8 * i + j]
        self.parity = np.array([i.bit_count() % 2 for i in range(256)], dtype=bool)

    @staticmethod
    def coords(x):
        return x & 1023, (x >> 10) & 1023, x >> 20

    @staticmethod
    def pack(a, b, c):
        return a | (b << 10) | (c << 20)

    def mul(self, x, y):
        a, b, c = self.coords(x)
        d, e, f = self.coords(y)
        t = self.table
        p, q, r = t[a, d], t[b, e], t[c, f]
        h = t[a ^ b, d ^ e] ^ p ^ q
        i = t[a ^ c, d ^ f] ^ p ^ r
        j = t[b ^ c, e ^ f] ^ q ^ r
        return self.pack(p ^ j, h ^ j ^ r, i ^ q ^ r)

    def scale(self, x, k):
        a, b, c = self.coords(x)
        return self.pack(self.table[a, k], self.table[b, k], self.table[c, k])

    def frob(self, x):
        a, b, c = self.coords(x)
        return self.pack(a, c, b ^ c)

    def norm(self, x):
        value = self.mul(x, self.mul(self.frob(x), self.frob(self.frob(x))))
        require(np.all(value < Q), "invalid relative norm")
        return value

    def inv(self, x):
        conjugates = self.mul(self.frob(x), self.frob(self.frob(x)))
        denominator = self.mul(x, conjugates)
        require(np.all((denominator > 0) & (denominator < Q)), "singular inverse")
        return self.scale(conjugates, self.reciprocal[denominator])

    def trace(self, x):
        x = x & self.trace_mask
        return np.logical_xor.reduce(
            [self.parity[(x >> j) & 255] for j in (0, 8, 16, 24)]
        )

    def lift(self, x):
        y = np.bitwise_xor.reduce(
            [self.lifts[i, (x >> (8 * i)) & 255] for i in range(4)]
        )
        require(np.all(self.mul(y, y) ^ y == x), "invalid quadratic root")
        return y

    def place(self, y):
        x = self.mul(self.scale(y, MU) ^ LAMBDA, self.inv(y ^ 1))
        require(np.all(x >= Q), "unexpected rational endpoint")
        z = self.frob(x)
        zz = self.frob(z)
        a, b, c = (
            x ^ z ^ zz,
            self.mul(x, z) ^ self.mul(x, zz) ^ self.mul(z, zz),
            self.norm(x),
        )
        require(np.all((a | b | c) < Q), "nonrational minimal polynomial")
        return self.pack(c, b, a)

    def compact(self, b, side):
        bq = self.frob(b)
        h = self.mul(b, bq)
        if side == 0:
            return (
                1 ^ self.scale(h, S),
                T ^ self.scale(b, S) ^ self.scale(h, R),
                self.scale(b, R),
            )
        return bq, self.scale(h, S) ^ self.scale(bq, T) ^ 1, self.scale(h, R) ^ T

    def sextics(self, m, n):
        # Transform the monic quadratic in w to the original x chart.
        lead = self.inv(1 ^ m ^ n)
        a = self.mul(lead, self.scale(m, LAMBDA ^ MU))
        c = self.mul(
            lead,
            self.squares[LAMBDA] ^ self.scale(m, 246) ^ self.scale(n, self.squares[MU]),
        )
        require(np.all((a >= Q) | (c >= Q)), "quadratic descends to B")
        poly = [np.ones_like(a)]
        for _ in range(3):
            tmp = [np.zeros_like(a) for _ in range(len(poly) + 2)]
            for j, value in enumerate(poly):
                tmp[j] ^= self.mul(c, value)
                tmp[j + 1] ^= self.mul(a, value)
                tmp[j + 2] ^= value
            poly = tmp
            a, c = self.frob(a), self.frob(c)
        require(
            np.all(poly[-1] == 1) and all(np.all(k < Q) for k in poly),
            "wrong sextic norm",
        )
        return sum(k.astype(np.int64) << (10 * i) for i, k in enumerate(poly[:-1]))

    def parameters(self):
        require(
            self.norm(1896) == self.reciprocal[R], "wrong norm-coset representative"
        )
        i = np.arange(Q * Q + Q + 1, dtype=np.int32)
        y = np.where(
            i < Q * Q,
            self.pack(1, i & 1023, i >> 10),
            np.where(i < Q * Q + Q, self.pack(0, 1, i - Q * Q), self.pack(0, 0, 1)),
        )
        b = self.mul(1896, self.mul(self.frob(y), self.inv(y)))
        require(
            len(np.unique(b)) == len(b) and np.all(self.norm(b) == self.reciprocal[R]),
            "norm coset",
        )
        return b[(b < self.frob(b)) & (b < self.frob(self.frob(b)))]

    def line(self, b, side):
        # y=z+j z² (j in B), with the extra direction z², spans the trace-zero plane.
        y = np.r_[self.pack(0, 1, np.arange(Q, dtype=np.int32)), self.pack(0, 0, 1)]
        z = self.mul(self.frob(y), self.inv(y))
        if side:
            z = self.inv(z)
        eta = self.mul(z, self.inv(b))
        require(
            len(np.unique(eta)) == Q + 1 and np.all(self.norm(eta) == R),
            "incorrect line",
        )
        h = self.mul(b, self.frob(b))
        middle = self.mul(self.frob(b), self.frob(eta)) if side else self.mul(b, eta)
        require(
            np.all(1 ^ middle ^ self.mul(h, self.mul(eta, self.frob(eta))) == 0),
            "wrong source roots",
        )
        return self.place(eta)


def census(field, samples=None):
    parameters = field.parameters()
    require(len(parameters) == 349867, "wrong parameter count")
    edges, sextics, determined = [], [], []
    for side in (0, 1):
        a, b, c = field.compact(parameters, side)
        require(np.all(a != 0) and np.all(b != 0), "degree loss or repeated root")
        m, n = field.mul(b, field.inv(a)), field.mul(c, field.inv(a))
        value = field.mul(n, field.inv(field.mul(m, m)))
        irr = field.trace(value)
        sextics.append(field.sextics(m[irr], n[irr]))
        if samples is not None:
            samples.append((int(sextics[-1][0]), 0, int(parameters[irr][0]), side))
        z = field.mul(m[~irr], field.lift(value[~irr]))
        zz = z ^ m[~irr]
        ee = np.array([field.place(z), field.place(zz)])
        edges.extend(ee)
        for i, y in enumerate((z, zz)):
            known = field.norm(y) == R
            determined.extend(
                zip(
                    ee[1 - i, known].tolist(),
                    ee[i, known].tolist(),
                    parameters[~irr][known].tolist(),
                    [side] * int(sum(known)),
                )
            )
    ends = np.concatenate(edges)
    six = np.concatenate(sextics)
    determined.sort()
    require(
        len(ends) == len(np.unique(ends)) == 699292
        and len(six) == len(np.unique(six)) == 350088,
        "duplicate or missing compact places",
    )
    require(
        len(determined) == len({a for a, *_ in determined}) == 691
        and not ({a for a, *_ in determined} & {b for _, b, *_ in determined}),
        "wrong cubic pivots",
    )
    print(
        "350,088 distinct sextics, 349,646 disjoint cubic pairs, 691 individually determined cubics."
    )
    return determined, six


def circle_table(field, keys, exponents):
    a, c = divmod(keys, Q)
    masks = field.pack(field.table[246, c] ^ 6, 246 ^ c ^ field.table[6, a], c ^ 1)
    return dict(zip(masks.tolist(), map(int, exponents), strict=True))


def numerical(field, rows, logs, modulus, geometry):
    keys, values = circle_logs(logs, modulus, geometry)
    known = circle_table(field, keys, values)
    inverse2 = pow(2, -1, modulus)

    # W_s uses the quadratic-constant norm; the first q entries have label s².
    def linear(s):
        return int(logs[field.squares[s]]) * inverse2 % modulus

    ell_mu = linear(MU)
    chart_t = int(field.table[LAMBDA ^ field.table[MU, T], field.reciprocal[1 ^ T]])
    results = {}
    for target, partner, b, side in rows:
        sources = field.line(b, side)
        total = sum(known[int(i)] - 3 * ell_mu for i in sources)
        denominator = 3 * (linear(chart_t) - ell_mu)
        if side == 0:
            denominator += 3 * (linear(LAMBDA) - ell_mu)
        results[target] = (
            total * pow(Q, -1, modulus)
            + denominator
            + 6 * ell_mu
            - known.get(partner, 0)
        ) % modulus
    return results


def literal_incidences(record, catalogue, certificates, conjugates):
    base = fq_default_ctx(
        modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var="z"
    )
    ring = fq_default_poly_ctx(base)
    scalars = [scalar(i, base) for i in range(Q)]

    def unpack(mask, size):
        return ring([scalars[(mask >> (10 * j)) & 1023] for j in range(size)])

    F = unpack(int(record["relative_modulus_packed_hex"], 16), 1230)
    X = ring.gen()
    l, m, u, v = (scalars[i] for i in (LAMBDA, MU, 6, 246))
    a, b, t = (scalars[i] for i in (R, S, T))
    require(
        l * m == v
        and l / m == a
        and a**341 != 1
        and u / (l * l + l + v) == m
        and u / (m * m + m + v) == l,
        "incorrect two-cycle or cube class",
    )
    # Conjugate R by the projectivity, as a rational-function identity.
    num, den = m * X + l, X + 1
    hh = num * num + num * den + v * den * den
    require(
        (u * den * den + l * hh) * X * (X + t)
        == (a + b * X) * (u * den * den + m * hh),
        "wrong chart map",
    )
    Y = X**Q
    require((X * (Y * Y + Y + v) + u) % F == 0, "invalid model field equation")
    period = binary_polynomial(int(record["period_hex"], 16), ring) % F
    basis = [period]
    for _ in range(1, 1229):
        basis.append((basis[-1] * basis[-1]) % F)
    require((basis[-1] * basis[-1]) % F == period, "period fails Frobenius closure")
    archive = gzip.decompress(SUPPORTS.read_bytes())
    require(
        hashlib.sha256(archive).hexdigest() == SUPPORT_DIGEST, "wrong sparse census"
    )
    positions = {item["row"] // 2 for item in conjugates}
    catalogue_rows = {
        j: r
        for j, r in enumerate(csv.DictReader(archive.decode().splitlines()))
        if j in positions
    }
    require(
        len({tuple(v["taps"]) for v in conjugates}) == len(conjugates) == 5,
        "incorrect conjugate list",
    )
    for item in conjugates:
        source = catalogue_rows[item["row"] // 2]
        taps = [int(source[k]) for k in "abc"]
        if item["row"] % 2:
            taps = [1229 - e for e in reversed(taps)]
        require(
            item["taps"] == taps
            and int(source["missing_mask"]) == item["known_missing"] == 0,
            "incorrect oriented sparse catalogue entry",
        )
        code = int(item["normal"], 16)
        taps, shift, label = item["taps"], item["shift"], item["place"]
        require(
            0 < code.bit_length() <= 1229 and 0 <= shift < 1229 and label in catalogue,
            "invalid sparse incidence",
        )
        r = sum(
            (basis[(j + shift) % 1229] for j in range(1229) if code >> j & 1),
            ring.zero(),
        )
        require(
            1 + sum((r.pow_mod(i, F) for i in (*taps, 1229)), ring.zero()) == 0
            and r % unpack((1 << 30) | label, 4) == 0,
            "literal pentanomial conjugate fails",
        )
    print(
        f"{len(conjugates)} distinct pentanomial roots contain a new cubic in a Frobenius representative."
    )
    for name, pairs in certificates.items():
        r = binary_polynomial(int(record["sparse_root_hex"][name], 16), ring) % F
        require(
            1 + sum((r.pow_mod(i, F) for i in (*CANDIDATES[name], 1229)), ring.zero())
            == 0,
            "wrong sparse root",
        )
        require(
            pairs == sorted(pairs) and len(pairs) == len({e for e, _ in pairs}),
            "duplicate power",
        )
        for e, label in pairs:
            P = unpack((1 << 30) | label, 4)
            require(
                label in catalogue
                and P.is_irreducible()
                and gcd(10 * e, GROUP) == 1
                and r.pow_mod(e, F) % P == 0,
                "invalid literal sparse power divisor",
            )
        print(
            f"{name}: {len(pairs)} canonical powers with a new irreducible cubic divisor."
        )


def digest_logs(values, modulus):
    width = (modulus.bit_length() + 7) // 8
    return hashlib.sha256(
        b"".join(v.to_bytes(width, "little") for v in values)
    ).hexdigest()


def check(args):
    receipt = json.loads(ROWS.read_text())
    f = CubicConstants()
    samples = []
    rows, _ = census(f, samples)
    all_rows = rows + samples
    certificates = receipt["sparse_power_incidences"]
    with gzip.open(DATA / "degree-1229-height-two-models.json.gz", "rt") as stream:
        models = json.load(stream)["models"]
    (source,) = (m for m in models if [m["u"], m["v"]] == [6, 246])
    require(
        set(certificates) == {"product", "seroussi"}
        and [len(certificates[k]) for k in ("product", "seroussi")] == [33, 36],
        "incomplete source list",
    )
    literal_incidences(
        source, {r[0] for r in rows}, certificates, receipt["sparse_conjugates"]
    )
    geometry = model()
    moduli = list(PRIMES[:2])
    logs = [
        np.frombuffer(gzip.decompress((DATA / name).read_bytes()), dtype="<u2")
        for name in (
            "degree-1229-height-two-radon-36871.bin.gz",
            "degree-1229-height-two-46703.bin.gz",
        )
    ]
    if args.cofactor:
        moduli.append(COFACTOR)
        logs.append(cofactor_exponents(args.cofactor))
    profiles = [
        numerical(f, all_rows, z, m, geometry)
        for z, m in zip(logs, moduli, strict=True)
    ]
    for p, m in zip(profiles, moduli, strict=True):
        digest = digest_logs(p.values(), m)
        if str(m) in receipt["log_sha256"]:
            require(
                digest == receipt["log_sha256"][str(m)],
                "incorrect projected logarithm digest",
            )
        print(
            f"{m.bit_length()}-bit modulus: {digest}; {sum(gcd(i, m) == 1 for i in p.values())} units."
        )
    if args.orders:
        (common,) = (
            r
            for r in json.loads(
                (DATA / "degree-1229-frobenius-models.json").read_text()
            )
            if r["q"] == Q
        )
        large, theta, period, emb, small, small_period, _ = model_parameters(
            common, [6, 246]
        )
        params = [large, theta, *PRIMES, period, small, small_period, emb]
        params.extend(
            int(source["sparse_root_hex"][k], 16) for k in ("product", "seroussi")
        )
        input_rows = [
            (3 if i < len(rows) else 6, a, 0, 0, *[p[a] for p in profiles])
            for i, (a, *_) in enumerate(all_rows)
        ]
        if not args.cofactor:
            input_rows = [(*v, -1) for v in input_rows]
        for target, k in enumerate(("product", "seroussi"), start=1):
            input_rows.extend((3, a, target, e, -1, -1, -1) for e, a in certificates[k])
        lines = [" ".join(map(str, v)) for v in [params, *input_rows]]
        proc = subprocess.run(
            [args.orders.resolve()],
            input="\n".join(lines) + "\n",
            text=True,
            check=True,
            capture_output=True,
            env=dict(os.environ, OMP_NUM_THREADS=str(args.jobs)),
        )
        output = [list(map(int, l.split())) for l in proc.stdout.splitlines()]
        require(
            [r[:4] for r in output] == [list(r[:4]) for r in input_rows],
            "incomplete native replay",
        )
        bad = [r for r in output if r[-1]]
        require(not bad, "a reported norm fails a known-prime test")
        print(
            f"All {len(output)} norms passed the four prime tests and every supplied individual logarithm."
        )
        if args.cofactor:
            for k in ("product", "seroussi"):
                pairs = certificates[k]
                offsets = [0] + [
                    profiles[-1][a] * pow(10 * e, -1, COFACTOR) % COFACTOR
                    for e, a in pairs
                ]
                require(
                    all(
                        gcd(x - y, COFACTOR) == 1
                        for i, x in enumerate(offsets)
                        for y in offsets[i + 1 :]
                    ),
                    "offset collision modulo a prime divisor",
                )
                print(
                    k, "pairwise unit offset differences including zero:", len(offsets)
                )
    return profiles, all_rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cofactor", type=Path)
    parser.add_argument(
        "--orders",
        type=Path,
        help="compiled check_1229_height_two_trace_line_orders.cpp",
    )
    parser.add_argument("--jobs", type=int, default=2)
    check(parser.parse_args())
