"""Verify the projected logarithms of the (221,442,504) elliptic generator.

--short-relations compares signed powers against both fully logged catalogues.
The optional search uses about 260 MiB for the bounded exponent classes.
"""

import argparse
import gzip
import hashlib
import json
from math import gcd, prod

from check_1229_complete_factor_base_logs import component
from check_1229_quaternary_anchor_bridge import ARCHIVE, CERTIFICATE, HEADER
from check_1229_three_prime_logarithms import check_collision, require
from check_degree_1229 import GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import coordinate


M = prod(PRIMES[:3])
Q = 2**N + 1


def translate_components(f, genus, points):
    """Check [Q/3]P and the x(P+D) identity, for D=(0,0) and T=r^v."""
    results = {}
    D = (polynomial(0), polynomial(0))

    def add(p, q):
        if p is None:
            return q
        if q is None:
            return p
        x, y = p
        u, v = q
        if x == u:
            if y != v:
                return None
            return (x.pow_mod(4, f), 1 + y.pow_mod(4, f))
        slope = (y + v) * (x + u).xgcd(f)[1] % f
        z = (slope * slope + x + u) % f
        return z, (slope * (x + z) + y + 1) % f

    def component3(p):
        q = None
        for bit in bin(Q // 3)[2:]:
            q = add(q, q)
            if bit == "1":
                q = add(q, p)
        return q

    for case in genus["census"]["1"]["irreducibles"]:
        ((shape, u, v, taps),) = case["models"]
        if shape != [2, 0, 1]:
            continue
        ident = case["taps"][0]
        row = points[ident]
        r = polynomial(int(row["root_hex"], 16))
        T = r.pow_mod(v, f)
        x = (1 + T).xgcd(f)[1] % f
        power = r.pow_mod(u % GROUP, f)
        y = power * x * x % f
        p = x, y
        require(
            modulus(N, tuple(taps)).compose_mod(r, f) == 0
            and gcd(u, GROUP) == 1
            and (y * y + y + x * x * x) % f == 0,
            "wrong sparse root or point",
        )
        third = component3(p)
        translated = add(p, D)
        require(
            translated[0] == power
            and translated[1] * (y + 1) % f == 1
            and add(third, add(D, D)) is not None
            and Q // 3 % 3 == 2,
            "incorrect order-three translate",
        )
        require(
            third == (None if row["index"] == 3 else (D[0], polynomial(1))),
            "wrong oriented primary component",
        )
        opposite = add(p, (D[0], polynomial(1)))
        require(opposite[0] * translated[0] * x % f == 1, "incorrect opposite abscissa")
        results[ident] = p, translated
    require(set(results) == {178, 201, 221}, "incorrect pure-power subfamily")
    require((1 - Q // 3)**2 % Q == 1, "incorrect involution on Q-torsion")
    return results[221]


def short_relations(rlog, xlog):
    p = PRIMES[2]
    tags = {}
    for a in range(1025):
        for b in range(-1024 if a else 1, 1025):
            if a % 2 == b % 2 == 0:
                continue
            tag = pow((a * rlog + b * xlog) % p, 2 * N, p)
            require(
                tag and tag not in tags,
                "bounded logarithms meet a zero or repeated class",
            )
            tags[tag] = (a, b)
    require(len(tags) == 1573888, "incorrect bounded target count")
    binary = component(DATA / "degree-1229-q1024-small-logs.bin.gz", b"G2S1", 13, M)
    raw = gzip.decompress(ARCHIVE.read_bytes())
    digest = json.loads(CERTIFICATE.read_text())["norms"]["sha256_uncompressed"]
    require(
        hashlib.sha256(raw).hexdigest() == digest
        and HEADER.unpack_from(raw) == (b"G4B1", 245974, 11, 13)
        and len(raw) == HEADER.size + 245974 * 24,
        "invalid quaternary exponent archive",
    )
    quartic = {
        int.from_bytes(raw[i : i + 11], "little"): int.from_bytes(
            raw[i + 11 : i + 24], "little"
        )
        for i in range(HEADER.size, len(raw), 24)
    }
    require(len(quartic) == 245974, "duplicate quartic norm")
    shifts = {s * pow(2, j, p) % p: (s, j) for s in (1, -1) for j in range(N)}
    require(len(shifts) == 2 * N, "incorrect signed Frobenius subgroup")
    multipliers = [(c, pow(c, 2 * N, p)) for c in range(1, 64, 2)]

    def search(references):
        matches = set()
        for label, e in references.items():
            reference = pow(e, 2 * N, p)
            for c, h in multipliers:
                pair = tags.get(reference * h % p)
                if pair is None:
                    continue
                a, b = pair
                v = a * rlog + b * xlog
                sign, j = shifts[v * pow(c * e, -1, p) % p]
                if (v - sign * (1 << j) * c * e) % M == 0:
                    matches.add((label, a, b, c, j, sign))
        return matches

    planted = (3 * rlog - 5 * xlog) * pow(-13 * (1 << 247), -1, M) % M
    require(
        search({1: planted}) == {(1, 3, -5, 13, 247, -1), (1, 9, -15, 39, 247, -1)},
        "incorrect planted shift or scaling",
    )
    for name, table in [("binary", binary), ("quaternary", quartic)]:
        matches = search(table)
        require(not matches, f"full-field candidates in {name} catalogue: {matches}")
    print(
        "Both planted relations were recovered. The 52,488 binary and 245,974 quaternary reference values give no match."
    )


def extension_logs(f, g, r, pair, log_r, log_trace, receipt):
    # In H[w], w^2=w+1; w conjugates to w+1 as [H:F_2] is odd.
    one = (polynomial(1), polynomial(0))

    def multiply(u, v):
        a, b = u
        c, d = v
        ac = a * c % f
        bd = b * d % f
        return ac + bd, ((a + b) * (c + d) + ac) % f

    def power(v, k):
        result = one
        for bit in bin(k)[2:]:
            a, b = result
            s = b * b % f
            result = (a * a % f + s, s)
            if bit == "1":
                result = multiply(result, v)
        return result

    t = g.pow_mod(21, f)
    a = (t * t % f).xgcd(f)[1] % f + 1
    term = a
    b = polynomial(0)
    for _ in range((N + 1) // 2):
        b += term
        term = term.pow_mod(4, f)
    require((b * b + b) % f == a, "incorrect half-trace")
    z0 = t * b % f, t
    require(
        (z0[0] * z0[0] + z0[0] * z0[1] + z0[1] * z0[1]) % f == 1,
        "invalid reference circle norm",
    )
    factors = json.loads((DATA / "degree-2458-projective-orders.json").read_text())[
        "relative_primes"
    ]
    for value in (z0, pair):
        require(
            power(value, Q) == one
            and all(power(value, Q // p) != one for p in factors),
            "circle generator has short order",
        )
    small = 3 * 2459
    residue = receipt["circle_log_mod_7377"]
    require(
        0 <= residue < small
        and gcd(residue, small) == 1
        and power(power(z0, Q // small), residue) == power(pair, Q // small),
        "wrong fixed circle logarithm",
    )
    g0 = multiply((g, one[1]), z0)
    gz = multiply((g, one[1]), pair)
    lift = multiply((r.pow_mod(1 << (N - 1), f), one[1]), pair)
    plus = (pair[0] + 1, pair[1])
    items = [
        ("sqrt(r)*z to g*z", lift, gz, Q, log_r, 2),
        ("1+z to g*z", plus, gz, Q, log_trace, 1),
        ("g*z to g*z0", gz, g0, small, 2, 2 * residue),
        ("sqrt(r)*z to g*z0", lift, g0, small, log_r, 2 * residue),
        ("1+z to g*z0", plus, g0, small, log_trace, residue),
    ]
    require(
        set(receipt["extension"]) == {k for k, *_ in items}, "wrong extension entries"
    )
    for name, value, base, m, k1, k2 in items:
        exponent = int(receipt["extension"][name])
        require(
            0 <= exponent < M * m
            and (2 * exponent - k1) % M == 0
            and (2 * exponent - k2) % m == 0,
            "incorrect extension CRT value",
        )
        factor = GROUP * Q // (M * m)
        require(
            power(value, factor) == power(power(base, factor), exponent),
            "incorrect quadratic-field exponent",
        )
    print(
        f"The pairing has circle logarithm {residue} modulo {small} to the root of trace g^21."
    )
    print(
        "Verified five quadratic-field logarithms by direct powering, including both residues modulo (2^1229+1)M."
    )


def check(short):
    cert = json.loads(
        (DATA / "degree-1229-elliptic-generator-logarithms.json").read_text()
    )
    genus = json.loads((DATA / "degree-1229-quadratic-mixed-genera.json").read_text())
    points = {
        r["canonical_taps"][0]: r
        for r in json.loads(
            (DATA / "degree-1229-quadratic-elliptic-orders.json").read_text()
        )["rows"]
    }
    (field,) = [
        r
        for r in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
        if r["q"] == 1024
    ]
    f = polynomial(int(field["modulus_hex"], 16))
    g = polynomial(2)
    p, translated = translate_components(f, genus, points)
    row = points[221]
    r = polynomial(int(row["root_hex"], 16))
    x, y = p
    rx, ry = translated
    sparse = modulus(N, (221, 442, 504))
    require(
        row["index"] == 1
        and coordinate(sparse).compose_mod(r, f)
        == polynomial(int(field["period_hex"], 16)),
        "bad elliptic generator or Gauss embedding",
    )
    z = tuple(polynomial(int(k, 16)) for k in row["pairing_hex"])
    values = {"r": r, "x": x, "tauR": rx + 1, "pairtrace": z[1]}
    require(set(cert["direct"]) == set(values), "incorrect independent targets")
    base = g.pow_mod(GROUP // M, f)
    require(
        base.pow_mod(M, f) == 1
        and all(base.pow_mod(M // p, f) != 1 for p in PRIMES[:3]),
        "incorrect projected order",
    )
    for name, value in values.items():
        entry = cert["direct"][name]
        e = entry["exponent"]
        require(
            0 <= e < M
            and entry["residues"] == [e % p for p in PRIMES[:3]]
            and value.pow_mod(GROUP // M, f) == base.pow_mod(e, f),
            "wrong direct logarithm",
        )
        check_collision(entry["collision"], e % PRIMES[2], PRIMES[2])
        print(f"log_g({name}) = {e} modulo {M}.")
    lr, lx = [cert["direct"][n]["exponent"] for n in ("r", "x")]
    xpminus = (rx * x % f).xgcd(f)[1] % f
    recipe = {
        "T": (r.pow_mod(504, f), 504 * lr),
        "x+1": (x + 1, lx + 504 * lr),
        "1+r^63": (1 + r.pow_mod(63, f), -lx * pow(8, -1, M)),
        "y": (y, 221 * lr + 2 * lx),
        "y+1": (y + 1, -221 * lr + lx),
        "x(R)": (rx, 221 * lr),
        "y(R)": (ry, 221 * lr - lx),
        "y(R)+1": (ry + 1, 442 * lr + lx),
        "x(P-D)": (xpminus, -221 * lr - lx),
    }
    require(set(recipe) == set(cert["derived"]), "incorrect derived targets")
    for name, (value, k) in recipe.items():
        require(
            cert["derived"][name] == k % M
            and value.pow_mod(GROUP // M, f) == base.pow_mod(k % M, f),
            "wrong derived logarithm",
        )
        values[name] = value
    tests = {
        name: [int(val.pow_mod(GROUP // p, f) != 1) for p in PRIMES]
        + [int(val.pow_mod(KNOWN, f) != 1)]
        for name, val in values.items()
    }
    require(
        tests == cert["tests"] and all(all(row) for row in tests.values()),
        "incorrect component-order test",
    )
    print(
        "Verified nine derived logarithms, all 13 sets of order tests and all three generating translates."
    )
    extension_logs(f, g, r, z, lr, cert["direct"]["pairtrace"]["exponent"], cert)
    if short:
        short_relations(lr, lx)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--short-relations", action="store_true")
    check(parser.parse_args().short_relations)
