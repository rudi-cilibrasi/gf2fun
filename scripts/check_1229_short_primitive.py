"""Exact character sieve for primitive polynomial values in degree 1229."""
import argparse
import subprocess
import gzip
import json
from fractions import Fraction
from math import gcd, prod

from flint import fmpz

from check_1229_order_358111 import CERT, FLOOR, audit, require
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA, irreducible_counts

WEIGHTS = DATA / "degree-1229-short-primitive.json"
UNIT = 2**80 * 10**14
LARGE = 3 * 10**21


def moment(half, limit, floor):
    require(all(type(x) is int and x >= 0 for x in half), "invalid weight")
    w = half + half[-2::-1]
    # Each odd entry is divided by sqrt(2). Include the factor 2^(-k/2).
    def cross(k):
        return sum(w[i]*w[i+k] << (80-(k+i%2+(i+k)%2)//2)
                   for i in range(len(w)-k))

    h = [0] + [2*cross(k) for k in range(1, len(w))]
    bound = 1227*cross(0) + sum(v*(Fraction(1+2**k, floor)-1) for k, v in enumerate(h))
    require(bound > 0, "bad bound")
    return {d: d*sum(h[d::d]) for d in range(1, limit+1)}, bound


def count(counts, systems):
    weights = {d: min(UNIT, *(a[d] for _, (a, _) in systems)) for d in counts}
    require(min(weights.values()) >= 0, "negative coefficient")
    surplus = sum(counts[d]*weights[d] for d in counts) - sum(n*b for n, (_, b) in systems)
    return -(-surplus // UNIT)


def main():
    with gzip.open(CERT) as f:
        audit(json.load(f)["windows"])
    require(prod(PRIMES)*COFACTOR == GROUP and gcd(prod(PRIMES), COFACTOR) == 1
            and all(fmpz(p).is_prime() for p in PRIMES), "known factorization")
    require(min(*PRIMES[2:], FLOOR) > LARGE and LARGE**14 > COFACTOR, "large primes")
    require(PRIMES[:2] == (36871, 46703)
            and sum(Fraction(1, p) for p in PRIMES[:2]) < Fraction(2, 41200), "small primes")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--counter", help="compiled check_1229_short_counts.cpp for a full recount")
    record = json.loads(WEIGHTS.read_text())
    counter = parser.parse_args().counter
    if counter:
        data = subprocess.check_output([counter], text=True)
        require([list(map(int, line.split())) for line in data.splitlines()] == record["counts"],
                "sparse count mismatch")
    vectors = record["weights"]
    require(list(map(len, record["weights"])) == [79, 28]*3 + [79]*4 + [28], "wrong lengths")
    totals = irreducible_counts(30)
    sparse, medium = {}, {}
    require(len(record["counts"]) == 29, "missing counts")
    for d, (degree, a, b, c) in enumerate(record["counts"], 2):
        require(d == degree and 0 < a <= totals[d] and (a <= b <= totals[d] if d <= 27 else b == 0)
                and c == (totals[d] if d <= 24 else 0), "invalid counts")
        sparse[d] = a
        if d <= 27:
            medium[d] = b

    def primitive(counts, x, y):
        return count(counts, [(15, moment(x, max(counts), LARGE)),
                              (2, moment(y, max(counts), 41200))])

    families = (irreducible_counts(24), {d: n for d, n in medium.items() if d <= 25}, sparse)
    direct = [primitive(data, *vectors[2*i:2*i+2]) for i, data in enumerate(families)]
    require(direct == [24561, 6581, 17286], "primitive count mismatch")
    print("Primitive values:", direct)
    joint = (irreducible_counts(23), {d: n for d, n in sparse.items() if d <= 26}, sparse)
    expected = {23: (39259, 47148858), 26: (6073, 7275454), 30: (463101, 552942594)}
    for data, w in zip(joint, vectors[6:]):
        d = max(data)
        bound = moment(w, d, LARGE)
        counts = [count(data, [(m, bound)]) for m in range(13)]
        products = [(n-(1 in data))*(1229-d-17+m) for m,n in enumerate(counts)]
        require((min(counts), min(products)) == expected[d], "joint count mismatch")
        print(d, "joint:", min(counts), "products:", min(products))

    exception = count(sparse, [(12, moment(vectors[9], 30, LARGE)),
                               (1, moment(vectors[10], 30, 36871))])
    require(exception == 253654 and exception * 1183 == 300072682, "exceptional count")
    print("Exceptional pairs:", exception, exception * (1199-16))

    p, q = PRIMES[:2]
    starts = [i*p % q for i in range(77)]
    # A minimum for a circular interval occurs immediately after a selected point.
    require(min(sum(1 <= (y-x) % q <= q-p+1 for y in starts) for x in starts) == 16
            and 78*p < LARGE, "short run window")


if __name__ == "__main__":
    main()
