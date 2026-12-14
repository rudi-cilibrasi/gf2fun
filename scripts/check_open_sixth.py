"""Verify the five short exterior tests for the open degrees just above 1229."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from math import gcd, prod

from flint import fmpz, fmpz_poly as Poly
import gmpy2

import check_1229_balanced_200 as base
from check_1229_balanced_199 import error
from check_1229_collision_ranks import derivative_product
from check_1229_transfer import carry_moments
from check_open_degrees import DATA as OPEN, check as check_candidate

FILE = OPEN.with_name("open-sixth.json")
FREQ = tuple(range(1, 16, 2))
MON = [u for u in product(range(5), repeat=3) if sum(u) <= 4]
HIGH = [u for u in MON if sum(u) <= 2]
LOW = [u for u in MON if sum(u) <= 1]
ZERO = (0, 0, 0)
MATRIX = ((88672, -10856, -10856), (-10856, 6596, 1498), (-10856, 1498, 6596))
B, R = 2**17, 2**21


def regions():
    yield -1, F(0), 0, False
    for j, d, t in [(0, 1, F(1, 3)), (1, -1, F(6043, 1200)), (2, -1, F(6043, 1200))]:
        for s in (-1, 1):
            yield j, t, d*s, s == 1


def target(poly, cost, region, scale, low):
    j, t, sign, active = region
    out = Counter({k: -x for k, x in zip(MON, poly, strict=True)})
    if j < 0:
        out[ZERO] += scale
        return out
    terms = [(tuple(int(i == j) for i in range(3)), 1), (ZERO, -t)]
    for a, x in terms:
        for b, y in base.expand(low, LOW).items():
            out[base.add(a, b)] -= sign*x*y
        if active:
            for b, y in terms:
                out[base.add(a, b)] += cost[int(j > 0)]*x*y
    return out


def verify(cert):
    scale, poly, cost, rows = cert
    assert scale > 0 and len(cost) == 2 and min(cost) > 0
    for reg, (high, low) in zip(regions(), rows, strict=True):
        base.definite(high)
        if reg[0] >= 0:
            base.definite(low)
        assert base.expand(high, HIGH) == target(poly, cost, reg, scale, low)
    for i in range(3):
        m = [[x*scale for x in row] for row in MATRIX]
        m[i][i] -= cost[int(i > 0)]*100000
        base.definite(m)
    u, t, _ = MATRIX[0]
    _, v, w = MATRIX[1]
    b = F(t, u)
    weights = (u, F(v+w, 2)-t*b, F(v-w, 2))
    assert min(weights) > 0
    vec = base.vector()
    inputs = [(15, tuple(Poly([vec[k][i][j] if k % 2 else 0 for k in range(-15, 16)])
                         for j in (0, 1))) for i in (1, 2, 3)]
    for row in json.loads(OPEN.read_text()):
        n = row["degree"]
        k = (n+1)//6-2
        assert F(n, 3)-2*k-1 <= F(10, 3) and F(2*k+2)-F(n*11, 48) >= F(6043, 48)
        floor = 1+2*n*2**32
        bounds = [error(d, vec, FREQ, n=n, cutoffs=(B, R, floor), variation_bound=1000)
                  for d in [(1, b, b), (0, 1, 1), (0, 1, -1)]]
        penalty = sum(q*z for q, z in zip(weights, bounds))/100000
        values = carry_moments(inputs, MON, n)
        expectation = sum(x*values[a] for a, x in zip(MON, poly, strict=True))/scale
        print(n, k, float(expectation), float(penalty), float(expectation-penalty))
        assert expectation-penalty > F(967, 100000)
        yerror = error((1, 0, 0), vec, FREQ, n=n, cutoffs=(B, R, floor), variation_bound=1000)
        # W < 260 forces either y >= 10 or error above five.
        assert F(n-3*259, 30) >= 15
        loss = values[4, 0, 0]/10**4+yerror/25
        print("Loss from short words", float(loss))
        assert loss < F(126, 100000)
        count = (F(84, 10000)*floor-1)/2
        assert count > 44*10**9 and count*(n-6*k) > 38*10**7*n


def keys(n, c):
    """Check matches directly as signed binary rotations."""
    m = (1 << n)-1
    seen = {}
    mod = gmpy2.mpz(c)
    for a in FREQ:
        for b in FREQ:
            for i in range(n//2+1):
                for x in ((a << i)+b, (a << i)-b):
                    k = int(gmpy2.powmod(x, 2*n, mod))
                    prev = seen.setdefault(k, x)
                    if prev != x:
                        s = format(x % m, f"0{n}b")
                        assert any(format(t % m, f"0{n}b") in s+s for t in (prev, -prev))
    assert seen[0] == 0
    return sorted(seen)


def check_products(row, archive, replay):
    n, c = row["degree"], row["cofactor"]
    assert row["log_block"] == 16
    entries = keys(n, c)
    for (size, residue), expected in zip(archive, [B//2, len(entries)], strict=True):
        assert size == expected and 0 < residue < c and gcd(residue, c) == 1
        if replay:
            points = (entries if size == len(entries) else
                      [int(gmpy2.powmod(a, 2*n, gmpy2.mpz(c))) for a in range(1, B, 2)])
            assert derivative_product(list(map(fmpz, points)), fmpz(c)) == residue
    print(n, len(entries), "quadratic keys, both residues are units", flush=True)


def known(row):
    n = row["degree"]
    k = (n+1)//6-2
    for p in row["known_prime_factors"]:
        if p == 23:
            assert n == 1243
            continue
        for j in range(1, min(p, 81)):
            r = j
            digits = []
            for _ in range(n):
                digits.append(int(p < 6*r < 2*p)-int(4*p < 6*r < 5*p))
                r = 2*r % p
            sign = 1 if sum(digits) >= 0 else -1
            for i in range(n):
                if digits.count(sign) <= k:
                    break
                if digits[i] == -sign and digits[(i+2) % n] == sign and not digits[(i+1) % n]:
                    digits[i] = 0
                    digits[(i+1) % n] = digits[(i+2) % n] = -sign
            if max(digits.count(1), digits.count(-1)) <= k:
                m = (1 << n)-1
                assert sum(x << ((n-2-i) % n) for i, x in enumerate(digits)) % m == j*(m//p)
                break
        else:
            raise AssertionError((n, p))


def other_orders():
    from check_exterior_fourth import blocks, paths, score
    for d, p, j, target in [(29, 233, 7, [5, 9, 13]), (37, 223, 1, [6, 12, 17]),
                            (73, 439, 1, [12])]:
        assert list(blocks(paths(d, p, j), len(target))) == target
        assert 6*target[-1] <= d*len(target)
        assert all(r <= (i*d+3)//6 for i, r in enumerate(target, 1))
    table = json.loads(OPEN.with_name("mersenne-1230-1280-factors.json").read_text())
    other = {row["degree"] for row in json.loads(OPEN.read_text())}
    count = 0
    for d in range(1231, 1281, 2):
        if d in other:
            continue
        factors = table[str(d)]
        assert prod(factors) == (1 << d)-1
        for p in set(factors):
            assert fmpz(p).is_prime()
            if any(d % i == 0 and pow(2, i, p) == 1 for i in range(1, d, 2)):
                continue
            limit = d//3+int(p == 2*d+1 and d % 6 == 5)
            assert any(score(d, p, j) <= limit for j in range(1, min(p, 50)))
            count += 1
    print(count, "full-order prime divisors in the other twenty degrees")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="repeat the ten derivative products")
    args = parser.parse_args()
    rows = json.loads(OPEN.read_text())
    assert [r["degree"] for r in rows] == [1231, 1237, 1243, 1249, 1259]
    gram, products = json.loads(FILE.read_text())
    verify(gram)
    for row, archive in zip(rows, products, strict=True):
        known(row)
        check_products(row, archive, args.replay)
        check_candidate(row)
    other_orders()
