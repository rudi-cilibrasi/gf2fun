"""Check the 69 modular products needed for the 198 vs 199 test.

Use --replay to recompute or --output products.json to save a fresh run.
About 2.1 GB of temporary files are used. The old-old pairs have separate certificates
in check_1229_balanced_199 and its predecessors.
"""
import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

import gmpy2
from flint import fmpz, fmpz_mod_poly_ctx

from check_1229_collision_ranks import root_product_polynomial
from check_1229_cubic_failure import modular_product
from check_1229_sparse_exponents import representatives
from check_degree_1229 import COFACTOR, N
from check_factor_base import DATA

FILE = DATA / "degree-1229-frequency-blocks.json"

C = fmpz(COFACTOR)
MOD = gmpy2.mpz(COFACTOR)
RING = fmpz_mod_poly_ctx(C)
OLD = 26
NEW = 69
WIDTH = (COFACTOR.bit_length()+7)//8


def key(x):
    return int(gmpy2.powmod(x, 2*N, MOD))


def quadratic(frequencies):
    return {key((a << i)+s*b) for a in frequencies for b in frequencies
            for i in range(N//2+1) for s in (1, -1)}


def store(path, numbers):
    with path.open("wb") as f:
        for x in numbers:
            f.write(int(x).to_bytes(WIDTH, "little"))


def load(path):
    data = path.read_bytes()
    assert len(data) % WIDTH == 0
    return [fmpz(int.from_bytes(data[i:i+WIDTH], "little"))
            for i in range(0, len(data), WIDTH)]


def split(directory):
    old = quadratic(range(1, 68, 2))
    assert len(old) == 1405459
    old.update(map(key, representatives(3)))
    assert len(old) == 2380719
    points = sorted(old)
    for i in range(OLD):
        store(directory/f"roots{i}", points[i::OLD])
    del points
    new = quadratic(range(1, 160, 2))
    assert len(new) == 7764561
    new.difference_update(old)
    del old
    assert len(new) == 6354270
    points = sorted(new)
    for i in range(NEW):
        store(directory/f"roots{i+OLD}", points[i::NEW])


def build(i, *, directory):
    roots = load(directory/f"roots{i}")
    store(directory/f"poly{i}", root_product_polynomial(roots, C))


def neighbors(i):
    # Each new block covers all old ones and half a cycle of new ones.
    return [*range(OLD), *(OLD+(i-OLD+k) % NEW for k in range(1, NEW//2+1))]


def reduce_product(h, f, inv, n):
    """Remainder for deg h <= 2n, with reversed monic inverse precomputed."""
    assert h.degree() <= 2*n
    quotient = h.reverse(2*n).mul_low(inv, n+1).reverse(n)
    return h.truncate(n)-quotient.mul_low(f, n)


def evaluate(i, *, directory, adjacent=neighbors):
    roots = load(directory/f"roots{i}")
    f = RING(load(directory/f"poly{i}"))
    n = len(roots)
    assert f.degree() == n
    inv = f.reverse().inverse_series_trunc(n+1)
    rem = f.derivative()
    for j in adjacent(i):
        g = RING(load(directory/f"poly{j}"))
        assert g.degree() <= n+1
        rem = reduce_product(rem*g, f, inv, n)
    value = int(modular_product(rem.multipoint_evaluate(roots), C))
    print("Block", i, "gcd", gcd(value, COFACTOR), flush=True)
    return value


def small():
    edges = [(min(i, j), max(i, j)) for i in range(OLD, OLD+NEW) for j in neighbors(i)]
    assert len(edges) == len(set(edges)) == OLD*NEW+NEW*(NEW-1)//2
    for n in range(1, 14):
        f = RING([j*j+7 for j in range(n)]+[1])
        inv = f.reverse().inverse_series_trunc(n+1)
        for k in range(2*n+2):
            h = RING([3*j**3-5 for j in range(k)])
            assert reduce_product(h, f, inv, n) == h % f


def compute(workers):
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        split(directory)
        with ProcessPoolExecutor(workers) as pool:
            list(pool.map(partial(build, directory=directory), range(OLD+NEW)))
            return list(pool.map(partial(evaluate, directory=directory), range(OLD, OLD+NEW)))


def check_products():
    small()
    values = json.loads(FILE.read_text())
    assert len(values) == NEW
    assert all(type(v) is int and 0 < v < COFACTOR and gcd(v, COFACTOR) == 1
               for v in values)
    print("All 69 frequency products are units")
    return values


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if args.replay or not args.output:
        archive = check_products()
    if args.replay or args.output:
        small()
        results = compute(args.workers)
        assert len(results) == NEW and all(gcd(x, COFACTOR) == 1 for x in results)
        if args.replay:
            assert results == archive
            print("All 69 recomputed products match")
        if args.output:
            args.output.write_text(json.dumps(results, indent=2)+"\n")
