"""Additional separation for the high frequencies in the rank-198 test."""
import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

from check_1229_frequency_blocks import (
    C, N, OLD, NEW, build, check_products, evaluate, key,
    representatives, split, store,
)
from check_degree_1229 import GROUP
from check_factor_base import DATA

FILE = DATA / "degree-1229-tail-blocks.json"
TAIL = 10


def same(x, y):
    """Compare signed cyclic orbits modulo 2^N-1 directly."""
    s = format(x % GROUP, f"0{N}b")
    return any(format(z % GROUP, f"0{N}b") in s+s for z in (y, -y))


def extra():
    entries = {}

    def insert(x):
        k = key(x)
        assert k and same(x, entries.setdefault(k, x))

    for a in range(161, 1024, 2):
        insert(a)
        for i in range(N):
            insert((a << i)+1)
            insert((a << i)-1)
    print("Tail keys", len(entries), flush=True)
    common = set()

    def check(x):
        k = key(x)
        if k in entries:
            assert same(x, entries[k])
            common.add(k)

    for x in representatives(3):
        check(x)
    for a in range(1, 160, 2):
        for b in range(1, 160, 2):
            for i in range(N//2+1):
                check((a << i)+b)
                check((a << i)-b)
    assert len(entries) == 1050196 and len(common) == 20542
    print("Common and new keys", len(common), len(entries)-len(common), flush=True)
    return sorted(entries.keys()-common)


def neighbors(i):
    start = OLD+NEW
    j = i-start
    return [*range(start), *(start+(j+k) % TAIL for k in range(1, 5+(j < 5)))]


def compute(workers):
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        split(directory)
        x = extra()
        for i in range(TAIL):
            store(directory/f"roots{OLD+NEW+i}", x[i::TAIL])
        with ProcessPoolExecutor(workers) as pool:
            list(pool.map(partial(build, directory=directory), range(OLD+NEW+TAIL)))
            return list(pool.map(partial(evaluate, directory=directory, adjacent=neighbors),
                                 range(OLD+NEW, OLD+NEW+TAIL)))


def small():
    n = OLD+NEW
    edges = [(min(i, j), max(i, j)) for i in range(n, n+TAIL) for j in neighbors(i)]
    assert len(edges) == len(set(edges)) == n*TAIL+TAIL*(TAIL-1)//2
    assert same(31, -31 << 802) and not same(7, 5)


def check_tail():
    check_products()
    small()
    values = json.loads(FILE.read_text())
    assert isinstance(values, list) and len(values) == TAIL
    assert all(type(v) is int and 0 < v < int(C) and gcd(v, int(C)) == 1
               for v in values)
    print("All ten remaining products are units")
    return values


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay", action="store_true")
    mode.add_argument("--output", type=Path, help="compute and save the ten residues")
    mode.add_argument("--keys-only", action="store_true", help="check signed rotations and overlaps only")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    small()
    if args.keys_only:
        extra()
        raise SystemExit(0)
    if not args.output:
        archive = check_tail()
    if args.replay or args.output:
        results = compute(args.workers)
        assert len(results) == TAIL and all(gcd(x, int(C)) == 1 for x in results)
        if args.replay:
            assert results == archive
            print("All ten recomputed products match")
        else:
            args.output.write_text(json.dumps(results, indent=2)+"\n")
