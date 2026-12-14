"""Exact section bounds for all pairs of collisions in the cube of a pentanomial."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import gcd, log, log2
from pathlib import Path
import gzip


def relations():
    forms = []
    for i, j in product(range(5), repeat=2):
        v = [0]*5
        v[i] += 1
        v[j] += 2
        forms.append(v)
    counts = Counter()
    for a, b in combinations(forms, 2):
        v = tuple(x-y for x, y in zip(a, b))
        if v.count(0) == 3:
            continue  # would equate two exponents
        counts[max(v, tuple(-x for x in v))] += 1
    assert Counter(counts.values()) == {1: 120, 2: 30}
    return counts


def normalize(points):
    offsets = list(map(min, zip(*points)))
    return tuple(sorted(tuple(a-b for a, b in zip(x, offsets)) for x in points))


def plane(x, y):
    # Row space via primitive signed minors, and two free coordinates
    # in the kernel after fixing a third free coordinate at zero.
    def minor(i, j):
        return x[i]*y[j] - x[j]*y[i]
    minors = tuple(minor(i, j) for i, j in combinations(range(5), 2))
    d = gcd(*minors)
    assert d
    key = tuple(a//d for a in minors)
    key = max(key, tuple(-a for a in key))
    i, j = next((i, j) for i, j in combinations(range(5), 2) if minor(i, j))
    free = [k for k in range(5) if k not in (i, j)]
    cols = []
    for k in free[:2]:
        v = [0]*5
        v[k], v[i], v[j] = minor(i, j), minor(j, k), minor(k, i)
        assert all(sum(a*b for a, b in zip(v, r)) == 0 for r in (x,y))
        cols.append(v)
    return key, normalize(list(zip(*cols)))


def sections(f, p):
    buckets = defaultdict(set)
    for x in f:
        for y in p:
            v = [a+b for a, b in zip(x, y)]
            buckets[tuple(a%2 for a in v)] ^= {tuple(a//2 for a in v)}
    return Counter(normalize(t) for t in buckets.values() if t)


def check(f, bound):
    states = [((0,)*len(f[0]),)]
    rows = []
    for p in states:
        r = sections(f, p)
        states.extend(x for x in r if x not in states)
        rows.append(r)
    weights = {p: len(p) for p in states}
    direct = {states[0][0]}
    for k in range(1, 17):
        prev = weights
        weights = {p: sum(n*weights[q] for q, n in r.items())
                   for p,r in zip(states, rows)}
        if k <= 4:
            new = set()
            for x in f:
                new ^= {tuple(a+2*b for a, b in zip(x, y)) for y in direct}
            direct = new
            assert weights[states[0]] == len(direct)
        if k >= 4 and all(0 < weights[p]*1000 <= bound*prev[p] for p in states):
            return k, len(states)
    raise AssertionError((f,bound,log(weights[states[0]])/k))


def census():
    counts = relations()
    seen = set()
    types = []
    rejected = accepted = 0
    for x, y in combinations(sorted(counts), 2):
        key, f = plane(x, y)
        if len(set(f)) < 5:
            rejected += 1
            continue
        accepted += 1
        if key in seen:
            continue
        for perm in permutations(range(5)):
            seen.add(plane([x[i] for i in perm], [y[i] for i in perm])[0])
        types.append(check(f, 3798))
    report = (accepted, rejected, len(seen), len(types),
              max(k for k, _ in types), max(r for _, r in types))
    assert report == (9735, 1440, 6675, 66, 16, 510)
    print("Pairs, rejected, labelled planes, classes, steps, states:", report)
    for b in (2, 3):
        check([(0,0,0), (1,0,0), (b,0,0), (0,1,0), (0,0,1)], 4480)
    check([(0,0,0), (1,0,0), (0,1,0), (2,1,0), (0,0,1)], 4480)
    cross = normalize([(0,0), (1,0), (-1,0), (0,1), (0,-1)])
    for p, expected in [(((0,0),), {1: 1, 2: 2}),
                        (((0,0), (1,0)), {1: 2, 2: 2})]:
        sizes = Counter()
        for q, n in sections(cross, p).items():
            assert q in (((0,0),), ((0,0), (0,1)), ((0,0), (1,0)))
            sizes[len(q)] += n
        assert sizes == expected


def classify(e):
    sums = Counter(x+2*y for x in e for y in e)
    wt = sum(n % 2 for n in sums.values())
    # The only repeated relation is a three-term progression.
    if len(sums) == 25:
        return 0, wt
    if len(sums) == 24 or (len(sums) == 23 and
                           any(2*y-x in e for x in e for y in e if x != y)):
        return 1, wt
    return 2, wt


def cross_check():
    equations = relations()
    for taps in combinations(range(1, 31), 4):
        e = (0,) + taps
        n = sum(sum(a*b for a, b in zip(r, e)) == 0 for r in equations)
        f = sum(1 << x for x in e)
        cube = 0
        for x in e:
            cube ^= f << (2*x)
        assert classify(e) == (min(n, 2), cube.bit_count())


def candidates(replay):
    if replay:
        from check_degree_1229 import check_known_order
        from check_factor_base import modulus
    hist = Counter()
    path = Path(__file__).resolve().parents[1] / "data/degree-1229-irreducible-supports.csv.gz"
    with gzip.open(path, 'rt') as rows:
        assert next(rows).strip() == "a,b,c,missing_mask"
        for row in rows:
            a, b, c, mask = map(int,row.split(','))
            e = (0, a, b, c, 1229)
            assert 0 < a < b < c < 1229
            rank, wt = classify(e)
            hist[rank, wt, bool(mask)] += 1
            if replay and rank == 2:
                check_known_order(modulus(1229, (a, b, c)))
    assert hist == {(0, 25, False): 312144, (0, 25, True): 11,
                    (1, 21, False): 1735, (1, 23, False): 5646,
                    (2, 17, False): 6, (2, 19, False): 16, (2, 21, False): 25}
    print("Degree 1229 by capped rank, cube weight, missing mask:", sorted(hist.items()))


def exponents():
    for t, expected in [(4.480, 1.859477), (3.798, 2.080801),
                        ((3+17**0.5)/2, 2.201192)]:
        assert round(log(t)/log(t/2), 6) == expected
    d, k = log2(1.5), log2(2.5)
    for v, limit in [(k/4, 0.909), (k*(3*2.056-5)/4, 1), (0, 0.370)]:
        assert v+(d+v)/(1+d) < limit
    assert 1+k/4 < 1.331


if __name__ == "__main__":
    exponents()
    census()
    cross_check()
    parser = ArgumentParser()
    parser.add_argument('--replay', action='store_true',
                        help='repeat the 47 field and known-prime checks using python-flint')
    candidates(parser.parse_args().replay)
