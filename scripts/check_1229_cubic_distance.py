"""Distance of the cubic equations after deleting both signed target sets.

Run with --eleven and --fifteen as for check_1229_cubic_recovery.py.
--counts uses the archived plane statistics and recomputes the triple bound.
The full run needs Python with NumPy, python-flint and SymPy, and C++17/OpenMP.
"""
import argparse
import gzip
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

import numpy as np

import check_1229_cubic_dominance as dominance
import check_1229_cubic_planes as planes
import check_1229_cubic_secants as secants
from check_1229_cubic_recovery import partition, translate, CubicPullbacks

HERE = Path(__file__).resolve().parent
STATS = HERE.parent/"data"/"degree-1229-cubic-distance.txt.gz"
Q = 1024
ANCHORS = 32


def plane_ids(masks, field):
    a = ((masks >> 20) % Q) ^ 713 ^ 879
    b = ((masks >> 10) % Q) ^ 246 ^ field.mul[a, 713 ^ 879]
    c = (masks % Q) ^ field.mul[a, 246]
    return np.where(b == 0, Q, field.mul[c, field.inv[b]])


def link_bounds(good):
    field = CubicPullbacks()
    good = np.sort(good)
    blocks = []
    # A good target P with image Y and a second good target S(Y).
    for child in np.array_split(good, 64):
        y = field.image(child)
        sibling = translate(y, 3)
        i = np.searchsorted(good, sibling)
        keep = good[np.minimum(i, len(good)-1)] == sibling
        blocks.append(np.column_stack([plane_ids(m[keep], field)
                                       for m in (y, sibling, child)]))
    triples = np.vstack(blocks).astype(np.int64)
    assert len(triples) == 488758
    oriented = np.vstack([triples[:, p] for p in permutations(range(3))])
    oriented = oriented[oriented[:, 0].argsort()]
    groups = np.split(oriented, np.searchsorted(oriented[:, 0], np.arange(1, Q+1)))
    caps = []
    for g in groups:
        # Each orientation (i,j,k) adds one to entry (j,k) of link i.
        # Integer accumulation, with a row sum check before computing powers.
        def apply(x):
            y = np.zeros_like(x)
            np.add.at(y, g[:, 1], x[g[:, 2]])
            return y
        w = np.ones(Q+1, dtype=np.int64)
        assert apply(w).max() <= 14
        assert 100*15**11 < 2**63
        for _ in range(10):
            w += apply(w)
        caps.append(int(((100*apply(w)+w-1)//w).max()))
    totals = np.cumsum(sorted(caps, reverse=True))
    assert (totals[11], totals[12], totals[17]) == (6805, 7308, 9799)
    return totals


def check_counts(remainder, blocks, saved):
    with TemporaryDirectory() as tmp:
        rest = Path(tmp)/"rest"
        remainder.astype("<u4").tofile(rest)
        exe = Path(tmp)/"count"
        def build(source):
            run(["g++", "-O3", "-march=native", "-std=c++17", "-fopenmp",
                 HERE/source, "-o", exe], check=True)
        build("check_1229_cubic_planes.cpp")
        two = check_output([exe, "--avoid"], input="".join(planes.generate(blocks)).encode())
        assert saved.startswith(two+b"\n"), "two-cycle census mismatch"
        build("check_1229_cubic_distance.cpp")
        raw = check_output([exe, rest, str(ANCHORS)],
                           input="".join(secants.generate(ANCHORS)).encode())
        assert two+b"\n"+raw == saved, "secant census mismatch"


def prove(data, totals):
    two, raw = data.split(b"\n\n")
    assert sha256(two+b"\n").hexdigest() == "f241e0684658859336ad7e6835106d8a6fb3899c2c690248ac4799a5708f9544"
    assert sha256(raw).hexdigest() == "6ed0f2df8a14c050791afe730c1918c29585c1504d4c96ffa22e82dc1f7a4278"
    minima = sorted(int(row.split()[3]) for row in two.splitlines())
    rows = np.array([list(map(int, row.split())) for row in raw.splitlines()])
    old = gzip.decompress(secants.RECORD.read_bytes())
    earlier = np.array([list(map(int, row.split())) for row in old.splitlines()[:len(rows)]])
    assert np.array_equal(rows[:, :3], earlier)
    stats = rows.reshape(ANCHORS, Q-1, 9)
    assert np.all(stats[:, :, 3].sum(axis=1) == 632837)
    assert np.all(stats[:, :, 6].sum(axis=1) == secants.CUBICS-632837)
    outside, private = (int(stats[:, :, j].min(axis=1).sum()) for j in (7, 5))
    assert (outside, private, minima[0]) == (1948, 2226, 162)
    distance = 2*(outside+minima[0]-ANCHORS)
    print("Line degrees, distance", outside, private, minima[0], distance)
    assert sum(minima[:13]) == 2164
    bounds, peeling = [], []
    for k in range(1, len(minima)+1):
        support = max(distance, 2*sum(minima[:k]))
        triples = k*int(totals[k-1])//600
        bounds.append(max((support+2)//3, (support-triples+1)//2))
        missing = max(distance//2+1, k+sum(minima[:k]))
        peeling.append(max((missing+2)//3, (missing-triples+1)//2))
    assert min(bounds) == 2010 and min(peeling) == 972
    assert 2*3*346 < distance//2
    print("Outside distance at least", min(bounds))
    # Selection after excluding the two lists and any 2,009 further coordinates.
    from check_degree_1229 import COFACTOR
    cost = dominance.bounds()
    assert 306915609028624514345**1000 > 2**68056
    assert cost//68056 == 18556726
    bits = (cost+999)//1000
    assert bits == 1262896559 and COFACTOR.bit_length() == 943
    assert bits+2525436*943 == 3644382707


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--eleven", type=Path, required=True)
    parser.add_argument("--fifteen", type=Path, required=True)
    parser.add_argument("--counts", action="store_true")
    args = parser.parse_args()
    joint, done, blocks = partition(args.eleven, args.fifteen)
    totals = link_bounds(joint[done])
    saved = gzip.decompress(STATS.read_bytes())
    prove(saved, totals)
    if not args.counts:
        check_counts(joint[~done], blocks, saved)


if __name__ == "__main__":
    main()
