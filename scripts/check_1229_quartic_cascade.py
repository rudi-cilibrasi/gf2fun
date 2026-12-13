"""Minimum quartic support with free cubic logs and sibling equations.

Supply the --export-terms files from check_1229_seroussi_eleven_trace_lines.py
and check_1229_seroussi_fifteen_fibre_transfers.py respectively.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

import numpy as np

from check_degree_1229 import COFACTOR

Q = 1024
HASH = {
    11: "f343952b8e930bd2e33da3411cdf0c48ce8519a8c45d097c7f9a240d61488b13",
    15: "512d926eca9377e6dd94f23568163415c654e29ad1517798aee0f4d87678b6bd",
}


def sibling(v):
    a, b, c = ((v >> j) % Q for j in (30, 20, 10))
    return v ^ (a << 20) ^ (a << 10) ^ (1 ^ a ^ b ^ c)


def pair_cost(paths, weights, masks):
    edges = set().union(*paths)
    terminals = set()
    for i, path in enumerate(paths):
        if path[0] not in paths[1-i][1:]:
            terminals.add(frozenset(path))
        for j, v in enumerate(path):
            if masks[i] >> j & 1 and sibling(v) not in edges:
                terminals.add(frozenset(path[j+1:]+[sibling(v)]))
    depth = max(map(len, paths))
    colors = [tuple(sum(e*Q**(depth-len(p)) for p, e in zip(paths, column)
                        if p[0] in t) % COFACTOR for column in zip(*weights))
              for t in terminals]
    assert len(terminals) >= 2
    assert all(gcd(*(x-y for x, y in zip(a, b)), COFACTOR) == 1 for a, b in combinations(set(colors), 2))
    if len(set(colors)) == 1:
        return 0
    if len(set(colors)) == 2:
        for v in set().union(*terminals):
            if len(set(zip(colors, (v in t for t in terminals)))) == 2:
                return 1
    return 2


def census(exe, branch, source):
    rows = np.loadtxt(source, dtype="<i8")
    assert sha256(rows).hexdigest() == HASH[branch]
    terms = rows[rows[:, 0] >> 40 == 1]
    del rows
    assert np.all(np.diff(terms[:, 0]) > 0)
    assert all(gcd(int(e), COFACTOR) == 1 for e in np.unique(terms[:, 1]))

    codes, masks = query(exe, terms[:, 0]).T
    failed = np.flatnonzero(masks)
    rounds = np.bincount(codes[masks == 0]).tolist()
    assert (len(terms), rounds[0], len(failed)) == {
        11: (9707916, 4858551, 2347590), 15: (788410, 393679, 191463)
    }[branch]
    print(branch, len(terms), rounds, len(failed), flush=True)
    tags = np.zeros((len(failed), 2), dtype=np.int64)
    tags[:, int(branch == 15)] = terms[failed, 1]
    return np.column_stack((terms[failed, 0], tags, codes[failed], masks[failed]))


def query(exe, values, *args):
    cmd = exe if isinstance(exe, list) else [exe]
    buf = check_output([*cmd, *args], input=np.asarray(values, dtype="<i8").tobytes())
    return np.frombuffer(buf, dtype="<i8").reshape(len(values), 2)


def support(exe, terms):
    codes, masks = terms[:, 3:].T
    roots = codes % (1 << 44)
    _, counts = np.unique(roots, return_counts=True)
    assert counts.max() == 2
    single = int((counts == 1).sum())
    order = roots.argsort()
    pairs = np.flatnonzero(np.diff(roots[order]) == 0)
    indices = order[np.column_stack((pairs, pairs+1)).ravel()]
    paths = [[int(terms[i, 0])] for i in indices]
    for j in range(int((codes[indices] >> 44).max())):
        active = np.flatnonzero((codes[indices] >> 44) > j)
        for i, (parent, down) in zip(active, query(exe, [paths[k][-1] for k in active], "info")):
            assert down == 100
            paths[i].append(int(parent))
    for i, path in zip(indices, paths):
        assert path.pop() == codes[i] % (1 << 44)
    costs = Counter(pair_cost(paths[j:j+2], [tuple(map(int, terms[i, 1:3])) for i in indices[j:j+2]],
                              [int(masks[i]) for i in indices[j:j+2]])
                    for j in range(0, len(indices), 2))
    minimum = single + sum(k*v for k, v in costs.items())
    print(single, costs, minimum, flush=True)
    return single, dict(costs), minimum


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--eleven", required=True)
    parser.add_argument("--fifteen", required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"cascade"
        run(["g++", "-std=c++17", "-O3", "-fopenmp", Path(__file__).with_suffix(".cpp"),
             "-o", exe], check=True)
        right = census(exe, 15, args.fifteen)
        left = census(exe, 11, args.eleven)
        assert support(exe, left) == (2347268, {2: 107, 1: 51, 0: 3}, 2347533)
        assert support(exe, right) == (191461, {2: 1}, 191463)
        assert support(exe, np.vstack((left, right))) == (2538639, {2: 131, 1: 73, 0: 3}, 2538974)


if __name__ == "__main__":
    main()
