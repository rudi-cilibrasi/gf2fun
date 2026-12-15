"""Verify the degree-nine reduction and its sharpness for degree 9 and 18 inputs."""

import json
from collections import Counter, defaultdict
from math import gcd

import numpy as np
from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_isogeny_logs import pullback
from check_degree_1229 import GROUP
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of

Q = 512
S = Q * Q
q = 1024


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def reduction(seeds):
    logs = full_logarithms()
    T = polynomial(2)
    f = polynomial(
        int(
            json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())[
                "modulus_hex"
            ],
            16,
        )
    )
    for m in (11, 97):
        require(T.pow_mod(int(seeds[str(m)], 16), f) == polynomial(m), "seed log")
    h = 1 + 2 * logs[3]
    require(
        polynomial(37) ** 2 + T * polynomial(10) ** 2 == polynomial(0x499), "compact"
    )
    factors = {mask_of(t) for t, e in (T**Q + T).factor()[1]}
    nine = factors - {2, 3, 11, 13}
    require(len(nine) == 56 and all(m.bit_length() == 10 for m in nine), "degree nine")
    parents = {}
    for m in nine:
        v = {mask_of(t) for t, e in polynomial(pullback(m)).factor()[1]}
        if v <= nine:
            require(len(v) == 5, "five children")
            parents[m] = v
    children = set.union(*parents.values())
    require(
        (len(parents), len(children), len(children & parents.keys())) == (6, 30, 3),
        "six fibres",
    )
    weights = Counter({m: q for m in nine - children})
    weights.update(parents.keys())
    require(Counter(weights.values()) == {q: 23, q + 1: 3, 1: 3}, "weights")
    e = (
        q
        * (Q * logs[0x499] - (q + 54) * h - 1 - logs[3] - int(seeds["11"], 16))
        % GROUP
    )
    lhs = polynomial(13).pow_mod(q, f)
    for m, w in weights.items():
        lhs = lhs * polynomial(m).pow_mod(w, f) % f
    require(lhs == T.pow_mod(e, f), "field product")
    require(gcd(e, GROUP) == 1, "primitive offset")
    leaves = {m: sorted(v - parents.keys()) for m, v in parents.items()}
    used = set()
    for m in sorted(weights):
        delta = Counter({m: q})
        for a, v in parents.items():
            residual = int(a == m) - q * int(m in v)
            if residual:
                delta[leaves[a].pop()] = residual
        require(
            not used.intersection(delta) and gcd(sum(delta.values()), GROUP) == 1,
            "disjoint variations",
        )
        used.update(delta)
        require(
            all(delta[a] == q * sum(delta[u] for u in v) for a, v in parents.items()),
            "pullback",
        )
    return {"offset": hex(e), "weights": {hex(m): weights[m] for m in sorted(weights)}}


def small_rows():
    t = polynomial(2)
    a, b = polynomial(37) ** 2, polynomial(10) ** 2

    def norm(u, v):
        return u * u + u * v + v * v

    tests = [
        a * t + b,
        (a + b) * (t + 1) + b,
        norm(a * t + a, a + b * t),
        a + t * b,
        a + (t + 1) * b,
        norm(t * b, a),
        norm(t * b + b, a + b),
    ]
    masks = [
        sorted(mask_of(u) for u, e in f.factor()[1] for _ in range(e)) for f in tests
    ]
    require(
        masks
        == [
            [2, 7, 0x1BD],
            [3, 7, 0x1A3],
            [7, 0x1164A9],
            [0x499],
            [7, 0x19F],
            [7, 0x19, 0x67, 0x1F5],
            [7, 0x73, 0x1745],
        ],
        "F4 rows",
    )
    for a in range(1, 8):
        for b in range(1, 8):
            s = a & -a
            require(b * (Q - 2 * a) > s * (a * a + b * b), "intersection")
        if a > 1:
            require(a * (Q - 2 * a) > Q + 1 + 46 * (a - 1) ** 2 + 2 * a * a, "genus")


def field():
    power = np.empty(S - 1, dtype=np.int32)
    x = 1
    for i in range(S - 1):
        power[i] = x
        x <<= 1
        if x >= S:
            x ^= S + 0x81
    require(x == 1 and len(np.unique(power)) == S - 1, "primitive element")
    return power


def census():
    powers = field()
    log = np.zeros(S, dtype=np.int32)
    log[powers] = np.arange(S - 1)

    def mul(a, b):
        return np.where((a != 0) & (b != 0), powers[(log[a] + log[b]) % (S - 1)], 0)

    x = np.arange(S, dtype=np.int32)
    sq = mul(x, x)
    bar = np.r_[np.int32(0), powers[Q * log[1:] % (S - 1)]]
    rep = x.copy()
    conj = x
    for i in range(17):
        conj = sq[conj]
        rep = np.minimum(rep, conj)
    real = x[x == bar]
    theta = np.flatnonzero((x ^ bar) == 1)[0]
    cube = mul(sq, x)
    h0 = mul(cube, sq) ^ sq ^ 1
    h1 = cube ^ x
    # Evaluate R(t)^2 away from the two poles, handled separately below.
    require(h0.all() and h1[2:].all(), "quintic zeros and poles")
    y = sq[powers[(log[h0] - log[h1]) % (S - 1)]]
    z = x ^ bar[y]

    c = powers[(log[z] - log[bar[z]]) % (S - 1)]
    d = x ^ mul(c, y)
    normal = x[(x >= 2) & (z != 0)]
    special = x[(x >= 2) & (z == 0)]
    lines = Counter((int(u), int(v)) for u, v in zip(c[normal], d[normal]))
    units = powers[(Q - 1) * np.arange(Q + 1)]
    for t in special:
        for u in units:
            lines[int(u), int(t ^ mul(u, y[t]))] += 1

    def canon(u, v):
        pairs = []
        for _ in range(18):
            pairs.append((int(u), int(v)))
            u, v = sq[u], sq[v]
        return min(pairs)

    require(max(lines.values()) == 8, "trace lines")
    labels = x[rep == x]
    index = np.zeros(S, dtype=np.int32)
    index[labels] = np.arange(len(labels))
    require(list(special) == [114586, 114587], "special roots")
    counts = np.zeros(len(labels) * (Q - 1), dtype=np.int32)
    v = mul(x, y)
    base = mul(v ^ bar[v], theta)
    # Trace(b*z) = Trace(t*y) gives exactly Q centers for normal t.
    # Tabulate radii only at canonical centers to keep the array small.
    for start in range(0, len(normal), 1024):
        a = normal[start : start + 1024, None]
        b = mul(base[a] ^ real, powers[-log[z[a]]])
        i, j = np.nonzero(rep[b] == b)
        b = b[i, j]
        t = a[i, 0]
        rho = mul(b ^ y[t], t ^ bar[b])
        require((rho == bar[rho]).all(), "radius")
        keys = index[b] * (Q - 1) + log[rho] // (Q + 1)
        np.add.at(counts, keys[rho != 0], 1)
    for t in special:
        rho = mul(labels ^ y[t], t ^ bar[labels])
        keys = index[labels] * (Q - 1) + log[rho] // (Q + 1)
        np.add.at(counts, keys[rho != 0], 1)
    counts[: 2 * (Q - 1)] += 1

    def circles():
        return {
            (int(labels[i // (Q - 1)]), int(powers[(i % (Q - 1)) * (Q + 1)]))
            for i in np.flatnonzero(counts == 11)
        }

    require(max(counts) == 11 and len(circles()) == 40, "split circle counts")
    full = sorted({canon(*p) for p in circles()})
    require(len(full) == 32, "circle orbits")
    order = np.full(S, 18, dtype=np.int32)
    for j in (9, 6, 3, 2, 1):
        order[(x == 0) | (((2**j - 1) * log[x].astype(np.int64)) % (S - 1) == 0)] = j
    par = rep[y]
    kids = defaultdict(list)
    for a in labels[2:]:
        kids[par[a]].append(a)
    split = {b: v for b, v in kids.items() if sum(order[v]) == 5 * order[b]}
    require(
        Counter((int(order[b]), len(v)) for b, v in split.items())
        == {(18, 5): 1440, (9, 3): 26, (9, 5): 6, (3, 3): 2},
        "vertical rows",
    )
    require(
        all(any(a not in split for a in v) for b, v in split.items() if order[b] == 18),
        "terminal child",
    )
    require(
        all(
            sorted(order[v]) == [9, 18, 18]
            for b, v in split.items()
            if order[b] == 9 and len(v) == 3
        ),
        "child degrees",
    )
    require(
        all(sorted(order[v]) == [18] * 5 for b, v in split.items() if order[b] == 18),
        "large fibres",
    )
    for m in [11, 13]:
        v = {mask_of(t) for t, e in polynomial(pullback(m)).factor()[1]}
        require(
            v == ({11, 0x73, 0x75} if m == 11 else {13, 0x43, 0x61}), "cubic pullback"
        )
    # Exclude both ends of every complete fibre from single-column changes.
    other = (
        set(labels[order[labels] == 18])
        - set(split)
        - {u for v in split.values() for u in v}
    )
    require(len(other) == 6567, "free labels")
    rows = []
    for b, r in [*full, (114586, 1)]:
        source = x[mul(x ^ b, bar ^ bar[b]) == r]
        compact = x[((mul(y ^ b, x ^ bar[b]) == r) & (x >= 2)) | ((x == b) & (x < 2))]
        require(
            len(source) == 513 and len(compact) == (1 if b == 114586 else 11),
            "circle roots",
        )
        rows.append(set(rep[source]) | set(rep[compact]))
    require(
        all(gcd(i - Q * j, GROUP) == 1 for i in range(19) for j in range(19) if i or j),
        "circle coefficients",
    )
    cnt = Counter(u for row in rows for u in row)
    last = rows[-1]
    extra = sum(
        1
        for b, v in split.items()
        if order[b] == 18
        and sum(t in last and t not in split for t in v) == 1
        and any(t not in last and t not in split for t in v)
    )
    require(len(last & other) == 21 and extra == 23, "small circle adjustments")
    require(
        full[14] == (14091, 107393) and len((rows[14] - last) & other) == 38,
        "second circle",
    )
    require(
        min(
            sum(u in other and cnt[u] == 1 for u in row)
            for i, row in enumerate(rows[:-1])
            if i != 14
        )
        == 58,
        "private columns",
    )
    return full


if __name__ == "__main__":
    receipt = json.loads((DATA / "degree-1229-nine-inputs.json").read_text())
    small_rows()
    require(reduction(receipt["seeds"]) == receipt["identity"], "identity")
    require([list(row) for row in census()] == receipt["circles"], "circle list")
    print(
        "Verified the 29-input formula, disjoint variations and 33 circle adjustments"
    )
