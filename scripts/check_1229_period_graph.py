"""Verify the two Dickson substitution systems and their signed triple bounds."""
import gzip
import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, gcd

from flint import fmpz_mat

from check_1229_order_358182 import require
from check_1229_triple_moment import moment
from check_degree_1229 import GROUP
from check_factor_base import DATA, irreducible, polynomial
from check_period_relations import closure
from period_coordinate import DEGREE, frobenius_indices, mask_of

WEIGHTS = DATA / "degree-1229-period-graph.json.gz"
EXTRA = {9209, 9917, 10289, 11341, 16381}
SMALL = (39473, 47445, 49673, 44489, 55665, 63685)
INDEX = frobenius_indices(DEGREE)
X = polynomial(2)
D = [X*0, X]
for _ in range(2, 20):
    D.append(X*D[-1]+D[-2])


def split(source, k, degrees):
    value = polynomial(source)(D[k])
    factors = sorted(mask_of(f) for f, e in value.factor()[1])
    require([x.bit_length()-1 for x in factors] == degrees, "wrong degrees")
    check = polynomial(1)
    for x in factors:
        require(irreducible(polynomial(x)), "reducible factor")
        check *= polynomial(x)
    require(check == value, "factorization failed")
    return factors


def determinant(a, b, c):
    return sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2]) for i in range(3))


def triples(fixed):
    vectors = {}
    for j, source in enumerate((61, 41, 37)):
        known, lo, hi = split(source, 7, [5, 15, 15])
        require({known, source} <= fixed and (lo, hi) == (SMALL[j], SMALL[j+3]),
                "missing degree-five input")
        vectors[lo] = tuple(int(i == j) for i in range(3))
        vectors[hi] = tuple(-v for v in vectors[lo])
    for k in (3, 5):
        for x in SMALL:
            y, z = split(x, k, [15, 15*(k-1)])
            require(y in SMALL, "unrecognized factor")
            vectors[z] = tuple(((u << INDEX[k])-v) % GROUP
                               for u, v in zip(vectors[x], vectors[y]))
    require(len(vectors) == 18 and fixed.isdisjoint(vectors), "wrong triple pool")
    bases = set()
    for group in combinations(sorted(vectors), 3):
        g = gcd(determinant(*(vectors[x] for x in group)), GROUP)
        require(g in (1, GROUP), "unexpected divisor")
        if g == 1:
            bases.add(group)
    require(len(bases) == 576 and SMALL[:3] in bases, "wrong basis count")
    return set(vectors), bases


def graph(inputs, eligible, rows):
    core = inputs-eligible
    fixed = closure(rows, core)
    optional = eligible | EXTRA
    require(len(core) == 2900 and 2 in core and len(optional) == 305
            and optional.isdisjoint(fixed), "wrong core")
    require(all(x.bit_length() == 14 and irreducible(polynomial(x)) for x in optional)
            and max(core).bit_length() <= 17, "mask degrees")
    vertices = set(optional)
    for k in (3, 5):
        for x in optional:
            vertices.add(split(x, k, [13, 13*(k-1)])[0])
    require(len(vertices) == 315 and vertices-optional <= core, "wrong vertex count")
    edges = {}
    for k in (3, 5):
        pairs = {x: split(x, k, [13, 13*(k-1)]) for x in vertices}
        labels = {z for y, z in pairs.values()}
        require({y for y, z in pairs.values()} == vertices and len(labels) == 315,
                "not a permutation with distinct labels")
        for x, (y, z) in pairs.items():
            edges[z] = x, y
        fixed -= labels
    require(len(edges) == 630 and core.isdisjoint(edges), "edge overlap")
    verify_cycles(vertices, edges)
    anchors, bases = triples(fixed)
    require(anchors.isdisjoint(vertices | edges.keys()), "pool overlap")
    counts = Counter(x.bit_length()-1 for x in fixed | anchors)
    print("Core", len(core), "vertices", len(vertices), "bases", len(bases))
    forest_count(optional, edges, 4, 693)
    for k in (11, 13, 19):
        pairs = {x: split(x, k, [13, 13*(k-1)]) for x in vertices}
        require({y for y, z in pairs.values()} == vertices, "bad extra permutation")
        for x, (y, z) in pairs.items():
            edges[z] = x, y
    require((core | anchors).isdisjoint(edges), "label conflict")
    forest_count(optional, edges, 10, 1050)
    return core, optional, edges, bases, counts


def forest_count(optional, edges, degree, bits, holes=10):
    require(len(edges) == 315*degree//2 == len({frozenset(e) for e in edges.values()}),
            "incorrect number of undirected edges")
    require(set(Counter(x for pair in edges.values() for x in pair).values()) == {degree}
            and all(x != y for x, y in edges.values()), "invalid graph")
    position = {x: i for i, x in enumerate(sorted(optional))}
    lap = fmpz_mat(305, 305)
    for i in range(305):
        lap[i, i] = 1
    for u, v in edges.values():
        for x, y in ((u, v), (v, u)):
            if x in optional:
                i = position[x]
                lap[i, i] += 1
                if y in optional:
                    lap[i, position[y]] -= 1
    trees = int(lap.det())
    # The mean determinant ratio at each deletion is at least
    # 2^(-loss)/(degree+2). Clear all fractional powers.
    loss = Fraction(4*degree, degree+1)-Fraction(2*degree+2, degree+2)
    num = 576*comb(305, holes)*trees
    den = (degree+2)**holes << bits
    require(num**loss.denominator > den**loss.denominator << (holes*loss.numerator),
            "insufficient forest count")
    print("Degree", degree, "determinant", trees, "lists above 2^"+str(bits))


def verify_cycles(vertices, edges):
    """Test all mixed positive words via commutation of the two permutations."""
    f, g = ({x: y for z, (x, y) in edges.items() if z.bit_length()-1 == d}
            for d in (26, 52))
    require(all(f[g[x]] == g[f[x]] for x in vertices), "noncommuting permutations")

    def powers(p):
        values = [dict(zip(vertices, vertices))]
        for _ in range(315):
            values.append({x: p[y] for x, y in values[-1].items()})
        return values

    a, b = powers(f), powers(g)
    for i in range(316):
        for j in range(316-i):
            if i+j and (i*INDEX[3]+j*INDEX[5]) % DEGREE == 0:
                require(all(a[i][b[j][x]] != x for x in vertices), "singular cycle")


def bounds(counts, floor):
    with gzip.open(WEIGHTS) as stream:
        compact = json.load(stream)
    weights = []
    for shift, start, values in compact:
        end = start+len(values)
        require(0 <= start <= end <= 160, "invalid support")
        weights.append((shift, [0]*start+values+[0]*(160-end)))
    caps = {}
    for holes, limit in [(9, 4237210229396299910290), (10, 4745322528250978673235),
                         (11, 5391901577472366895615)]:
        n = counts.copy()
        n.update({13: 305-holes, 26: 315-2*holes, 52: 315-2*holes})
        require(sum(n.values()) == 10490-5*holes, "wrong count")
        a, b, z = moment(n, weights, 159, 70)
        require(a > 1227*z and b//(a-1227*z) == limit, "index bound")
        caps[3208-holes] = limit
        print(3208-holes, "inputs, cap", limit, "score", (floor*a-b)/(floor*z))
    return caps


def validate(selected, core, optional, edges, bases):
    require(core <= selected, "missing core masks")
    rest = selected-core
    triple = tuple(sorted(rest-optional-edges.keys()))
    require(triple in bases, "invalid triple")
    known = (rest & optional) | core
    adj = defaultdict(list)
    for z in rest & edges.keys():
        u, v = edges[z]
        step = INDEX[(z.bit_length()-1)//13+1]
        adj[u].append((v, step))
        adj[v].append((u, -step))
    vertices = (rest & optional) | (adj.keys() & optional)
    require(len(selected) in (3197, 3198, 3199) and len(vertices) == len(selected)-2903,
            "invalid vertex count")
    remaining = set(vertices)
    while remaining:
        start = min(remaining)
        potential = {start: 0}
        stack = [start]
        resolved = False
        while stack:
            u = stack.pop()
            remaining.discard(u)
            if u in known:
                resolved = True
            for v, step in adj[u]:
                new = (potential[u]+step) % DEGREE
                if v not in potential:
                    potential[v] = new
                    stack.append(v)
                elif potential[v] != new:
                    resolved = True
        require(resolved, "component has neither a root nor a nonsingular cycle")


def example(core, optional, edges, size, mixed):
    chosen = set(sorted(optional)[:size-2903])
    out = set(core) | set(SMALL[:3])
    # The two short permutations allow arbitrary outgoing choices on
    # retained vertices, including directed cycles.
    short = {(u, z.bit_length()-1): (v, z) for z, (u, v) in edges.items()
             if z.bit_length()-1 in (26, 52)}
    for u in chosen:
        label = u
        if mixed:
            for d in ((26, 52) if u % 4 == 1 else (52, 26)):
                v, z = short[u, d]
                if v in chosen or v in core:
                    label = z
                    break
        out.add(label)
    return out
