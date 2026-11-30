"""Certify 65,520 independent full-group constraints on the height-two leaf coordinates.

The default runs the 8,447-column signed minor on CUDA; --cpu uses Python integers.
"""
import argparse
import json
from collections import Counter

import numpy as np

from check_1229_quintic_subline_rank import moments, residue_hash
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA
from phase2_minpoly import half_gcd_minpoly

Q = 1024
U, V = 6, 246
RECEIPT = DATA / "degree-1229-height-two-translated-circles.json"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def scalar_table():
    powers = [1]
    for _ in range(1, Q-1):
        value = powers[-1] << 1
        powers.append(value ^ 0x409 if value & Q else value)
    require(len(set(powers)) == Q-1, "bad constant field")
    logs = np.zeros(Q, dtype=np.int32)
    logs[powers] = np.arange(Q-1)
    powers = np.array(2*powers, dtype=np.int32)
    mul = powers[logs[:, None]+logs[None, :]]
    mul[0, :] = mul[:, 0] = 0
    scalars = np.arange(Q, dtype=np.int32)
    squares = mul[scalars, scalars]
    inverse = powers[Q-1-logs]
    artin_schreier = np.full(Q,-1,dtype=np.int32)
    artin_schreier[squares ^ scalars] = scalars
    return scalars, mul, squares, inverse, artin_schreier


def model(u=U, v=V):
    scalars, mul, squares, inv, artin = scalar_table()
    trace, norm = np.indices((Q,Q), dtype=np.int32)
    valid = (trace == 0) | (artin[mul[norm, inv[squares[trace]]]] < 0)
    labels = np.flatnonzero(valid.ravel()).astype(np.int32)
    size = len(labels)
    require(size == 524800, "wrong scalar-orbit count")
    index = np.full(Q*Q,-1,dtype=np.int32)
    index[labels] = np.arange(size)
    trace, norm = labels//Q, labels%Q
    tr_h = squares[trace] ^ trace
    nm_h = squares[norm] ^ mul[norm, trace] ^ norm ^ mul[v, tr_h] ^ squares[v]
    parent_tr = mul[mul[u, tr_h], inv[nm_h]]
    parent_nm = mul[squares[u], inv[nm_h]]
    parent = np.r_[np.where(nm_h == 0, size, index[Q*parent_tr+parent_nm]), index[0]]
    require(min(parent) >= 0, "image outside the scalar orbits")
    children = np.full((size+1,2), -1, dtype=np.int32)
    fills = np.zeros(size+1, dtype=np.int32)
    for child, target in enumerate(parent):
        double = child == size or (child < size and trace[child] != 0 and
                                   (target == size or trace[target] == 0))
        for _ in range(1+int(double)):
            children[target, fills[target]] = child
            fills[target] += 1
    require(Counter(fills) == {0: 262144, 2: 262657}, "incorrect pullback fibres")
    pull = np.flatnonzero((fills == 2) & (np.arange(size+1) != size))

    sqrt = np.argsort(squares)
    def quadratic(m, n):
        root = artin[mul[n, inv[squares[m]]]]
        first = np.where(m == 0, sqrt[n], mul[m, np.maximum(root,0)])
        second = first ^ m
        nonreal = (m != 0) & (root < 0)
        conjugate_pair = index[Q*m+n]
        return (np.where(nonreal, conjugate_pair, index[squares[first]]),
                np.where(nonreal, conjugate_pair, index[squares[second]]))

    source, compact = [], []
    den = squares[scalars] ^ scalars ^ v
    for b in range(Q):
        d = scalars[scalars != squares[b]]
        if b == 0:
            first, second = quadratic(1 ^ mul[u, inv[d]], v+0*d)
            third = np.full(len(d),size)
        else:
            numer = mul[scalars ^ b, u] ^ mul[mul[scalars, den], b]
            ok = den != 0
            real = np.full(Q,-1,dtype=np.int32)
            real[mul[numer[ok],inv[den[ok]]]] = scalars[ok]
            if den[b] == 0:
                real[:] = b
            d = d[real[d] >= 0]
            t = real[d]
            m = 1 ^ mul[d,inv[b]] ^ t
            n = v ^ mul[d ^ u,inv[b]] ^ mul[t,m]
            first, second = quadratic(m,n)
            third = index[squares[t]]
        require(min(np.min(a) for a in (first,second,third)) >= 0, "invalid compact root")
        source.append(Q*b+d)
        compact.append(np.stack((first,second,third), axis=1))
    source = np.concatenate(source).astype(np.int32)
    compact = np.concatenate(compact).astype(np.int32)
    expected = {(6,246):698021, (6,285):698704}.get((u,v))
    if expected is not None:
        require(len(source) == expected, "wrong split-circle count")
    return labels, index, children, pull, source, compact


def sibling_kernel(labels, children, pull, source, compact):
    leaf = children[:,0] < 0
    first, second = children[pull].T
    pairs = children[pull[leaf[first] & leaf[second] & (first != second)]]
    nc = len(pairs)
    require(nc == 65520, "wrong number of distinct leaf siblings")
    # Translation by one preserves trace and adds trace+1 to the norm.
    values = labels[pairs]
    require(np.all(values[:,1] == (values[:,0] ^ (values[:,0]//Q) ^ 1)), "incorrect siblings")
    col = np.full(len(children), -1, dtype=np.int32)
    sign = np.zeros(len(children), dtype=np.int32)
    for j in range(2):
        col[pairs[:,j]] = np.arange(nc)
        sign[pairs[:,j]] = 1-2*j
    lookup = np.full(Q*Q,-1,dtype=np.int32)
    lookup[source] = np.arange(len(source))
    opposite = lookup[source ^ (Q+1)]
    adjacency = [[] for _ in range(nc)]
    singleton = set()
    sizes = Counter()
    for i,j in enumerate(opposite):
        if j <= i:
            continue
        coeff = Counter()
        for t in np.concatenate((compact[i],compact[j])):
            if col[t] >= 0:
                coeff[int(col[t])] += int(sign[t])
        terms = [(c,z//2) for c,z in coeff.items() if z]
        require(all(z%2 == 0 for z in coeff.values()) and len(terms) <= 2, "bad translated row")
        sizes[len(terms)] += 1
        if len(terms) == 1:
            c,z = terms[0]
            require(abs(z) in (1,2), "bad singleton coefficient")
            singleton.add(c)
        elif len(terms) == 2:
            (a,x),(b,y) = terms
            require(abs(x) == abs(y) == 1, "bad edge coefficient")
            adjacency[a].append((b,-x*y))
            adjacency[b].append((a,-x*y))

    orientation = np.zeros(nc, dtype=np.int8)
    free = []
    for start in range(nc):
        if orientation[start]:
            continue
        order = [start]
        orientation[start] = 1
        fixed = False
        for a in order:
            fixed |= a in singleton
            for b, rel in adjacency[a]:
                target = orientation[a]*rel
                if orientation[b] == 0:
                    orientation[b] = target
                    order.append(b)
                else:
                    fixed |= orientation[b] != target
        if not fixed:
            free.append(order)
    require(len(free) == 8447, "wrong number of free components")
    return pairs, free, orientation, opposite, [sizes[i] for i in range(3)]


def residual_minor(labels, children, source, compact, pairs, free, orientation, opposite):
    count = len(free)
    eligible = np.flatnonzero((opposite < 0) | (source < (source ^ (Q+1))))
    candidates = np.random.default_rng(877).choice(eligible,count+256,replace=False)
    parameters = source[candidates]
    col = np.full(len(children),-1,dtype=np.int32)
    sign = np.zeros_like(col)
    for j, group in enumerate(free):
        for vertex in group:
            positive, negative = pairs[vertex]
            col[positive] = col[negative] = j
            sign[positive] = orientation[vertex]
            sign[negative] = -orientation[vertex]
    points = np.flatnonzero(col >= 0)
    trace, norm = np.divmod(labels[points],Q)
    lookup = np.full(Q*Q,-1,dtype=np.int32)
    lookup[parameters] = np.arange(len(parameters))
    rows = [Counter() for _ in parameters]
    _, mul, _, _, _ = scalar_table()
    for b in range(Q):
        target = lookup[Q*b+(norm ^ mul[b,trace])]
        hit = target >= 0
        for r,c,z in zip(target[hit].tolist(), col[points[hit]].tolist(),
                         sign[points[hit]].tolist(), strict=True):
            rows[r][c] += z
    for k in range(3):
        points_k = compact[candidates,k]
        hit = col[points_k] >= 0
        for r,c,z in zip(np.flatnonzero(hit).tolist(), col[points_k[hit]].tolist(),
                         sign[points_k[hit]].tolist(), strict=True):
            rows[r][c] -= (Q//2)*z
    ptr, entries, seen = [0], [], set()
    for row in rows:
        nonzero = tuple(sorted((c,z) for c,z in row.items() if z))
        if not nonzero or nonzero in seen:
            continue
        seen.add(nonzero)
        seen.add(tuple((c,-z) for c,z in nonzero))
        for c,z in nonzero:
            require(-32768 <= z <= 32767, "signed coefficient overflow")
            entries.append(((z & 65535) << 16) | c)
        ptr.append(len(entries))
        if len(ptr) == count+1:
            break
    require(len(ptr) == count+1 and len(entries) == 159297, "incorrect residual minor")
    return np.array(ptr, dtype=np.uint32), np.array(entries, dtype=np.uint32)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", action="store_true")
    args = parser.parse_args()
    record = json.loads(RECEIPT.read_text())
    labels, _, children, pull, source, compact = model()
    pairs, free, orientation, opposite, counts = sibling_kernel(labels,children,pull,source,compact)
    require(counts == record["pair_profiles"] and sum(map(len,free)) == record["free_vertices"],
            "incorrect component census")
    ptr, entries = residual_minor(labels,children,source,compact,pairs,free,orientation,opposite)
    if not args.cpu:
        from check_low_tap_frobenius import cuda_packages
        cuda_packages()
    seq, _ = moments(ptr,entries,643,args.cpu)
    require(residue_hash(seq,GROUP) == record["moments_sha256"], "incorrect full-group Krylov moments")
    for p in (*PRIMES,COFACTOR):
        coeff = half_gcd_minpoly([v%p for v in seq],p,certify_rank=True)
        require(len(coeff)-1 == len(free) and str(coeff[0]) == record["component_constants"][str(p)],
                "incorrect full-rank certificate")
    print("Certified all 65,520 sibling directions modulo 2^1229-1.")
    print("The height-two model has 328,176 independent equations and a generating set of 196,624 norms or norm products.")


if __name__ == "__main__":
    main()
