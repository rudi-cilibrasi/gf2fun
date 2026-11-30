"""Quartic inverse images under 6/(x²+x+246), in batches."""

import numpy as np

from check_1229_height_two_norm_pairs import require

Q = 1024


def children(masks, m, inv, trace):
    """Return every split parent and one quartic preimage, in the original order."""
    masks = np.asarray(masks, np.int64)
    a, b, c, d = ((masks >> i) % Q for i in (30, 20, 10, 0))
    take = trace[m[6, m[c, inv[d]]]] == 0
    a, b, c, d, masks = [v[take] for v in (a, b, c, d, masks)]
    if not len(a):
        return masks, masks
    one = np.ones(len(a), np.uint16)
    zero = one ^ one
    sq = m.diagonal()

    def reduce(p):
        for i in range(len(p) - 1, 3, -1):
            v = p[i]
            for j, r in enumerate((d, c, b, a)):
                p[i - 4 + j] ^= m[v, r]
        return np.array(p[:4])

    def square(v):
        p = [zero.copy() for _ in range(7)]
        for i in range(4):
            p[2 * i] = sq[v[i]]
        return reduce(p)

    def mul(v, w):
        p = [zero.copy() for _ in range(7)]
        for i in range(4):
            for j in range(4):
                p[i + j] ^= m[v[i], w[j]]
        return reduce(p)

    def frobenius(v):
        return np.asarray(
            [
                m[v[1], xq[j]]
                ^ m[v[2], x2q[j]]
                ^ m[v[3], x3q[j]]
                ^ (v[0] if j == 0 else zero)
                for j in range(4)
            ]
        )

    u_over_d = m[6, inv[d]]
    rhs = np.array([246 ^ m[u_over_d, c], m[u_over_d, b], m[u_over_d, a], u_over_d])
    xq = np.array([zero, one, zero, zero])
    s = rhs.copy()
    for i in range(10):
        xq = square(xq)
        if i < 9:
            s = square(s) ^ rhs
    x2q = square(xq)
    x3q = mul(x2q, xq)
    # Normalized relative trace one, using Tr(t)=a or Tr(t³)=c when a=0.
    lam = np.array([zero, np.where(a, inv[a], 0), zero, np.where(a, 0, inv[c])])
    accum = s.copy()
    z = np.zeros_like(rhs)
    for _ in range(3):
        lam = frobenius(lam)
        z ^= mul(accum, lam)
        accum = frobenius(accum) ^ s
    require(not (frobenius(z) ^ z ^ s).any(), "incorrect relative trace equation")
    residue = square(z) ^ z ^ rhs
    require(not residue[1:].any(), "Artin--Schreier correction outside the base field")
    asc = np.zeros(Q, np.uint16)
    asc[sq ^ np.arange(Q)] = np.arange(Q)
    z[0] ^= asc[residue[0]]
    require(not (square(z) ^ z ^ rhs).any(), "incorrect quartic preimage")
    z2 = frobenius(frobenius(z))
    zz = mul(z, z2)
    zl = z ^ z2
    zzc = frobenius(zz)
    zlc = frobenius(zl)
    k0 = mul(zz, zzc)
    k1 = mul(zl, zzc) ^ mul(zz, zlc)
    k2 = zz ^ zzc ^ mul(zl, zlc)
    k3 = zl ^ zlc
    require(
        not any(v[1:].any() for v in (k0, k1, k2, k3)),
        "non-base coefficient in quartic child",
    )
    child = np.full(len(masks), 1 << 40, np.int64)
    for i, v in enumerate((k0, k1, k2, k3)):
        child |= v[0].astype(np.int64) << (10 * i)
    return masks, child
