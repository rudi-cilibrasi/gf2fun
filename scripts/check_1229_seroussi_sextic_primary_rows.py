"""Enumerate the rank-two Hermitian equations through the actual j=275 sextic."""

from collections import Counter
from itertools import combinations

import numpy as np

import check_1229_hermitian_descent as descent
from check_1229_height_two_norm_pairs import require
from check_1229_hermitian_descent import F, K, T, bits, element, matrix
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_sextic_quartics import Constants, scalar_indices
from find_1229_hermitian_descent import divisibility_space, rank_two_plane, smooth_plane

Q = 1024


class Sources:
    def __init__(self):
        theta = element(5941)
        self.embed = [
            sum((theta**i for i in range(10) if j >> i & 1), F.zero()) for j in range(Q)
        ]
        real = np.array([bits(v) for v in self.embed], dtype=np.int32)
        self.real = real
        self.restrict = np.full(Q * Q, -1, dtype=np.int32)
        self.restrict[real] = np.arange(Q)
        self.field = Constants()
        k = self.field
        self.scalar = scalar_indices(k, self.restrict)
        self.inverse = k.power[(-k.log) % (Q * Q - 1)]
        self.sqrt = np.empty_like(k.elements)
        self.sqrt[k.square] = k.elements
        self.asroot = np.full(Q * Q, -1, dtype=np.int32)
        self.asroot[k.square ^ k.elements] = k.elements
        self.h = T * T + T + self.embed[246]
        self.u = K([self.embed[6]])
        row = read_data("seroussi-sextic-pencils.json")["sextic"]
        self.target = K([element(z) for z in row["relative_factor"]])
        require(
            self.target.degree() == 3 and self.target.is_irreducible(),
            "incorrect k-cubic target",
        )
        require(
            self.coefficient_norm(self.target) == int(row["target_mask"], 16),
            "incorrect prescribed sextic",
        )

    def coefficient_norm(self, poly):
        p = poly * K([v.frobenius(10) for v in poly])
        digits = [int(self.restrict[bits(v)]) for v in p]
        require(all(i >= 0 for i in digits), "coefficient norm escaped the base field")
        return sum(i << (10 * j) for j, i in enumerate(digits))

    def fibres(self, H):
        """Homogeneous f+t*g on the q+1 projective slopes, infinity included."""
        k = self.field
        mul = k.multiply
        M = np.array([[bits(v) for v in row] for row in H], dtype=np.int32)
        for i, j in combinations(range(3), 2):
            a, c, u = M[i, i], M[j, j], M[i, j]
            if mul(a, c) != mul(u, k.bar[u]):
                break
        else:
            raise ValueError("the putative Hermitian matrix has rank below two")
        f, g = M[:, i], M[:, j]
        if c:
            b = mul(k.bar[u], self.inverse[c])
            slopes = k.circle_points(b, mul(a, self.inverse[c]) ^ mul(b, k.bar[b]))
            rows = f[:, None] ^ mul(g[:, None], slopes)
        else:
            shift = mul(mul(a, 2), self.inverse[2 ^ k.bar[2]])
            slopes = mul(self.real ^ shift, self.inverse[u])
            rows = np.column_stack((g, f[:, None] ^ mul(g[:, None], slopes)))
        require(rows.shape == (3, Q + 1), "incorrect projective source size")
        return rows

    def split(self, rows):
        """Return scalar indices (with multiplicity) and monic B-quartic masks."""
        k = self.field
        mul = k.multiply
        c, b, a = rows
        linear = (a == 0) & (b != 0)
        repeated = (a != 0) & (b == 0)
        simple = (a != 0) & (b != 0)
        r1 = mul(c[linear], self.inverse[b[linear]])
        r2 = self.sqrt[mul(c[repeated], self.inverse[a[repeated]])]
        s = mul(b[simple], self.inverse[a[simple]])
        n = mul(c[simple], self.inverse[a[simple]])
        z = self.asroot[mul(n, self.inverse[k.square[s]])]
        yes = z >= 0
        y = mul(s[yes], z[yes])
        indices = self.scalar[np.concatenate((r1, r2, r2, y, y ^ s[yes]))]
        s, n = s[~yes], n[~yes]
        S, N = k.bar[s], k.bar[n]
        masks = np.full(len(s), 1 << 40, dtype=np.uint64)
        for i, v in enumerate(
            (mul(n, N), mul(s, N) ^ mul(S, n), n ^ N ^ mul(s, S), s ^ S)
        ):
            require(np.all(self.restrict[v] >= 0), "quadratic coefficient norm failed")
            masks |= self.restrict[v].astype(np.uint64) << (10 * i)
        require(
            np.unique(masks).size == len(masks),
            "repeated nonsplit fibre in this primary pencil",
        )
        return indices, masks

    def equations(self):
        descent.H0, descent.H1 = self.u, self.h
        basis = divisibility_space(self.target)
        require(len(basis) == 3 and smooth_plane(basis), "incorrect divisibility plane")
        rows = []
        raw_sizes = []
        for coords in rank_two_plane(basis, self.field):
            H = matrix([element(c) for c in coords])
            compact = descent.numerator(H)
            residual, r = divmod(compact, self.target)
            require(r.is_zero() and residual.degree() == 3, "incorrect primary compact")
            scalars, quartics = self.split(self.fibres(H))
            raw_sizes.append(len(quartics))
            slate = Counter(map(int, scalars))
            slate[0] -= 2
            if self.scalar[0] != 0:
                raise ValueError("incorrect anchor index")
            places = Counter(map(int, quartics))
            higher = {}
            for t, m in residual.factor()[1]:
                if t.degree() == 1:
                    slate[int(self.scalar[bits(t[0])])] -= Q * m
                elif t.degree() == 2:
                    places[self.coefficient_norm(t)] -= Q * m
                else:
                    mask = self.coefficient_norm(t)
                    require(
                        t.degree() == 3 and t != K([v.frobenius(10) for v in t]),
                        "expected B-sextic",
                    )
                    higher[mask] = -Q * m
            rows.append(
                (
                    coords,
                    {m: e for m, e in slate.items() if e},
                    {m: e for m, e in places.items() if e},
                    higher,
                )
            )
        require(
            (min(raw_sizes), max(raw_sizes)) == (481, 544),
            "incorrect nonsplit fibre range",
        )
        return rows
