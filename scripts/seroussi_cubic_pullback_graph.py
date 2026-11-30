"""Vectorized cubic pullbacks for R=6/(X^2+X+246) in the Seroussi model."""
import numpy as np

from check_1229_height_two_norm_pairs import require
from check_1229_height_two_translated_circles import scalar_table
from check_1229_seroussi_eleven_siblings import translate

Q = 1024


def pack(a, b, c):
    return (1 << 30) | (a.astype(np.int64) << 20) | (b.astype(np.int64) << 10) | c


class CubicPullbacks:
    def __init__(self):
        scalars, self.mul, self.sq, self.inv, _ = scalar_table()
        self.trace = scalars.copy()
        power = scalars.copy()
        for _ in range(9):
            power = self.sq[power]
            self.trace ^= power
        require(np.all(self.trace <= 1), 'invalid binary trace')

    def image(self, masks):
        """Coefficients of the cubic with roots 6/(t²+t+246) for P(t)=0."""
        a, b, c = (masks >> 20) % Q, (masks >> 10) % Q, masks % Q
        m, sq = self.mul, self.sq
        linear = 1 ^ 246 ^ a ^ b
        constant = m[246, 1 ^ a] ^ c
        resultant = m[246, sq[linear]] ^ m[linear, constant] ^ sq[constant]
        require(np.all(resultant), 'pole in cubic image')
        scale = self.inv[resultant]
        mid = sq[b] ^ b ^ m[a,b] ^ c ^ sq[246]
        low = sq[a] ^ a ^ 246
        return pack(m[m[6,scale],mid], m[m[sq[6],scale],low], m[m[6,sq[6]],scale])

    def children(self, masks):
        """One cubic child per split parent, using an Artin–Schreier root in B[t]/P."""
        a, b, c = (masks >> 20) % Q, (masks >> 10) % Q, masks % Q
        m, sq, inv = self.mul, self.sq, self.inv
        keep = self.trace[246 ^ m[6,m[b,inv[c]]]] == 0
        a, b, c = a[keep], b[keep], c[keep]
        a4, b4, c4 = sq[a] ^ b, m[a,b] ^ c, m[a,c]

        def square(z):
            k = sq[z[2]]
            return np.array([sq[z[0]] ^ m[k,c4], m[k,b4], sq[z[1]] ^ m[k,a4]])

        def multiply(z, w):
            k = m[z[2],w[2]]
            l = m[z[1],w[2]] ^ m[z[2],w[1]]
            return np.array([m[z[0],w[0]] ^ m[k,c4] ^ m[l,c],
                             m[z[0],w[1]] ^ m[z[1],w[0]] ^ m[k,b4] ^ m[l,b],
                             m[z[0],w[2]] ^ m[z[1],w[1]] ^ m[z[2],w[0]] ^ m[k,a4] ^ m[l,a]])

        u_over_c = m[6,inv[c]]
        rhs = np.array([246 ^ m[u_over_c,b], m[u_over_c,a], u_over_c])
        y, partial, power = np.zeros_like(rhs), np.zeros_like(rhs), rhs
        lam = int(np.flatnonzero(self.trace)[0])
        for _ in range(30):
            y ^= m[partial,lam]
            partial ^= power
            power = square(power)
            lam = sq[lam]
        require(not partial.any() and np.array_equal(square(y)^y,rhs), 'wrong Artin–Schreier root')
        conjugate = y
        for _ in range(10):
            conjugate = square(conjugate)
        third = conjugate
        for _ in range(10):
            third = square(third)
        pair = multiply(conjugate,third)
        coeffs = [y ^ conjugate ^ third, multiply(y,conjugate ^ third) ^ pair, multiply(y,pair)]
        require(all(not v[1:].any() for v in coeffs), 'cubic coefficients outside the base field')
        child = pack(*(v[0] for v in coeffs))
        require(np.array_equal(self.image(child),masks[keep]) and
                np.all(translate(child,3)!=child), 'incorrect cubic preimage')
        return child, masks[keep]
