"""Reconstruct the quadratic constant-field norm equations and check two disjoint unit minors.

Requires NumPy and python-flint. Column identifiers are the smallest
binary Frobenius conjugates in F_2[t]/(t^16+t^12+t^3+t+1).
"""

from collections import Counter, defaultdict
from hashlib import sha256
import json
from math import gcd
from pathlib import Path

from flint import fmpz_mat
import numpy as np


DATA = Path(__file__).resolve().parents[1] / "data"
Q = 256
SIZE = Q*Q
PERIOD = SIZE-1
MODULUS = 0x1100b


class Field:
    def __init__(self):
        powers = np.zeros(2*PERIOD, dtype=np.int32)
        self.logs = np.zeros(SIZE, dtype=np.int32)
        z = 1
        for i in range(PERIOD):
            if i and z == 1:
                raise ArithmeticError("generator has short order")
            powers[i] = z
            self.logs[z] = i
            z <<= 1
            if z & SIZE:
                z ^= MODULUS
        if z != 1:
            raise ArithmeticError("generator failed to close")
        powers[PERIOD:] = powers[:PERIOD]
        self.powers = powers
        self.elements = np.arange(SIZE, dtype=np.int32)
        self.square = self.power_table(2)
        self.conj = self.power_table(Q)
        self.norm = self.power_table(Q+1)
        self.subfield = np.flatnonzero(self.elements == self.conj)
        self.index = np.full(SIZE, -1, dtype=np.int32)
        self.index[self.subfield] = np.arange(Q)
        reps = self.elements.copy()
        for _ in range(15):
            reps = np.minimum(reps, reps[self.square])
        self.label = reps
        self.representatives = np.flatnonzero(reps == self.elements)
        if len(self.subfield) != Q or len(self.representatives) != 4116:
            raise ArithmeticError("incorrect constant-field orbits")
        self.r = self.power_table(4) ^ self.power_table(3) ^ 1 ^ self.power_table(-1) ^ self.power_table(-2)
        self.tr = self.products(self.elements, self.r)

    def power_table(self, e):
        values = self.powers[(e*self.logs.astype(np.int64)) % PERIOD]
        values[0] = 0
        return values

    def products(self, v, w):
        return np.where((v == 0) | (w == 0), 0, self.powers[self.logs[v]+self.logs[w]])

    def times_table(self, b):
        if not b:
            return np.zeros(SIZE, dtype=np.int32)
        values = self.powers[self.logs[b]+self.logs]
        values[0] = 0
        return values

    def multiplicity(self, coefficients, t):
        values = list(coefficients)
        count = 0
        while len(values) > 1:
            z = values[-1]
            for i in range(len(values)-2, -1, -1):
                prev = values[i]
                values[i] = z
                z = prev ^ (int(self.powers[self.logs[z]+self.logs[t]]) if z and t else 0)
            if z:
                break
            values.pop()
            count += 1
        if not count:
            raise ArithmeticError("incidence did not give a compact root")
        return count

    def representative(self, circle, key, d):
        a, e = key, d
        for _ in range(16):
            if (a, e) < (key, d):
                return False
            e = int(self.square[e])
            if circle:
                a = int(self.square[a])
            else:
                doubled = 2*a
                a = doubled % (Q+1)
                if e:
                    e = int(self.powers[(self.logs[e]+a-doubled) % PERIOD])
        return True


def make_row(field, roots, source):
    row = Counter(map(int, field.label[source]))
    row[0] += 2*Q
    for t, multiplicity in roots:
        row[int(field.label[t])] -= Q*multiplicity
    return {k:v for k, v in row.items() if v}


def subline_rows(field):
    values, sq = field.elements, field.square
    fourth, sixth = field.power_table(4), field.power_table(6)
    for circle in (False, True):
        orbits = smooth = 0
        keys = field.representatives if circle else range(Q+1)
        for key in keys:
            key = int(key)
            b = key if circle else int(field.powers[key])
            bq = int(field.conj[b])
            mul, mulq = field.times_table(b), field.times_table(bq)
            # A non-pole t is a root exactly at d = bR(t)+b^q t [+ tR(t)].
            dval = mul[field.r] ^ mulq[values]
            if circle:
                dval ^= field.tr
            position = field.index[dval]
            ts = np.flatnonzero(position[1:] >= 0)+1
            slots = position[ts]
            counts = np.bincount(slots, minlength=Q)
            if circle and b == 0:
                counts += 1  # t=0 occurs at each d
            # Account for all repeated roots at detected incidences.
            derivative = mul[fourth[ts]] ^ mulq[sq[ts]] ^ b
            if circle:
                derivative ^= sixth[ts] ^ sq[ts] ^ 1
            repeats = {}
            for root in ts[derivative == 0]:
                t, d = int(root), int(dval[root])
                poly = ([b, 1^b, 1^b^d, 1^bq, 0, b, 1^b, 1] if circle
                        else [b, b, b^d, bq, 0, b, b])
                repeats[t] = field.multiplicity(poly, t)
                counts[position[t]] += repeats[t]-1
            for i, entry in enumerate(field.subfield):
                d = int(entry)
                if (circle and d == field.norm[b]) or not field.representative(circle, key, d):
                    continue
                orbits += 1
                if counts[i] != (7 if circle else 6):
                    continue
                roots = [(int(t), repeats.get(int(t), 1)) for t in ts[slots == i]]
                if circle and b == 0:
                    roots.append((0, 1))
                left = mul[values] ^ mulq[field.conj]
                if circle:
                    left ^= field.norm
                source = np.flatnonzero(left == d)
                if len(source) != Q+int(circle):
                    raise ArithmeticError("incorrect subline cardinality")
                yield make_row(field, roots, source)
                smooth += 1
        if (orbits, smooth) != ((1048594, 596) if circle else (4132, 7)):
            raise ArithmeticError(f"incorrect subline census: {(orbits, smooth)}")


def pullback_rows(field):
    preimages = defaultdict(list)
    for t in range(1, SIZE):
        preimages[int(field.r[t])].append(t)
    for key in field.representatives:
        s = int(key)
        roots = [(t, field.multiplicity([1,1,1^s,0,0,1,1], t) if t == 1 else 1)
                 for t in preimages[s]]
        if sum(e for _, e in roots) == 6:
            yield make_row(field, roots, [s])


def main():
    cert = json.loads((DATA / "degree-1229-quadratic-base-minors.json").read_text())
    if cert["field_modulus"] != MODULUS:
        raise ValueError("incorrect constant-field modulus")
    field = Field()
    rows = [*subline_rows(field), *pullback_rows(field)]
    if len(rows) != 614:
        raise ArithmeticError("incorrect number of split relations")
    payload = "".join(str(sorted(row.items()))+"\n" for row in rows).encode()
    if sha256(payload).hexdigest() != cert["rows_sha256"]:
        raise ArithmeticError("signed row digest differs")
    used = {0}
    for item in cert["minors"]:
        cols = item["columns"]
        if len(cols) != len(rows) or len(set(cols)) != len(cols) or used & set(cols):
            raise ValueError("intersecting or incorrectly sized minor")
        used.update(cols)
        det = int(fmpz_mat([[row.get(c, 0) for c in cols] for row in rows]).det())
        if det != int(item["determinant"]) or gcd(det, 2**1229-1) != 1:
            raise ArithmeticError("full-order unit determinant failed")
        print(f"Verified a {abs(det).bit_length()}-bit integer unit determinant.", flush=True)
    if len(cert["minors"]) != 2:
        raise ValueError("expected two disjoint minors")
    print("Reconstructed 614 relations on 4116 labels; every non-anchor label can vary modulo 2^1229-1.")


if __name__ == "__main__":
    main()
