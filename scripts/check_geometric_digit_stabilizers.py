#!/usr/bin/env python3
"""Exhaust the degree-15 boundary of the four-consecutive-ones theorem."""
from itertools import permutations
from math import gcd


class BinaryField:
    def __init__(self, degree, modulus):
        self.degree = degree
        self.order = (1 << degree) - 1
        self.powers = []
        self.logs = [-1] * (1 << degree)
        value = 1
        for i in range(self.order):
            assert self.logs[value] == -1 and value
            self.logs[value] = i
            self.powers.append(value)
            value <<= 1
            if value >> degree:
                value ^= modulus
        assert value == 1
        self.powers *= 2

    def mul(self, a, b):
        return self.powers[self.logs[a] + self.logs[b]] if a and b else 0

    def sparse_orbits(self):
        seen = set()
        for e in range(1, self.order):
            if e in seen or gcd(e, self.order) != 1:
                continue
            roots = []
            while e not in seen:
                seen.add(e)
                roots.append(self.powers[e])
                e = 2 * e % self.order
            assert len(roots) == self.degree
            coefficients = [1]
            for a in roots:
                coefficients = [self.mul(a, c) ^ b for c, b in
                                zip(coefficients + [0], [0] + coefficients)]
            assert set(coefficients) <= {0, 1}
            if sum(coefficients) <= 5:
                yield sum(c << i for i, c in enumerate(coefficients)), roots

    def stabilizer_size(self, roots):
        # x -> (x-b)(c-a)/((x-a)(c-b)) normalizes (a,b,c).
        # Work with logs, omitting infinity and zero at a and b.
        def normalized(anchors):
            a, b, c = anchors
            offset = self.logs[c ^ a] - self.logs[c ^ b]
            for x in roots:
                if x != a and x != b:
                    yield (self.logs[x ^ b] - self.logs[x ^ a] + offset) % self.order

        expected = set(normalized(roots[:3]))
        return sum(all(v in expected for v in normalized(image))
                   for image in permutations(roots, 3))


def census(degree, modulus):
    field = BinaryField(degree, modulus)
    histogram = {}
    for mask, roots in field.sparse_orbits():
        pair = (mask.bit_count(), field.stabilizer_size(roots))
        histogram[pair] = histogram.get(pair, 0) + 1
    return histogram


if __name__ == '__main__':
    control = census(4, 0x13)
    print('degree 4 (weight, geometric stabilizer order):', control)
    assert control == {(3, 12): 2}
    boundary = census(15, 0x8003)
    print('degree 15 (weight, geometric stabilizer order):', boundary)
    assert boundary == {(3, 1): 6, (5, 1): 82}
