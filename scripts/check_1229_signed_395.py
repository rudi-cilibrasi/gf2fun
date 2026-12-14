"""Check the degree-1229 signed word certificate after frequency separation."""
from collections import Counter
from fractions import Fraction as F
import json

from check_1229_balanced_199 import error
from check_1229_order_358493 import FLOOR
from check_1229_transfer import FREQ, N, base, carry_moments, inputs
from check_degree_1229 import GROUP, PRIMES
from check_factor_base import DATA

ZERO = (0, 0, 0)
LOW = [ZERO, (0, 1, 0), (1, 0, 0), (2, 0, 0)]


def basis(k):
    high = LOW + [(0, 2, 0), (1, 1, 0), (3, 0, 0)]
    if k == 394:
        high += [(0, 0, 1), (1, 0, 1)]
    high.sort()
    keys = sorted({base.add(x, y) for x in high for y in high})
    return high, keys


def target(k, scale, poly, cost, sign, low):
    _, keys = basis(k)
    out = Counter({x: -v for x, v in zip(keys, poly, strict=True)})
    if not sign:
        out[ZERO] += scale
        return out
    slack = [(ZERO, F(3*k+3-N, 30)), ((0, 1, 0), 1)]
    if k == 394:
        slack.append(((0, 0, 1), F(1, 10)))
    for x, a in slack:
        for y, b in base.expand(low, LOW).items():
            out[base.add(x, y)] -= sign*a*b
        if sign > 0:
            for y, b in slack:
                out[base.add(x, y)] += cost*a*b
    return out


def verify_word(k):
    assert k in (394, 395)
    high, keys = basis(k)
    path = DATA / f"degree-1229-signed-{k}.json"
    scale, poly, cost, rows = json.loads(path.read_text())
    assert cost > 0 and scale > 0
    for sign, (g, h) in zip((0, -1, 1), rows, strict=True):
        base.definite(g)
        base.definite(h)
        assert base.expand(g, high) == target(k, scale, poly, cost, sign, h)
    vec = base.vector(FREQ)
    signals = inputs(vec)
    values = carry_moments([signals[j] for j in (0, 1, 5)], keys, N)
    mean = sum(v*values[x] for x, v in zip(keys, poly, strict=True))/scale
    loss = error((1, 0, 0), vec, FREQ[:80] if k == 395 else FREQ)
    lower = mean-cost*loss/scale
    if k == 394:
        assert mean > F(10145, 10**9) and mean-lower < F(5738, 10**9)
    print(k, "mean", float(mean), "penalty", float(mean-lower), "bound", float(lower))
    assert lower > (F(286, 10**7) if k == 395 else F(44, 10**7))
    print("Normalized pairs above", int((lower*FLOOR-1)/(2*N)))
    return lower


def known_words():
    for p, j, expected in zip(PRIMES, (1, 11, 1, 1), (390, 396, 383, 342), strict=True):
        word = [0]*N
        for i in range(N):
            x = j*pow(2, i, p) % p
            word[(N-2-i) % N] = int(p < 6*x < 2*p)-int(4*p < 6*x < 5*p)
        assert sum(map(abs, word)) == expected
        assert sum(d << i for i, d in enumerate(word)) % GROUP == j*(GROUP//p)
        assert all(not d or not word[i-1] for i, d in enumerate(word))
        yield p, word


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    from check_1229_frequency_blocks import check_products
    check_products()
    assert (verify_word(395)*FLOOR-1)/(2*N) > 55*10**12
    assert all(sum(map(abs, w)) <= 395 for p, w in known_words() if p != 46703)
