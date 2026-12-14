"""Verify the sharp rank-198 bound under the stated separation hypothesis."""
from collections import Counter
from fractions import Fraction as F
import json

from check_1229_asymmetric_198 import FLOOR, GROUP, PRIMES, DATA, error
from check_1229_transfer import HIGH, LOW, MON, ZERO, UNIT, FREQ, N, base, moments

FILE = DATA / "degree-1229-balanced-198.json"
MATRIX = ((91912, -13815, -13815), (-13815, 11425, 2224), (-13815, 2224, 11425))


def regions():
    yield 0, F(0), 0, False
    for j, d, t in [(1, 1, F(19, 15)), (2, -1, F(5585, 1200)), (3, -1, F(5585, 1200))]:
        for s in (-1, 1):
            yield j, t, d*s, s == 1


def target(poly, cost, region, scale, low):
    j, t, sign, active = region
    out = Counter({k: -x for k, x in zip(MON, poly, strict=True)})
    if not j:
        out[ZERO] += scale
        return out
    terms = [(UNIT[j], 1), (UNIT[j+4], F(1, 10)), (ZERO, -t)]
    for a, x in terms:
        for b, y in base.expand(low, LOW).items():
            out[base.add(a, b)] -= sign*x*y
        if active:
            for b, y in terms:
                out[base.add(a, b)] += cost[int(j > 1)]*x*y
    return out


def sharpness():
    p = PRIMES[1]
    assert p == 46703 and pow(2, N, p) == 1 and GROUP//p > 1
    reps = set()
    weights = []
    for j in range(1, p):
        if j in reps:
            continue
        orbit = [j*pow(2, i, p) % p for i in range(N)]
        reps.update(orbit)
        reps.update(p-x for x in orbit)
        weights.append(sum(p < 6*x < 2*p or 4*p < 6*x < 5*p for x in orbit))
    assert len(reps) == p-1 and len(weights) == 19 and min(weights) == 396
    digits = [int(p < 6*x < 2*p)-int(4*p < 6*x < 5*p)
              for i in range(N) for x in [11*pow(2, i, p) % p]]
    assert digits.count(1) == digits.count(-1) == 198
    assert sum(d << ((N-2-i) % N) for i, d in enumerate(digits)) % GROUP == 11*(GROUP//p)
    print("Weights for p = 46703", sorted(weights))
    base.known_primes()


def verify():
    scale, poly, cost, rows = json.loads(FILE.read_text())
    assert len(HIGH) == 34 and len(MON) == 367
    assert scale > 0 and len(cost) == 2 and min(cost) > 0
    for reg, (high, low) in zip(regions(), rows, strict=True):
        base.definite(high)
        if reg[0]:
            base.definite(low)
        assert base.expand(high, HIGH) == target(poly, cost, reg, scale, low)
    for i in range(3):
        m = [[x*scale for x in row] for row in MATRIX]
        m[i][i] -= cost[int(i > 0)]*100000
        base.definite(m)
    u, t, _ = MATRIX[0]
    _, v, w = MATRIX[1]
    b = F(t, u)
    weights = (u, F(v+w, 2)-t*b, F(v-w, 2))
    assert min(weights) > 0
    vec = base.vector(FREQ)
    bounds = [error(d, vec, FREQ) for d in [(1, b, b), (0, 1, 1), (0, 1, -1)]]
    penalty = sum(q*z for q, z in zip(weights, bounds))/100000
    values = moments(vec)
    expectation = sum(x*values[k] for k, x in zip(MON, poly, strict=True))/scale
    print("Expectation, penalty, lower bound", float(expectation), float(penalty),
          float(expectation-penalty))
    assert expectation-penalty > F(1614, 10**7)
    # A short word already suffices. Bound the cost of requiring W >= 198
    # as well, so padding does not change the residue up to sign.
    dev = values[(0, 4)+(0,)*6]-2*values[(0, 2)+(0,)*6]+1
    err = error((1, 0, 0), vec, FREQ[:80])
    loss = dev/195**2+err/(F(N-3*197, 30)-14)**2
    assert loss < F(81, 10**6)
    count = (F(8, 10**5)*FLOOR-1)/2
    assert count > 176*10**15 and count*(N-3*396) > N*58*10**14
    print("Short-word loss at most", float(loss))
    sharpness()
    return expectation-penalty, dev, err


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    verify()
