"""Check a 198 vs 199 disjoint collision bound for separated primes in degree 1229."""
import json
from fractions import Fraction as F

import check_1229_asymmetric as asym
import check_1229_balanced_200 as base
from check_1229_balanced_199 import error
from check_1229_order_358376 import FLOOR
from check_degree_1229 import N, PRIMES, GROUP
from check_factor_base import DATA

FILE = DATA / "degree-1229-asymmetric-198.json"
FREQ = tuple(range(1, 160, 2))
MATRIX = ((54402, -7165, -7165), (-7165, 6671, 988), (-7165, 988, 6671))


def regions():
    yield 0, F(0), 0, False
    for j, s, t in [(1, 1, F(7, 6)), (2, -1, F(5681, 1200)),
                    (3, -1, F(5681, 1200)), (1, -1, F(67, 6))]:
        for z in (-1, 1):
            yield j, t, s*z, z == 1


def verify():
    scale, poly, cost, rows = json.loads(FILE.read_text())
    assert scale > 0 and len(cost) == 2 and min(cost) > 0
    for reg, (high, low) in zip(regions(), rows, strict=True):
        base.definite(high)
        if reg[0]:
            base.definite(low)
        assert base.expand(high, base.HIGH) == asym.target(poly, cost, reg, scale, low)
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
    moments = asym.moments(FREQ, 15529121, 30399, split=16, width=29)
    expectation = sum(x*moments[k] for k, x in zip(asym.MON, poly, strict=True))/scale
    print("Expectation, penalty, lower bound", float(expectation), float(penalty),
          float(expectation-penalty))
    assert expectation-penalty > F(7, 10**5)
    count = (F(7, 10**5)*FLOOR-1)/2
    assert count > 154*10**15 and count*(N-3*397) > N*47*10**14
    base.known_primes()
    p = PRIMES[1]
    digits = [int(p < 6*x < 2*p)-int(4*p < 6*x < 5*p)
              for i in range(N) for x in [11*pow(2, i, p) % p]]
    assert digits.count(1) == digits.count(-1) == 198
    value = sum(d << ((N-2-i) % N) for i, d in enumerate(digits)) % GROUP
    assert value == 11*(GROUP//p) and value.bit_count() == 609
    print("198 vs 199 proved for known primes and subject to separation for primes of C")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    verify()
