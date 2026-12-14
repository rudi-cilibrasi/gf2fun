"""Verify the fourth-moment constants and the one-sixth rounding."""
import argparse
from fractions import Fraction as F

from check_exterior_imbalance import L, envelope, folded, verified_orders


def check():
    n = 2**31
    eps = F(1, 65536)
    assert eps**2 * 2*n == 1

    # A/sqrt(s), B/sqrt(s) differ from a,b by at most eps.
    a, b = F(866, 1000), F(1732, 1000)
    count = b-eps-1/(2*(a-eps))
    constraints = a*(b+eps)+(b+eps)**2/2
    energy = F(26, 10)
    assert 0 < constraints < count*F(2599, 1000)
    assert b+eps < 2 and F(2599, 1000)+eps < energy
    moment = F(92, 100)
    assert (energy*(1+eps**2))**2 < 8*moment**2

    x, scale = envelope("exterior-fourth.json")
    mass, drift = F(2498, 1000), F(6298, 100000)
    assert -F(sum(x), L*scale)-200*eps**4 > drift
    z = list(folded(x, scale))
    assert sum(map(abs, z))*mass.denominator < mass.numerator
    # Small p has zero excess. Otherwise the mean weight correction
    # is at most s/(3*(p-1)), with p-1 >= s**(3/2).
    assert (8*mass**2*eps < drift**2)
    loss = F(27, 128)*moment*mass**4/drift**3
    assert loss < 30250
    for factor, slack in [(1, F(2, 3)), (4, F(1, 3))]:
        assert 30250**2 < factor*n*(slack-eps/3)**2
    for r in range(6):
        if r % 2:
            assert F(r+2, 3) <= 2*((r+3)//6)+1
        else:
            assert F(r+2, 3) < 2*((r+3)//6)+2
    print("Verified mass < 2.498, loss < 30250/sqrt(d), cutoffs 2^31 and 2^33")


def score(d, p, j):
    digits = []
    r = j
    for _ in range(d):
        digits.append(int(p < 6*r < 2*p)-int(4*p < 6*r < 5*p))
        r = 2*r % p
    pos, neg = digits.count(1), digits.count(-1)
    sign = 1 if pos > neg else -1
    cap = sum(digits[i] == -sign and
              all(digits[(i+2*h) % d] == sign for h in range(1, k+1))
              for i in range(d) for k in (1, 2, 3))
    return max(pos+neg, 2*(max(pos, neg)-cap))


def paths(d, p, j):
    v = j*((1 << d)-1)//p
    states = {(a, a, 0, 0) for a in (0, 1)}
    for i in range(d):
        bit = (v >> i) & 1
        states = {(start, c, x+(digit == 1), y+(digit == -1))
                  for start, b, x, y in states for c in (0, 1)
                  if abs(digit := bit+b-2*c) <= 1}
    return states


def blocks(states, count):
    choices = {(x, y) for a, b, x, y in states if a == b == 0}
    sums = {(0, 0)}
    for _ in range(count):
        sums = {(x+u, y+v) for x, y in sums for u, v in choices}
        # Retain just the Pareto frontier.
        best = 10**6
        frontier = set()
        for x, y in sorted(sums):
            if y < best:
                best = y
                frontier.add((x, y))
        sums = frontier
        yield min(max(x, y) for x, y in sums)


def small_orders(workers):
    orders = verified_orders(workers)
    assert len(orders) == 2208 and orders[7] == 3
    exceptions = {(5, 31), (29, 233), (37, 223), (39, 79), (51, 103), (73, 439)}
    assert all(orders[p] == d for d, p in exceptions)
    largest = 0
    for p, d in orders.items():
        if p == 7 or (d, p) in exceptions:
            continue
        limit = d//3+int(p == 2*d+1 and d % 6 == 5)
        j = next(j for j in range(1, min(p, 258)) if score(d, p, j) <= limit)
        largest = max(largest, j)
    for d, p, j, length in [(29, 233, 7, 3),
                            (37, 223, 1, 3), (73, 439, 1, 1)]:
        cost = list(blocks(paths(d, p, j), length))[-1]
        assert 6*cost < d*length
        assert (d*length-6*cost)*(2**33//(d*length)) > 6*d*length
        print(d, length, cost)
    for d, p, u, v, w in [(39, 79, 4, 3, 46), (51, 103, 3, 2, 43)]:
        states = paths(d, p, 1)
        costs = {(a, b): min(u*x+v*y for i, j, x, y in states if (i, j) == (a, b))
                 for a in range(2) for b in range(2)}
        assert min(costs[0, 0], costs[1, 1]) >= w and costs[0, 1]+costs[1, 0] >= 2*w
        ranks = list(blocks(states, u+v))
        assert ranks == [(i*w+u+v-1)//(u+v) for i in range(1, u+v+1)]
        print(d, costs, ranks)
    print("Verified small orders, largest score witness index", largest)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    check()
    small_orders(args.workers)
