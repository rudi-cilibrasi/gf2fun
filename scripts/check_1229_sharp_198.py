"""Check the sharp exterior rank and shorter signed relations in degree 1229."""
from fractions import Fraction as F
from math import gcd

from check_1229_balanced_198 import MON, verify as balanced
from check_1229_four_deletions import SHARP, potential
from check_1229_orbit_lists import block_counts, construct, count, sizes
from check_1229_signed_395 import FLOOR, GROUP, N, basis, known_words, verify_word
from check_1229_tail_blocks import check_tail


def collisions():
    bound, dev, err = balanced()
    pairs = (F(8, 10**5)*FLOOR-1)/2
    assert pairs > 190*10**15
    for pattern in SHARP:
        potential(pattern)
    free = N-3*396
    assert free == 41 and pairs*free/N > 63*10**14
    assert (free+1)//2 == 21 and pairs*21/N > 32*10**14
    radius = 2**198-2
    assert 2*radius+1 > 2**199-4 and radius//2 == 2**197-1
    assert 615//4+2 < 198
    loss = dev/195**2+err/(F(N-3*209, 30)-14)**2
    assert loss < F(94, 10**6) and (bound-loss)*FLOOR > 1
    print("Cost of excluding weights through 209", float(loss))


def signed():
    _, keys = basis(394)
    assert len(keys) == 32
    assert all((x, y, 0, 0, 0, h, 0, 0) in MON for x, y, h in keys)
    assert (verify_word(394)*FLOOR-1)/(2*N) > 85*10**11
    assert GROUP % 46703 == 0 and GROUP % 46703**2 != 0
    p = 36871
    assert GROUP % p == 0
    unseen = set(range(1, p))
    weights = []
    while unseen:
        j = min(unseen)
        orbit = {j*pow(2, i, p) % p for i in range(N)}
        both = orbit | {p-x for x in orbit}
        assert len(both) == 2*N and both <= unseen
        unseen -= both
        weights.append(sum(p < 6*x < 2*p or 4*p < 6*x < 5*p for x in orbit))
    assert len(weights) == 15 and min(weights) == 390 and weights.count(390) == 1
    print("Weights for p = 36871", sorted(weights))


def lists():
    for s in range(199):
        for long in range(s+1):
            for d in range(1, min(187, s+long-11)+1):
                block_counts(d, s, long, 11)
    for p, word in known_words():
        assert p == 46703 or sum(map(abs, word)) <= 390
        a, b = construct(word, 209, 187, 198)
        diff = sum(1 << i for i in a)-sum(1 << i for i in b)
        assert gcd(diff, GROUP) == GROUP//p
    total = count(209, 187, 198)
    a, b = sizes(N, 199)
    assert 2**731 < total < 2**732 and 2*total < count(209, 188, 199)
    assert a+b//N > 801233546*total
    print("Orbit list reduction factor", (a+b//N)//total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    check_tail()
    collisions()
    signed()
    lists()
