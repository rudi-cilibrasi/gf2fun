"""Replay the q=64 height-19 separated rational Frobenius models.

Build the C++17 backend with -O3 and pass its path. Add --all-fibres to
factor all 804 binary nineteenth-power cosets on every monomial model.
"""
import argparse
from collections import Counter
from math import gcd
from pathlib import Path
import subprocess

from check_1229_frobenius_height import read_supports
from check_factor_base import modulus, polynomial

# F(Y)=A(X)/B(X), Y=X^64. Binary coefficient masks, constant bit first.
# After reducing both fractions the left chart with denominator 1 is unique
# up to adding 1; take its zero-constant representative.
MODELS = {
    (2, 4, 781):      (0x81000, 0x15, 0x2000, 127),
    (2, 4, 1101):     (0xa0000, 0x15, 0x2000, 127),
    (2, 6, 15):       (0x80000, 0x8045, 0x2000, 31),
    (2, 141, 909):    (0x84004, 0x5, 0x2000, 127),
    (2, 1214, 1221):  (0x80000, 0x14, 0x8081, 31),
    (3, 5, 1218):     (0x80000, 0x29, 0x2004, 127),
    (3, 1211, 1214):  (0x80000, 0x120, 0x40009, 3),
    (4, 6, 19):       (0x80000, 0x80051, 0x2000, 1),
    (5, 6, 1221):     (0x80000, 0x61, 0x2020, 127),
    (6, 10, 1210):    (0x80000, 0x11040, 0x80001, 1),
    (6, 1212, 1214):  (0x80000, 0x410, 0x20005, 7),
    (7, 18, 589):     (0x80200, 0x40081, 0x2000, 3),
    (8, 1210, 1213):  (0x80000, 0x4040, 0x80009, 1),
    (10, 14, 525):    (0x80100, 0x4401, 0x2000, 63),
    (13, 18, 1037):   (0x90000, 0x42001, 0x2000, 3),
}
# Counts with maximum compact relative factor degree at most 1, 2, 3.
FIBRES = {
    (2, 6, 15): (0, 0, 6), (2, 1214, 1221): (0, 2, 6),
    (3, 5, 1218): (0, 3, 18), (3, 1211, 1214): (0, 0, 2),
    (4, 6, 19): (0, 1, 2), (5, 6, 1221): (0, 2, 20),
    (6, 10, 1210): (0, 0, 0), (6, 1212, 1214): (0, 0, 1),
    (8, 1210, 1213): (0, 1, 3),
}
X = polynomial(2)


def mask(poly):
    return sum(int(c) << i for i, c in enumerate(poly))


def reduce_pair(a, b):
    a, b = polynomial(a), polynomial(b)
    common = a.gcd(b)
    return mask(a // common), mask(b // common)


def images(a, b):
    return ((a, b), (b, a), (a ^ b, b), (b, a ^ b), (a, a ^ b), (a ^ b, a))


def census(backend):
    supports = read_supports()
    payload = ''.join(f'{a} {b} {c}\n' for a, b, c in supports)
    lines = subprocess.run([str(backend)], input=payload, text=True,
                           capture_output=True, check=True).stdout.splitlines()
    assert lines.pop() == 'TOTAL 319583' and len(lines) == 779
    hits = set()
    for line in lines:
        a, b, c, f, p, q, u, v = map(int, line.split())
        taps = a, b, c
        assert (taps, f) not in hits and 0 < f < 128
        hits.add((taps, f))
        modulus_row = modulus(1229, taps)
        assert (polynomial(p).compose(X**64)*polynomial(u)
                + polynomial(q).compose(X**64)*polynomial(v)) == modulus_row*polynomial(f)
        # The same postcomposition acts on p/q and v/u.
        pair = zip(images(*reduce_pair(p, q)), images(*reduce_pair(v, u)))
        expected, numerator, denominator, _ = MODELS[taps]
        assert ((expected, 1), (numerator, denominator)) in pair
    assert Counter(row for row, f in hits) == {t: v[3] for t, v in MODELS.items()}
    for taps, (left, a, b, count) in MODELS.items():
        f = modulus(1229, taps)
        base, rem = divmod(polynomial(left).compose(X**64)*polynomial(b) + polynomial(a), f)
        assert not rem
        span = 20 - (max(a, b).bit_length() - 1)
        assert count == (1 << span) - 1
        assert {f0 for t, f0 in hits if t == taps} == {
            mask(polynomial(h)*base) for h in range(1, 1 << span)}

    print('319583 reciprocal pairs, 779 qualifying multiples, 15 reduced models.')


def homogeneous(f, a, b):
    result, power = polynomial(0), polynomial(1)
    for i in range(f.degree(), -1, -1):
        result = result*a + power*int(f[i])
        power *= b
    return result


def factors(f):
    return sorted((mask(p), e) for p, e in f.factor()[1])


def seroussi():
    taps = (2, 6, 15)
    _, a, b, _ = MODELS[taps]
    f = polynomial(0x67)
    source, target = f.compose(X**19), homogeneous(f, polynomial(a), polynomial(b))
    left = (0x6d, 0x41d0f, 0x51715, 0x5f9e3, 0x667bb, 0x7a851, 0x7d3bf)
    right = (0x1e43f49f7f, 0x7e93440cac69b3)
    assert factors(f) == [(0x67, 1)]
    assert factors(source) == [(p, 1) for p in left]
    assert factors(target) == [(p, 1) for p in right]
    assert all(18 % (p.bit_length()-1) == 0 for p in left)
    assert [p.bit_length()-1 for p in right] == [36, 54]
    F = modulus(1229, taps)
    powered = source.pow_mod(64, F)
    assert (X.pow_mod(78, F)*powered - target) % F == 0
    group = (1 << 1229) - 1
    g, inv, _ = powered.xgcd(F)
    assert g == 1
    quotient = (target*inv) % F
    assert quotient.pow_mod(pow(78, -1, group), F) == X
    print('Seroussi identity checked at r, including r^78, seven binary source factors and both compact factors.')


def all_fibres():
    power = ((1 << 18)-1)//19
    seeds = (X**power + 1).factor()[1]
    assert len(seeds) == 804 and sum(p.degree()*e for p, e in seeds) == power
    assert all(e == 1 and not (X.pow_mod(1 << 18, p)-X) % p for p, e in seeds)
    for taps, counts in FIBRES.items():
        left, a, b, _ = MODELS[taps]
        assert left == 1 << 19
        a, b = polynomial(a), polynomial(b)
        histogram = Counter()
        for f, _ in seeds:
            target = homogeneous(f, a, b)
            relative = [p.degree()//gcd(p.degree(), 18) for p, e in target.factor()[1]]
            histogram[max(relative, default=1)] += 1
        assert tuple(sum(v for d, v in histogram.items() if d <= h) for h in (1, 2, 3)) == counts
    assert set(FIBRES) == {t for t, row in MODELS.items() if row[0] == 1 << 19}
    print('All nine sets of 804 Kummer fibres verified.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path)
    parser.add_argument('--all-fibres', action='store_true')
    args = parser.parse_args()
    census(args.backend.resolve())
    seroussi()
    if args.all_fibres:
        all_fibres()
