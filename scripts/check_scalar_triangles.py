"""Classify the even scalar degrees left by the translated-product bound."""
from itertools import combinations
from math import gcd
import os
from pathlib import Path
import shlex
from subprocess import run
from tempfile import TemporaryDirectory

from check_cubed_parity import X, polynomial, reciprocal
from check_dyadic_scalar_lifts import lift_support

# (scalar degree, order): (partners, supports, dyadic lifts, other splits)
TABLE = {(2, 3): (6, 2178, 14, 2), (4, 15): (10, 8232, 6, 0),
         (6, 63): (8, 5389, 0, 0), (8, 85): (30, 67254, 0, 0),
         (12, 273): (38, 9608, 0, 0)}
EXCEPTION = (0, 1, 3, 8, 10)


def is_lift(support, s, t, order):
    if len(support) != 5 or s not in (2, 4):
        return False
    for c in support:
        for e, f in combinations([i-c for i in support if i != c], 2):
            if (e-f)%order or gcd(e, order) != 1:
                continue
            if lift_support(e, f, s) == support:
                low = min(0, e, f)
                base = polynomial([-low, e-low, f-low])
                assert base.degree() == t and base.is_irreducible()
                return True
    return False


def direct():
    # Independent test in every degree twice an odd prime through 62.
    candidates = irreducibles = splits = 0
    for q in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        n = 2*q
        for k in (1, 3):
            for taps in combinations(range(1, n), k):
                w = (0, *taps, n)
                candidates += 1
                f = polynomial(w)
                if not f.is_irreducible():
                    continue
                irreducibles += 1
                split = X.pow_mod(3*((1 << q)-1), f) == 1
                classified = w in (EXCEPTION, reciprocal(EXCEPTION)) or is_lift(w, 2, q, 3)
                assert split == classified, w
                splits += split
    assert (candidates, irreducibles, splits) == (96982, 6836, 32)
    print("Direct census", candidates, irreducibles, splits)


def verify(binary):
    exceptions = set()
    for (s, order), expected in TABLE.items():
        cases = tested = lifts = other = 0
        for t in range(s+1, (s+1)**3//s+1):
            if gcd(s,t) > 1 or (s*t < 3*order and (s,t) != (2,3)):
                continue
            proc = run([binary, str(s), str(t), str(order)], capture_output=True,
                       text=True, check=True, env=dict(os.environ, GF2_SHOW_SPLITS="1"))
            _, count, _, _, _, num = map(int, proc.stdout.split())
            supports = {tuple(map(int, line.split())) for line in proc.stderr.splitlines()}
            assert num == len(supports)
            cases += 1
            tested += count
            for w in supports:
                assert len(w) == 5 and gcd(*w) == 1 and w[0] == 0 and w[-1] == s*t
                assert reciprocal(w) in supports
                f = polynomial(w)
                assert f.is_irreducible()
                if is_lift(w, s, t, order):
                    lifts += 1
                else:
                    assert (s,t) == (2,5)
                    assert X**93 % f == 1 and X**31 % f != 1 and X**3 % f != 1
                    exceptions.add(w)
                    other += 1
        assert (cases, tested, lifts, other) == expected
        print(s, order, cases, tested, lifts, other)
    assert exceptions == {EXCEPTION, reciprocal(EXCEPTION)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    source = Path(__file__).with_name("check_scalar_pair_products.cpp")
    with TemporaryDirectory() as tmp:
        binary = str(Path(tmp)/"pairs")
        run([os.getenv("CXX", "g++"), "-std=c++17", "-O3", "-fopenmp",
             *shlex.split(os.getenv("CXXFLAGS", "")), str(source), "-o", binary,
             *shlex.split(os.getenv("LDFLAGS", "")),
             *shlex.split(os.getenv("NTL_LIBS", "-lntl -lgf2x -lgmp"))], check=True)
        verify(binary)
    direct()
