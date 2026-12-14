"""Verify scalar subgroup exclusions with short Frobenius equations. Requires NTL."""
import argparse
import os
from pathlib import Path
import shlex
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from check_coprime_scalar_orders import smallest_factors, distinct_primes
from check_scalar_order_bound import possible_scalars, primes_through, plane_degree


def orbit(i):
    if i%3 == 0:
        return 2*i
    return (3 if i%2 == 0 else 6)*i


def rows(text):
    return [tuple(map(int, s.split())) for s in text.splitlines()]


def degrees(binary, candidates, exact=False):
    cmd = [binary, "--exact"] if exact else [binary]
    data = "".join("%d %d %d %d\n" % row for row in candidates)
    result = rows(check_output(cmd, input=data, text=True))
    assert sorted((i, m) for i, m, g in result) == sorted(x[:2] for x in candidates)
    return {(i, m): g for i, m, g in result}


def verify(binary, prime, general, sample):
    assert len(set(r[:2] for r in prime)) == len(prime)
    assert len(prime) == (84 if sample else 3014)
    assert len(general) == (3870 if sample else 162475)
    assert len(set(r[:2] for r in general)) == len(general)
    # Independent enumeration of the initial interval without sieve shortcuts.
    reference = [(p, m) for p in primes_through(10000)
                 for m in possible_scalars(p) if m < 2*p*p]
    assert sorted((i, m) for i, m, _, _ in prime if i <= 10000) == reference
    assert sorted((i, m) for i, m, _, _ in prime if i <= 5) == [(3, 7), (5, 31)]
    selected = []
    for i, m, a, b in prime:
        assert 3*i*i <= 4*m < 8*i*i and pow(2, i, m) == 1
        if i > 5 and (a if a > 0 else -2*a) >= orbit(i):
            selected.append((i, m, a, b))
    assert len(selected) == (2 if sample else 114)
    print("Prime degrees:", len(prime), "orders,", len(selected), "gcd checks")
    g = degrees(binary, selected)
    assert all(0 <= degree < orbit(i) for (i, m), degree in g.items())
    for i, m, a, b in general:
        assert 13 <= i <= 10000 and 3*i*i <= 4*m < 8*i*i and pow(2,i,m) == 1
        assert all((t if t > 0 else -2*t) >= orbit(i) for t in (a, b))
    g = degrees(binary, general)
    remaining = [row for row in general if g[row[:2]] >= orbit(row[0])]
    print("General degrees:", len(general), "gcd checks,", len(remaining), "subgroup checks")
    assert len(remaining) == (177 if sample else 1233)
    values = degrees(binary, remaining, exact=True)
    assert all(v == 0 for v in values.values())
    # Positive controls from the earlier small-degree table.
    controls = [row for row in prime if row[0] <= 5]
    assert degrees(binary, controls, exact=True) == {(3,7): 6, (5,31): 30}
    for i, m, a, b in sorted(remaining, key=lambda row: row[1])[:10]:
        # Compare the exact test to inclusion-exclusion for a few small orders.
        table = smallest_factors(m)
        terms = {m: 1}
        for p in distinct_primes(m, table):
            terms.update({x//p: -sign for x, sign in terms.items()})
        def count(x):
            if x == 1:
                return 0
            if x & (x+1) == 0:
                return x-1
            d = next(t for t in range(1, i+1) if pow(2,t,x) == 1)
            return plane_degree(d,x)
        assert sum(sign*count(x) for x, sign in terms.items()) == 0


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true",
                        help="check primes through 10000 and general degrees through 1000")
    sample = parser.parse_args().sample
    source = Path(__file__).resolve()
    compiler = [os.getenv("CXX", "g++"), "-O3", "-std=c++17", "-fopenmp",
                *shlex.split(os.getenv("CXXFLAGS", ""))]
    with TemporaryDirectory() as tmp:
        sieve, binary = [str(Path(tmp)/name) for name in ("sieve", "gcd")]
        run([*compiler, str(source.with_suffix(".cpp")), "-o", sieve], check=True)
        run([*compiler, str(source.with_name("check_scalar_diamond_gcd.cpp")), "-o", binary,
             *shlex.split(os.getenv("LDFLAGS", "")),
             *shlex.split(os.getenv("NTL_LIBS", "-lntl -lgf2x -lgmp"))], check=True)
        prime = rows(check_output([sieve, "10000" if sample else "1000000"], text=True))
        general = rows(check_output([sieve, "--general", "1000" if sample else "10000"],
                                    text=True))
        verify(binary, prime, general, sample)


if __name__ == "__main__":
    main()
