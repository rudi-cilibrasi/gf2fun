"""Reproduce the seven-fifths order census, including composite orders."""

from math import gcd
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory


def remainder(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length() - g.bit_length())
    return f


def poly_gcd(f, g):
    while g:
        f, g = g, remainder(f, g)
    return f


def quotient(f, g):
    q = 0
    while f.bit_length() >= g.bit_length():
        shift = f.bit_length() - g.bit_length()
        q |= 1 << shift
        f ^= g << shift
    assert f == 0
    return q


def split(r, n):
    # Remove roots of every proper divisor order from X^r + 1.
    full = (1 << r) | 1
    for d in range(1, r):
        if r % d == 0:
            full = quotient(full, poly_gcd(full, (1 << d) | 1))
    pieces = [full]
    # Trace takes only 0 and 1 at these roots. All factors have degree n.
    for a in range(1, r, 2):
        if all(f.bit_length() == n+1 for f in pieces):
            break
        trace = 0
        j = a
        for _ in range(n):
            trace ^= 1 << j
            j = (2*j) % r
        new = []
        for f in pieces:
            g = poly_gcd(f, trace)
            if g not in (1, f):
                new.extend((g, quotient(f, g)))
            else:
                new.append(f)
        pieces = new
    assert all(f.bit_length() == n+1 for f in pieces)
    assert len(pieces) * n == sum(gcd(a,r) == 1 for a in range(r))
    return pieces


def census():
    source = Path(__file__).with_suffix(".cpp")
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "spacing"
        run(["g++", "-O3", "-std=c++17", "-fopenmp", str(source), "-o", str(binary)], check=True)
        rows = check_output([str(binary)], text=True).splitlines()
    candidates = [tuple(map(int, line.split())) for line in rows]
    assert candidates == [
        (5, 4), (17, 8), (23, 11), (55, 20), (57, 18), (87, 28),
        (281, 70), (287, 60), (1099, 156), (1553, 194), (1609, 201),
    ]
    hits = []
    minima = []
    for r, n in candidates:
        assert next(j for j in range(1, r) if pow(2, j, r) == 1) == n
        factors = split(r, n)
        minima.append(min(f.bit_count() for f in factors))
        for f in factors:
            if f.bit_count() == 5:
                hits.append((r, [i for i in range(n+1) if (f >> i) & 1]))
    assert minima == [5, 5, 7, 13, 9, 19, 33, 31, 55, 77, 93]
    assert hits == [(5, [0, 1, 2, 3, 4]), (17, [0, 3, 4, 5, 8])]
    assert 19306**7 <= 10**30 < 19307**7
    print("Minimum weights", minima)
    print("Order and support", hits)


if __name__ == "__main__":
    census()
