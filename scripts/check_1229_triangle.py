"""Exact weighted character and orbit bounds, and a two-candidate field test.

Run with the compiled check_1229_triangle.cpp as positional argument.
--size M takes a signed orbit size, without the factor 2458.
"""
import argparse
from pathlib import Path
import subprocess

from flint import fmpz

from check_1229_arbitrary_return import field
from check_1229_ranked import C, GROUP, J, KNOWN, PRIMES, STEP, require
from check_degree_1229 import check_known_order

X, Y = 2**48, 2**29
SMALL = 97102924496202464633896200
LARGE = 1458117306332600834340923245


def bounds(raw):
    a, b, c, d, s, *values = map(int, raw.split())
    require((a, b, c, d) == (28192750, 8731188863470, 7357074544482779,
                             1209103301781192608152518487), "prime counts and sums")
    require(s == 20052339097893766461372585390 and len(values) == X//Y and
            Y*Y > X and X < J, "weighted sum")
    f = [0]+values
    require(f[1] == 143349957094504 and all(0 < f[i] <= X//i for i in range(1, len(f))),
            "smooth counts")
    loss = X*(X-f[1])-s
    u, v = (X-1-(k*loss+X-1)//X for k in (4, 3))
    require((u, v) == (13935775866180, 80820576077298) and
            2*SMALL == u*u and X//4 < v < J, "character cutoffs")
    require(2**86 < SMALL < 2**90 < LARGE < v*v and STEP == 2458, "thresholds")

    mu = [0, 1]+[0]*1023
    for i in range(1, 1025):
        for k in range(2*i, 1025, i):
            mu[k] -= mu[i]

    def pairs(i, j):
        return sum(mu[k]*f[i*k]*f[j*k] for k in range(1, 1025))

    corners = [(4, 13), (5, 8), (6, 7), (7, 6), (8, 5), (13, 4)]
    require(all(i >= 4 and j >= 4 and X*X*(i+j) <= 4*i*j*v*v for i, j in corners),
            "cross sums")
    total = pairs(4, 4)
    for k, (i, j) in enumerate(corners):
        total += pairs(i, j)
        if k:
            total -= pairs(i, corners[k-1][1])
    require(total-2*(X//4)**2//1024 == LARGE, "coprime pair count")
    require(1+STEP*1430432655312829808640 == 3516003466758935669637121 < SMALL,
            "Product orbit")
    print("Exact character thresholds", u, v, "orbit thresholds", SMALL, LARGE)


def test(w, f, size, multiple=C, *, allow_second=None):
    """Check the two candidates with one powering, allowing an artificial test case."""
    h = STEP*size
    require(0 < h < LARGE and w != 1, "input range")
    if allow_second is None:
        allow_second = h >= SMALL
    value = w.pow_mod(h+1, f)
    if value == 1:
        p = h+1
    elif allow_second and value*value % f == w:
        p = 2*h+1
    else:
        raise ValueError("neither candidate works")
    require(multiple % p == 0 and fmpz(p).is_prime(), "candidate must be a prime divisor")
    return p


def controls():
    x, f = field((27, 50, 77))
    check_known_order(f)
    p = PRIMES[2]
    w = x.pow_mod(GROUP//p, f)
    size = (p-1)//STEP
    require(size % 2 == 0 and test(w, f, size, GROUP) == p and
            test(w, f, size//2, GROUP, allow_second=True) == p, "two branches")
    try:
        test(w, f, size-1, GROUP, allow_second=True)
    except ValueError:
        print("Two candidate tests and negative control passed.")
        return
    raise ArithmeticError("wrong order accepted")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--size", type=int)
    parser.add_argument("--taps", nargs=3, type=int, default=(27, 50, 77))
    args = parser.parse_args()
    bounds(subprocess.check_output([args.backend.resolve()], text=True))
    controls()
    if args.size is not None:
        x, f = field(args.taps)
        check_known_order(f)
        p = test(x.pow_mod(KNOWN, f), f, args.size)
        print("Verified root order", KNOWN*p)
