"""Bound projected joint orbits and test a supplied orbit size in degree 1229.

Pass --smooth the executable built from check_1229_smooth_orbit.cpp.
Use --interval to replay the three direct searches. A size input is optional.
"""
import argparse
from math import gcd
from pathlib import Path
import subprocess
import sys

from flint import fmpz

from check_1229_ranked import C, J, KNOWN, STEP, require
from check_degree_1229 import GROUP, PRIMES, check_known_order
from check_factor_base import irreducible, modulus, polynomial

TAPS = [(293, 343, 786), (295, 418, 762), (314, 355, 396)]
Y = 2**21
N = Y**2
BOUND = 1039097116609659320166979
WIDTH = 1021020*(2**29//184320)
END = 1+STEP*WIDTH*2**32


def counts(backend):
    raw = subprocess.check_output([backend.resolve()], text=True)
    a, b, *values = map(int, raw.split())
    require((a, b) == (155611, 156661034233) and len(values) == 52*1024, "grid")
    smooth = [0]+values
    require(all(0 < smooth[i] <= N//i for i in range(1, len(smooth))), "smooth counts")
    mu = [0, 1]+[0]*1023
    for i in range(1, 1025):
        for j in range(2*i, 1025, i):
            mu[j] -= mu[i]
    v = [0]
    for i in range(1, 53):
        x = N//i
        total = sum(mu[j]*smooth[i*j]**2 for j in range(1, 1025))
        v.append(total-(x*x+1023)//1024)
    require(v[1] == BOUND and min(v[1:5]) > 2**76 and min(v[1:]) > 0, "thresholds")
    require((N//52)**2 < J and N**2 < J**2 and Y < J, "prime range")
    require((N//25)**2 < END and v[25]//STEP == 1316412187110822333, "direct orbits")
    require(v[52]//STEP == 347782302758775044, "all orbits")
    for start, cap in [(2, 63), (5, 20)]:
        require(max(((N//(i-1))**2-1)//v[i] for i in range(start, 53)) == cap,
                "index cap")
    require((KNOWN*BOUND)**1000 > 2**366259, "large orbit")
    print("Smooth fraction bounds verified. Index caps 63 and 20.")


def direct(backend):
    require(C*KNOWN == GROUP and STEP == 2458 and gcd(C, KNOWN) == 1, "field")
    require(WIDTH == 2973210240 and END == 31388268551043620536321
            and gcd(END, C) == 1 and (KNOWN*END)**1000 > 2**361210, "interval")
    for taps in TAPS:
        f = modulus(1229, taps)
        require(irreducible(f), "reducible")
        check_known_order(f)
        if backend:
            script = Path(__file__).with_name("check_1229_order_interval_relations.py")
            subprocess.run([sys.executable, script, backend, "--baby-bits", "29",
                            "--giant-bits", "32", "--taps", *map(str, taps)], check=True)
    print("Three direct searches replayed." if backend else "Direct interval replay omitted.")


def candidates(size):
    h = STEP*size
    require(0 < h < BOUND, "orbit size outside the small range")
    cap = 20 if h <= 2**76 else 63
    return [1+c*h for c in range(1, cap+1)]


def projected_order(w, f, size, multiple):
    require(w != 1, "trivial projection")
    for p in candidates(size):
        if multiple % p == 0 and fmpz(p).is_prime() and w.pow_mod(p, f) == 1:
            return p
    raise ValueError("no order for the proposed orbit size")


def control():
    p = PRIMES[2]
    q = 357444374852926367
    require(p-1 == STEP*12*q and fmpz(q).is_prime(), "control factorization")
    require(all(pow(7, (p-1)//r, p) != 1 for r in (2, 3, 1229, q)), "generator")
    f = modulus(1229, TAPS[0])
    w = polynomial(2).pow_mod(GROUP//p, f)
    require(projected_order(w, f, (p-1)//STEP, GROUP) == p, "control recovery")
    require(len(candidates(2**76//STEP)) == 20 and
            len(candidates(2**76//STEP+1)) == 63, "cutoff")


def recover(taps, size):
    require(0 < taps[0] < taps[1] < taps[2] < 1229, "taps")
    f = modulus(1229, taps)
    require(irreducible(f), "reducible")
    check_known_order(f)
    w = polynomial(2).pow_mod(KNOWN, f)
    return KNOWN*projected_order(w, f, size, C)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--smooth", type=Path, required=True)
    parser.add_argument("--interval", type=Path)
    parser.add_argument("--size", type=int)
    parser.add_argument("--taps", type=int, nargs=3, default=TAPS[0])
    args = parser.parse_args()
    counts(args.smooth)
    direct(args.interval)
    control()
    if args.size is not None:
        print("Verified root order", recover(args.taps, args.size))


if __name__ == "__main__":
    main()
