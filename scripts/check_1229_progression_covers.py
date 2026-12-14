"""Check all sparse-ratio progressions and the sharp six- and four-step bounds.

Uses the orbit census of check_1229_optimal_multipliers.py. That verifier's
--generate option reproduces the underlying census. This checker validates
each progression directly and exhausts the start coordinates for selected
ratios independently, with one big-integer bit per second coordinate.
"""
import gzip
import json
from fractions import Fraction
from math import isqrt
from struct import iter_unpack

from check_1229_optimal_multipliers import (
    ARCHIVE, DATA, FIELD, FLOOR, KNOWN, N, P, Q, R, ROOTS, S, profile,
    require, signed_orbit_table, sumset,
)
from check_1229_projection_classes import GROUP, independently_compute, support_table

STARTS = DATA / "degree-1229-progression-covers.bin.gz"
MASK = (1 << Q)-1
# taps, projected ratio, ordinary counts from k=6, signed counts from k=4
TESTS = [
    ((36, 110, 625), (95, 1601), [2032, 18, 2, 0], [4818, 0]),
    ((85, 782, 933), (1, 2), [1986, 6, 0], [4818, 6, 0]),
    ((128, 466, 576), (1, 255), [1980, 0], [4888, 0]),
    ((2, 6, 15), (95, 44274), [2078, 20, 0], [4970, 0]),
    ((27, 50, 77), (95, 14495), [2034, 4, 0], [4840, 0]),
]


def starts(raw, weight):
    reps, _ = signed_orbit_table(P, Q)
    ratios = [(a, b) for i, a in enumerate(reps) for b in range(1, Q) if raw[i*Q+b]]
    require(len(ratios) == 256511 and sum(sum(raw[i*Q+1:(i+1)*Q])
                                         for i in range(15)) == 319572, "incomplete census")
    records = iter_unpack("<4H", gzip.decompress(STARTS.read_bytes()))
    for (u, v), (t, b, r, e) in zip(ratios, records, strict=True):
        for k, x, y, signed in ((6, t, b, False), (4, r, e, True)):
            cols = [(u*(x+i) % P, (y+i*v) % Q) for i in range(k)]
            if signed:
                cols += [(-a % P, -c % Q) for a, c in cols]
            first, second = zip(*cols)
            if (not min(first) or not min(second) or len(set(first)) != len(cols)
                    or len(set(second)) != len(cols) or any(
                        weight(a, c) for i, a in enumerate(first)
                        for j, c in enumerate(second) if i != j)):
                raise ArithmeticError(f"bad progression at {(u, v, k)}")
    print("Verified ordinary and signed starts for all 256511 surviving classes.", flush=True)


def free_rows(raw):
    # Dilate a Q-bit vector by inserting one zero after each bit. The masks
    # retain alternating blocks of length shift as the shift decreases.
    layers = []
    shift = 1 << ((Q-1).bit_length()-1)
    while shift:
        blocks = (Q+shift-1)//shift
        layers.append((shift, ((1 << (2*shift*blocks))-1)//((1 << shift)+1)))
        shift //= 2
    free = [0]*P
    for i, u in enumerate(signed_orbit_table(P, Q)[0]):
        base = raw[i*Q:(i+1)*Q]
        for sign in (1, -1):
            x = u*sign % P
            row = int("".join("0" if base[j*sign % Q] else "1"
                              for j in range(Q-1, -1, -1)), 2) & ~1
            for _ in range(N):
                require(not free[x], "duplicate row")
                free[x] = row
                # w(2x,2y) = w(x,y). Fold the doubled indices modulo Q.
                for shift, keep in layers:
                    row = (row | (row << shift)) & keep
                row = (row & MASK) | (row >> Q)
                x = 2*x % P
            require(row == free[x], "row period")
    require(all(free[1:]), "missing row")
    return free


def count(free, u, v, k, signed):
    total = 0
    for t in range(1, P-k+1):
        if signed and any((2*t+d) % P == 0 for d in range(2*k-1)):
            continue
        good = MASK
        for j in range(k):
            allowed = MASK
            for i in range(k):
                if i != j:
                    allowed &= free[u*(t+i) % P]
                if signed:
                    allowed &= free[-u*(t+i) % P]
            shift = v*j % Q
            good &= (allowed >> shift) | (allowed << (Q-shift))
            if not good:
                break
        if signed and good:
            for d in range(2*k-1):
                good &= ~(1 << (-d*v*pow(2, -1, Q) % Q))
        total += good.bit_count()
    return total


def exhaust(raw):
    free = free_rows(raw)
    cert = json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())
    generator = int(cert["modulus_hex"], 16)
    supports = set(support_table())
    for taps, (u, v), ordinary, signed in TESTS:
        require((*taps, 0) in supports, "missing ratio")
        field = (1 << N)+1+sum(1 << t for t in taps)
        require(independently_compute(field, GROUP//(P*Q)) ==
                independently_compute(generator, (GROUP//P)*u+(GROUP//Q)*v),
                "wrong signed projection of sparse root")
        for flag, length, target in ((False, 6, ordinary), (True, 4, signed)):
            got = [count(free, u, v, length+i, flag) for i in range(len(target))]
            require(got == target, f"wrong counts at {taps}: {got}")
        print(taps, ordinary, signed, flush=True)


def lifting():
    m = KNOWN*FLOOR
    size = sumset(m, 6)
    epsilon = Fraction(51, 10**9)
    d = ROOTS+1
    require((Fraction(2*FIELD, m*m)+3*(isqrt(FIELD)+1))/size < epsilon**4, "character bound")
    lost = Fraction(1, size)+13*(Fraction(d, FLOOR)+(isqrt(d)+1)*epsilon)
    length = 908*P*Q+8
    cost = length*d
    require(lost < Fraction(3, 100) and cost < min(R, S, FLOOR), "residue budget")
    fixed = (1-Fraction(cost, R))*(1-Fraction(cost, S))/(P*Q)
    for active in range(14):
        size = sumset(KNOWN*FLOOR**max(1, active), 6)
        require(size*(1-lost)*fixed*(1-Fraction(cost, FLOOR))**active > 2**670,
                "insufficient starts")
    print(f"More than 2^670 starts at each pair of small coordinates, length {length}.")


if __name__ == "__main__":
    data = gzip.decompress(ARCHIVE.read_bytes())
    starts(data, profile(data)[0])
    lifting()
    exhaust(data)
