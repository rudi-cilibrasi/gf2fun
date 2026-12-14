"""Check three Williams P+1 searches covering cofactor primes outside 1 mod 48.

Use --replay for full trace and product regeneration with GMP-ECM 7.0.5.
Use --controls for two synthetic orders and three known factors of 2^1229-1.
"""
import argparse
import json
from math import gcd
from pathlib import Path

import gmpy2
from flint import fmpz

from check_degree_1229 import PRIMES
from check_1229_quadratic_torus import (
    SMALL, SIEVE, from_transcript, lucas_trace, native_window, positive_controls,
)
from check_1229_semismooth import (
    COFACTOR, STEP, effective_interval, extract_products, product_digest, wheel_primes,
)
from check_1229_small_factor_floor import verify_archive

DATA = Path(__file__).resolve().parents[1]/'data'/'degree-1229-plus-cover.json'
WINDOWS = [(SMALL, 400*10**12), (630*10**12, 1200*10**12)]
BOUND = 1_267_672_796_495_470
COUNT = 48
ROOT = 1 << 615
CLASSES = (-4, -12, 2+ROOT)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def initial(d, modulus=COFACTOR):
    a = 2*(d+1)*pow(d-1, -1, modulus) % modulus
    require(gcd(d*(d-1), modulus) == 1 and
            ((a*a-4)*(d-1)**2-16*d) % modulus == 0, "wrong discriminant")
    return a


def recover_known(ecm):
    # Put back a known prime in each of the three branches. A short interval
    # around the known remaining order is sufficient, even for the 183-bit p.
    for d, i, k in zip(CLASSES, (0, 3, 2), (88, 2*3*11*43*28163, 2), strict=True):
        p = PRIMES[i]
        r, rem = divmod(p+1, k)
        require(not rem and fmpz(p).is_prime() and fmpz(r).is_prime() and
                gmpy2.jacobi(d, p) == -1, "wrong control parameters")
        modulus = p*COFACTOR
        trace = int(gmpy2.lucasv_mod(initial(d, modulus), 1, k, modulus))
        require(gcd(trace-2, modulus) == 1 and gmpy2.lucasv_mod(trace, 1, r, p) == 2,
                "wrong control order")
        out = native_window(ecm, modulus, trace, r-100, r+100).stdout
        require(f'Factor found in step 2: {p}\n' in out and
                any(gcd(z, modulus) == p for z in extract_products(out)),
                "did not recover the control factor")
        print(f"Recovered the known {p.bit_length()}-bit control factor.")


def check_row(pair, d, args):
    require(len(pair) == len(WINDOWS), "missing interval")
    start = initial(d)
    trace = int(pair[0]['trace'])
    require(0 <= trace < COFACTOR
            and gcd(trace-2, COFACTOR) == 1, "invalid trace or stage-one gcd")
    if args.replay:
        require(lucas_trace(start) == trace, "Lucas trace mismatch")
    end = SMALL
    for row, (left, right) in zip(pair, WINDOWS, strict=True):
        require(int(row['cofactor']) == COFACTOR and int(row['trace']) == trace,
                "inconsistent input")
        params = row['parameters']
        low, high = effective_interval(*params)
        require(row['effective'] == [low, high] and low <= left < right <= high
                and low <= end+1 and max(wheel_primes(params[0])) <= SMALL,
                "incomplete coverage")
        products = list(map(int, row['products']))
        require(len(products) == params[3] > 0 and product_digest(products) == row['sha256']
                and all(0 < p < COFACTOR and gcd(p, COFACTOR) == 1 for p in products),
                "missing or nonunit product")
        if args.replay:
            run = native_window(args.ecm, COFACTOR, trace, left, right, memory=3200)
            run.check_returncode()
            require(from_transcript(run.stdout, trace) == row, "stage-two replay mismatch")
        end = high
    require(end == BOUND and sum(len(row["products"]) for row in pair) == COUNT,
            "wrong endpoint or product count")
    return end


def check_cover():
    require((ROOT**2-2) % COFACTOR == 0 and COFACTOR % 48 == 31, "wrong cofactor")
    require((SMALL+1)**47 <= COFACTOR+1 < (SMALL+1)**48, "wrong valuation bound")
    for r in range(48):
        if gcd(r, 6) != 1 or r%8 not in (1,7):
            continue
        # The third discriminant is the square of a primitive 16th root trace.
        require(r*r % 48 == 1, "unexpected square class")
        covered = r%4 == 3 or r%3 == 2 or r%16 == 9
        require(covered == (r != 1), "incomplete congruence cover")
    floor = verify_archive()
    limit = (floor-1+STEP)*24
    require(48//gcd(48, STEP) == 24 and (floor-1) % STEP == 0 and
            (floor-1)//STEP > 3, "invalid exceptional progression")
    require(limit == 7357747248531030950448 and limit < 2**73
            and limit**13 > COFACTOR, "wrong small-prime threshold")
    return limit


def verify_plus(args):
    limit = check_cover()
    rows = json.loads(DATA.read_text())
    bound = min(check_row(row, d, args) for row, d in zip(rows, CLASSES, strict=True))
    require(len({pair[0]['trace'] for pair in rows}) == 3, "duplicate traces")
    return limit, bound


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ecm', default='ecm')
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--controls', action='store_true')
    args = parser.parse_args()
    limit, bound = verify_plus(args)
    if args.controls or args.replay:
        positive_controls(args.ecm)
        recover_known(args.ecm)
    print(f"Outside 1 mod 48 the rough part of p+1 exceeds {bound} at cutoff {SMALL}.")
    print(f"For p <= {limit} this holds without exceptions at cutoff {SIEVE}.")


if __name__ == '__main__':
    main()
