"""Check the fifth rectangle for each exceptional reciprocal pair.

Pass --backend with the compiled check_1229_order_interval_relations.cpp
to replay all eleven searches and their controls. Add --also-previous
to repeat the preceding 44 rectangles as well.
"""
import argparse
from pathlib import Path

from check_1229_fourier_cancellation import audit
from check_1229_uniform_order_348 import (
    B, DATA, END as START, FLOOR, KNOWN, N, P, PRIMES, Q, WHEEL,
    controls, intervals, model_inputs, records, require, run, width,
)

TABLE = DATA / "degree-1229-uniform-order-349.csv"
STEPS = {P: 34, Q: 35}


def bound(prime):
    end = START + (width(B) << STEPS[prime])
    return KNOWN//prime * (1+2*N*end)


def verify(backend, previous):
    intervals(backend if previous else None, previous)
    require(START % WHEEL == 0 and START == 67839778957452902400 and B == 29,
            "wrong interval start")
    total = equal = 0
    for (taps, mask), row in zip(model_inputs("exceptions"), records(TABLE), strict=True):
        j = STEPS[PRIMES[mask-1]]
        require(row[:-2] == (*taps, START, B, j), "incorrect rectangle")
        require(0 <= row[-1] <= row[-2] <= 2**j, "inconsistent counts")
        total += row[-2]
        equal += row[-1]
        if backend:
            controls(backend, taps)
            got = run(backend, taps, START, B, j)
            require(got == row[-2:], "replay mismatch")
            print(taps, got, flush=True)
    require((total, equal) == (23710470, 11), "wrong totals")
    print("New Bloom positives and equal fingerprints", total, equal)
    require(KNOWN*FLOOR > bound(Q) > bound(P) > 2**349, "wrong lower bound")
    audit(bound(P), 1, 23)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path)
    parser.add_argument("--also-previous", action="store_true")
    args = parser.parse_args()
    if args.also_previous and not args.backend:
        parser.error("--also-previous needs --backend")
    verify(args.backend, args.also_previous)
