"""Replay two projected order searches for the shift-six curves.
Supply --interval with a build of check_1229_order_interval_relations.cpp.
"""
import argparse
from math import gcd
from pathlib import Path

from check_1229_arbitrary_return import field
from check_1229_ranked import C, GROUP, KNOWN, STEP, require
from check_1229_uniform_order import controls, run, width, WHEEL
from check_degree_1229 import check_known_order
from period_coordinate import mask_of

CASES = {(189, 646, 914): (2794418, 2), (126, 662, 1040): (2790539, 4)}


def verify(backend):
    span = width(31)
    m = span << 35
    end = 1+STEP*m
    require(span % WHEEL == 0 and span//WHEEL*184320 == 2147328000 and
            end == 1004597056647412580352001 and gcd(end, C) == 1, "rectangle")
    require((end*KNOWN)**10000 > 2**3662105 and gcd(GROUP, 63*457) == 1,
            "order and transfer")
    for taps, expected in CASES.items():
        x, f = field(taps)
        check_known_order(f)
        u = x**63
        if taps[0] == 189:
            v = x.pow_mod(GROUP-457, f)
            require(((1+u**3)*v**2+u**3*v+1+u**5) % f == 0, "elliptic point")
        else:
            p, q = 1+x**2, x**10+x**16+x**19
            h = p**63+x**32*q**63
            require(h.degree() == 1229 and mask_of(h).bit_count() == 173
                    and h.compose_mod(u, f) == 0, "parameter")
        if backend:
            controls(backend, taps)
            require(run(backend, taps, 0, 31, 35) == expected, "field search")
        print(taps, end)
    print("Full replay complete." if backend else "Large intervals omitted.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interval", type=Path)
    verify(parser.parse_args().interval)
