"""Replay the final three direct searches on rational and elliptic curves.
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

CASES = {(189, 630, 693): (2791054, 2), (256, 461, 922): (2793704, 1),
         (136, 683, 819): (2790545, 2)}


def verify(backend):
    span = width(31)
    m = span << 35
    end = 1+STEP*m
    require(span % WHEEL == 0 and span//WHEEL*184320 == 2147328000 and
            end == 1004597056647412580352001 and gcd(end, C) == 1, "rectangle")
    require((end*KNOWN)**10000 > 2**3662105 and gcd(GROUP, 63*461*136*273) == 1,
            "order and transfer")
    for taps, expected in CASES.items():
        x, f = field(taps)
        check_known_order(f)
        if taps[0] == 189:
            p, q = 1+x**3+x**10+x**11, x**19
            h = p**63+x**32*q**63
            require(h.degree() == 1229 and mask_of(h).bit_count() == 355
                    and h.compose_mod(x**63, f) == 0, "rational parameter")
        elif taps[0] == 256:
            b, t = x**461, x**256
            w = ((b+t)*(t**2+t+1).pow_mod(GROUP-1, f)) % f
            require((w**2*(w+1)-b) % f == 0 and
                    (w**2+(t+1)*w+1) % f == 0, "cubic")
        else:
            u, v = x**136, x**273
            require((u**2+(v**3+1)*u+v**3*(v+1)**2) % f == 0 and
                    (u**2*x-v) % f == 0 and (v**8-u*x**2048) % f == 0, "elliptic point")
        if backend:
            controls(backend, taps)
            require(run(backend, taps, 0, 31, 35) == expected, "field search")
        print(taps, end)
    print("Full replay complete." if backend else "Large intervals omitted.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interval", type=Path)
    verify(parser.parse_args().interval)
