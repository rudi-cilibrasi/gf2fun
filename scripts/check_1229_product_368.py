"""Check the Product bound. Supply --interval with the compiled
check_1229_order_interval_relations.cpp for full replay.
"""
import argparse
from math import gcd
from pathlib import Path

from check_1229_arbitrary_return import field
from check_1229_ranked import C, KNOWN, STEP, require
from check_1229_uniform_order import WHEEL, controls, run, width
from check_degree_1229 import check_known_order


def verify(backend):
    taps = (27, 50, 77)
    check_known_order(field(taps)[1])
    start = 510846252767395184640
    require(STEP == 2458 and 1+STEP*start == 1255660089302257363845121,
            "previous bound")
    for bits, j, kept, counts in [(31, 36, 2147328000, (5583133, 5)),
                                  (30, 34, 1073664000, (1394796, 0))]:
        span = width(bits)
        require(start % WHEEL == 0 and span % WHEEL == 0 and
                span//WHEEL*184320 == kept, "wheel")
        if backend:
            controls(backend, taps)
            require(run(backend, taps, start, bits, j) == counts, "rectangle")
        start += span << j
        require(gcd(C, 1+STEP*start) == 1, "endpoint")
        print(bits, j, span, start, 1+STEP*start)
    require(1+STEP*start == 3516003466758935669637121 and
            (KNOWN*(1+STEP*start))**1000 > 2**368017, "Product bound")
    print("Full replay complete." if backend else "Full replay omitted.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interval", type=Path)
    verify(parser.parse_args().interval)
