"""Check direct order bounds on the minimum rational cases at shifts 6 and 11.
Use --interval with a build of check_1229_order_interval_relations.cpp to
repeat both large interval searches.
"""
import argparse
from math import gcd
from pathlib import Path

from check_1229_arbitrary_return import field
from check_1229_ranked import C, GROUP, KNOWN, STEP, require
from check_1229_uniform_order import WHEEL, controls, run, width
from check_degree_1229 import check_known_order

CASES = {
    (260, 583, 646): ((323, 260, 8, 512), (2792669, 3)),
    (234, 644, 878): ((117, 644, 1, 2048), (2788538, 0)),
}


def verify(backend):
    span = width(31)
    count = span << 35
    end = 1+STEP*count
    require(STEP == 2458 and span == 11894883000 and span % WHEEL == 0
            and span//WHEEL*184320 == 2147328000, "wheel")
    require(count == 408705067797970944000 and end == 1004597056647412580352001
            and gcd(C, end) == 1 and (KNOWN*end)**10000 > 2**3662105, "endpoint")
    require(C < end**12 and STEP*count < 2**86, "projected order")
    for taps, (powers, expected) in CASES.items():
        x, f = field(taps)
        check_known_order(f)
        require(all(gcd(a, GROUP) == 1 for a in powers), "order transfer")
        t, z, r, y = [x.pow_mod(a, f) for a in powers]
        if taps[0] == 260:
            require((z*(1+t+t**3)+1+t**2) % f == 0 and
                    (r*t**4+z**5) % f == 0 and (y*z**3+t**4) % f == 0, "shift 6")
        else:
            require((z*(1+t**2+t**5)+1+t**2) % f == 0 and
                    (r*t**11+z**2) % f == 0 and (y+t**12*z) % f == 0, "shift 11")
        if backend:
            controls(backend, taps)
            require(run(backend, taps, 0, 31, 35) == expected, "interval")
        print(taps, powers, end)
    print("Full replay complete." if backend else "Large intervals omitted.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interval", type=Path)
    verify(parser.parse_args().interval)
