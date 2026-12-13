"""Verify extra quartic reductions, then recompute the two signed supports.

Use the same --eleven and --fifteen exports as check_1229_quartic_cascade.py.
Requires python-flint, NumPy, SymPy and a C++17 compiler with OpenMP.
"""
import argparse
from collections import Counter
import gzip
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import numpy as np

from check_1229_quartic_cascade import census, query, support
from check_1229_seroussi_large_places import read_model, unpack

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data" / "degree-1229-quartic-stops.txt.gz"


def verify(exe):
    _, field, sc, _, _ = read_model()
    ring = field.context()
    x = ring.gen()
    u = sc[6]
    h = x*x+x+sc[246]
    w = x*h+u
    stops, partners = [], []
    counts = Counter()
    sampled = set()
    for line in gzip.decompress(DATA.read_bytes()).splitlines():
        degree, mask, *params = map(int, line.split())
        assert mask >> 40 == 1 and (not stops or mask > stops[-1])
        p = unpack(mask, ring, sc)
        assert p.is_irreducible()
        stops.append(mask)
        if degree == 1:
            # J J^bar, with b^2+b=rho and J=z+bW.
            a, c, rho = (sc[i] for i in params)
            assert rho.trace() == 1 and rho != a*c
            z = x*h+a*u*x+c*h
            compact = z*(z+w)+rho*w*w
            assert compact.degree() == 6 and (compact % p).is_zero()
            counts[1, False] += 1
            continue
        assert degree in (4, 6)
        a, b, c, d = (sc[i] for i in params[:-1])
        assert a*d != b*c
        n, den = a*x+b, c*x+d
        r, s = a*u+b*h, c*u+d*h
        if degree == 4:
            f, g = n*(n+den)**3, r*(r+s)**3
        else:
            f, g = (n*(n+den))**3, (r*(r+s))**3
        # Factor the entire compact numerator independently of the search.
        compact = f*s**degree+g*den**degree
        assert not compact.is_zero()
        if degree not in sampled:
            sampled.add(degree)
            product = den**degree
            cubics = 0
            for t in sc:
                member = f+t*den**degree
                product = product*member % field
                for factor, e in member.factor()[1]:
                    assert factor.degree() <= 3
                    cubics += e*(factor.degree() == 3)
            assert cubics == {4: 682, 6: 1364}[degree]
            assert compact.pow_mod(1024, field) == h.pow_mod(1024*degree, field)*product % field
        large = [factor for factor, e in compact.factor()[1]
                 for _ in range(e) if factor.degree() > 3]
        large.remove(p)
        partner = params[-1]
        if partner:
            assert partner >> 40 == 1
            assert large == [unpack(partner, ring, sc)]
            partners.append(partner)
        else:
            assert not large
        counts[degree, bool(partner)] += 1
    assert counts == {(1, False): 11938, (4, False): 7767, (4, True): 2705,
                      (6, False): 5505, (6, True): 2753}
    # Partners must be derivable before adding any of these certificates.
    assert not query(exe, partners)[:, 1].any()
    assert query(exe, stops)[:, 1].all()
    print("Additional stops", counts, flush=True)
    return np.array(stops, dtype="<i8")


def update(exe, residual, expected):
    codes = query(exe, residual[:, 0])
    keep = codes[:, 1] != 0
    assert (int((codes[:, 0] == 0).sum()), int((~keep).sum())) == expected
    return np.column_stack((residual[keep, :3], codes[keep]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--eleven", required=True)
    parser.add_argument("--fifteen", required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe, stops = Path(tmp)/"cascade", Path(tmp)/"stops"
        run(["g++", "-std=c++17", "-O3", "-fopenmp",
             HERE/"check_1229_quartic_cascade.cpp", "-o", exe], check=True)
        verify(exe).tofile(stops)
        extended = [exe, "--stops", stops]
        left = update(extended, census(exe, 11, args.eleven), (2987, 12569))
        right = update(extended, census(exe, 15, args.fifteen), (230, 970))
        assert support(extended, left) == (2334707, {2: 104, 1: 50, 0: 3}, 2334965)
        assert support(extended, right) == (190491, {2: 1}, 190493)
        assert support(extended, np.vstack((left, right))) == (
            2525108, {2: 128, 1: 72, 0: 3}, 2525436)


if __name__ == "__main__":
    main()
