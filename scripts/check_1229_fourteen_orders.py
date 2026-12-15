"""Check order and additive bounds for all fourteen projected-log targets.

Pass --backend with the NTL executable from check_1229_order_interval_relations.py
to repeat the five new intervals, with both controls on each support.
"""

import argparse
from math import gcd
from pathlib import Path
import subprocess

from check_1229_cubic_indices import CASES, bounds, taps
from check_1229_order_358795 import J, require
from check_1229_primitive_lists import TAPS, NEW, MARKED
from check_1229_projected_cover import targets
from check_degree_1229 import GROUP, COFACTOR, KNOWN, N, check_known_order
from check_factor_base import irreducible, modulus

SEARCH = {
    (613, 622, 1190): (697106, 0),
    (625, 958, 1104): (697205, 0),
    (310, 620, 919): (697914, 0),
    (26, 51, 615): (696940, 0),
    (221, 442, 504): (697138, 0),
}


def replay(backend, support):
    source = ' '.join(map(str, (KNOWN, *support)))
    for mode in ('control', 'wheel-control', 'wheel'):
        b, j = (28, 33) if mode == 'wheel' else (20, 21)
        res = subprocess.run([backend.resolve(), str(b), str(j), mode], input=source,
                             text=True, stdout=subprocess.PIPE, check=True)
        if mode == 'wheel':
            positives, matches = SEARCH[support]
            require(res.stdout.strip() == (
                '1486605120 baby interval, 268369920 retained baby steps, '
                f'8589934592 giant steps, {positives} Bloom positives, '
                f'{matches} equal fingerprints, 0 field matches.'), 'interval replay')
        print(support, res.stdout.strip(), flush=True)


def additive(m, conditional):
    q = GROUP+1
    require(m**3 < q and m**3 >= 9*2**1080, 'four and sixteen terms')
    for t, a, b in [(546, 1080, 1124), (556, 1090, 1121)]:
        # v16 >= 2^a and v20 >= 2^b in the corresponding row.
        if t == 556:
            require(2**(2*546) >= 3*2**a, 'middle sixteen')
        require(m**14 >= 4*2**t*(9*2**b)**4 and
                m**16 >= 4*(9*2**b)**5, 'twenty')
        require(m*2**(a+2*b) > q**3, 'sixteen and twice twenty')
    require(2**1112 >= 3*2**1110 and m*2**3330 > q**3, 'three sixteens')
    u, w = 2**431, 2**645
    require(conditional >= u and u**3 >= 4*w**2 and u*w < q, 'two')
    require(w*u**2 >= 4*2**1504 and w**3*u >= 4*2**2256, 'three')
    require(u*w >= 3*2**1074 and u*2**752 >= 3*2**1181, 'eight and twelve')
    require(u*2**(10*1181) >= 2**(11*1112), 'eleven')
    require(u*2**(2*1074+1112) > q**3 and GROUP > 2**1182, 'coverage and caps')
    u, w = KNOWN*2**103, 2**583
    require(u**3 >= 4*w**2 and u*w < q, 'short cubing period')
    require(u*w >= 3*2**970 and u**3 >= 9*2**1165 and
            u*2**(970+2*1165) > q**3, 'eight and two sixteens')
    u, w = 2**415, 2**621
    require(conditional > 46703*u and u**3 >= 4*w**2 and u*w < q, 'exceptions')
    require(u*w >= 3*2**1034 and u**2*2**(4*1034) > q**4, 'four eights')


def main(backend):
    bounds()  # Same wheel parameters and endpoint as the two cubics.
    end = 1+2*N*1486605120*2**33
    require(MARKED > end > COFACTOR//(J+1)**12 and gcd(end, COFACTOR) == 1,
            'projected order')
    roots = TAPS+NEW+[taps(CASES[v][0], v) for v in CASES]+[(3, 9, 768)]+list(SEARCH)
    require(len(roots) == 14 and set(roots) == {t for t, _, _ in targets()}, 'targets')
    both = roots+[tuple(N-i for i in reversed(t)) for t in roots]
    require(len(set(both)) == 28 and gcd(221, GROUP) == 1, 'reciprocals and abscissa')
    for support in roots:
        f = modulus(N, support)
        require(irreducible(f), 'irreducibility')
        check_known_order(f)
    additive(KNOWN*end, KNOWN*(J+1)**2)
    print('Verified fourteen supports, reciprocal count and both additive bounds.', flush=True)
    if backend:
        for support in SEARCH:
            replay(backend, support)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', type=Path)
    main(parser.parse_args().backend)
