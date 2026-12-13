"""Check the local divisor bound for the remaining degree-4098 projection.

Pass --replay to repeat the full product in four smaller interpolation panels.
Pass --newton for the original single-panel computation.
"""

import argparse
import json
from math import gcd, prod
from pathlib import Path

from flint import ctx

from check_1229_wheel import wheel_offsets, wheel_product


DATA = Path(__file__).resolve().parents[1]/'data'
STEP, WHEEL, SIZE, HEIGHT = 4098, 1540, 480, 12
C = (2**1366+2**683+1)//7


def panel(start, height, method):
    return wheel_product(start, height, method, cofactor=C, step=STEP,
                         wheel=WHEEL, seed_degree=SIZE)


def check(replay=False, newton=False):
    row = json.loads((DATA/'degree-4098-elliptic-norm.json').read_text())
    assert C == int(row['composite_cofactor']) and gcd(C, 7*(2**683-1)) == 1
    assert 7*C == 2**1366+2**683+1 and gcd(C, WHEEL) == 1
    offsets = wheel_offsets(0, STEP, WHEEL)
    assert len(offsets) == SIZE
    length = WHEEL*SIZE*4**HEIGHT
    bound = 1+STEP*length
    assert bound == 50822240639385601
    v = int((DATA/'degree-4098-divisor-product.txt').read_text())
    assert 0 < v < C and gcd(v, C) == 1
    # Direct comparison on one height-zero panel.
    direct = 1
    for i in range(SIZE):
        direct = direct*prod(1+STEP*(j+WHEEL*i) for j in offsets) % C
    assert direct == panel(0, 0, 'lagrange')
    if newton:
        assert panel(0, HEIGHT, 'newton') == v
    if replay:
        product = 1
        for j in range(4):
            product = product*panel(j*(length//4), HEIGHT-1, 'lagrange') % C
            print('Verified panel', j+1, 'of 4', flush=True)
        assert product == v
    assert bound**24 < C < bound**25
    assert ((2**4098-1)//C)*bound > 2**2790
    print(f'Floor {bound}, at most 24 prime factors, root order > 2^2790.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--newton', action='store_true')
    args = parser.parse_args()
    ctx.threads = 6
    check(args.replay, args.newton)
