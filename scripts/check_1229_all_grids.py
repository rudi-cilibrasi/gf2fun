"""Check all conjugate shifts at bidegree (12,12).

Compile check_1229_all_grids.cpp with NTL and pass the executable to
reproduce the full search. Without arguments verify the positive kernels.
"""
import argparse
import json
from pathlib import Path
import subprocess

from check_1229_frobenius_curves import DATA, check_kernel
from check_1229_frobenius_height import read_supports


def expected():
    records = json.loads((DATA/'degree-1229-frobenius-curves.json').read_text())
    result = {}
    for row in records['curves']:
        c = row['coefficients']
        u, v = max(c).bit_length()-1, len(c)-1
        if max(u, v) > 12:
            continue
        taps = tuple(row['taps'])
        if row['q'] != 512 or check_kernel(512, taps, c, side=12) != 12:
            raise ArithmeticError('shift or minimum')
        result[taps, 9] = (13-u)*(13-v)
    if sorted(result.values()) != [1]+[2]*6+[3]*3+[5]*2:
        raise ArithmeticError('kernel dimensions')
    return result


def check(taps, raw, positives):
    lines = raw.splitlines()
    tag, size, cases, exact = lines.pop().split()
    if (tag, int(size), int(cases)) != ('TOTAL', len(taps), len(taps)*608):
        raise ValueError('incomplete scan')
    if not len(lines) <= int(exact) <= int(cases):
        raise ValueError('invalid projection count')
    found = {}
    for line in lines:
        i, k, loss = map(int, line.split())
        if not 0 <= i < len(taps) or not 7 <= k <= 614 or loss <= 0:
            raise ValueError('invalid grid')
        found[taps[i], k] = loss
    if len(found) != len(lines) or found != positives:
        raise ArithmeticError((found, positives))
    return int(exact)


def payload(taps):
    return ''.join(f'{a} {b} {c}\n' for a, b, c in taps)


def main(backend):
    taps = read_supports()
    positives = expected()
    if not set(a for a, k in positives) <= set(taps):
        raise ArithmeticError('unknown support')
    print(len(positives), 'positive kernels checked independently')
    if backend is None:
        print('Full replay omitted')
        return
    raw = subprocess.check_output([backend.resolve()], input=payload(taps), text=True)
    exact = check(taps, raw, positives)
    print(len(taps)*608, 'grids,', exact, 'full eliminations')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path, nargs='?')
    main(parser.parse_args().backend)
