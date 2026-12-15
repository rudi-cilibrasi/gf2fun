"""Compare the full conjugate-pair scan with the six-shift degree-1229 census.

Compile check_1229_global_grid24.cpp with NTL and OpenMP. Supply the
executable as the argument. The earlier proof certificates can be checked
separately with check_1229_grid24.py.
"""
import argparse
from pathlib import Path
import subprocess

from check_1229_grid24 import CERT, first_relation, parse, read_supports, require


def check(raw, start, count, known):
    lines = raw.splitlines()
    tag, size, cases, exact = lines.pop().split()
    require((tag, int(size), int(cases)) == ("TOTAL", count, 608*count), "scan size")
    require(len(lines) <= int(exact) <= int(cases), "projection count")
    found = []
    for line in lines:
        i, k, loss = map(int, line.split())
        require(0 <= i < count and 7 <= k <= 614 and loss > 0, "grid record")
        found.append((start+i, k, loss))
    expected = [r for r in known if start <= r[0] < start+count]
    require(sorted(found) == expected, "unexpected kernel list")
    return int(exact)


def examples():
    require(first_relation((2, 6, 15), 64) ==
            [1+2**2+2**6+2**15]+[0]*18+[2**13], "shift-six relation")
    try:
        first_relation((27, 50, 77), 64)
    except ArithmeticError as e:
        require(str(e) == "no relation", "unexpected shift-six error")
    else:
        raise ArithmeticError("unexpected Product relation")
    for s in range(1, 25):
        pairs = (2**(s+1)-1)**2-2*(2**s-1)**2
        require(pairs == 2**(2*s+1)-1, "coprime pair count")
    print("Shift-six examples checked, full side-24 count", 2**48-2**24)


def run(backend):
    taps = read_supports()
    known = parse(CERT.read_text(), len(taps))
    require(len(known) == 1466 and len(taps) == 319583, "previous census")
    text = ''.join(f'{a} {b} {c}\n' for a, b, c in taps)
    raw = subprocess.check_output([backend.resolve()], input=text, text=True)
    exact = check(raw, 0, len(taps), known)
    print(len(taps)*608, 'grids,', exact, 'full eliminations,', len(known), 'kernels')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', type=Path, nargs='?')
    examples()
    backend = parser.parse_args().backend
    if backend:
        run(backend)
    else:
        print("Full replay omitted.")
