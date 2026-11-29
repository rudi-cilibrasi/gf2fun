"""Check conjugacies of a pentanomial root and its translate in degree 1229.

Build the backend with g++ -O3 -march=native -std=c++17 -fopenmp
scripts/check_1229_translate_orbits.cpp -lntl -lgmp -o /tmp/translate-orbits.
Run with uv run --no-project --with numpy --with python-flint==0.9.0 --with sympy
python scripts/check_1229_translate_orbits.py /tmp/translate-orbits.
"""

import argparse
import subprocess
import tempfile
from math import gcd
from pathlib import Path

from check_1229_power_transfers import write_supports
from check_degree_1229 import GROUP, N


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    args = parser.parse_args()
    if any(gcd(k, GROUP) != 1 for k in range(1, N + 1)):
        raise ArithmeticError("cancelling common exponent factors could lose a conjugacy")
    reduced = sum(gcd(a, b) == 1 for a in range(1, N+1, 2) for b in range(1, N+1, 2))
    with tempfile.TemporaryFile(mode="w+") as stream:
        rows = write_supports(stream)
        stream.seek(0)
        subprocess.run([args.backend.resolve()], stdin=stream, check=True)
    print(f"Checked {4*len(rows)*reduced:,} signed, reduced power comparisons up to Frobenius.")
    print(f"Each oriented root also gives {208*N:,} distinct conjugates of the 208 mixed powers.")


if __name__ == "__main__":
    main()
