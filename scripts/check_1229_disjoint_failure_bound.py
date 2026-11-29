"""Bound disjoint-tap pairs with the same failed order test in degree 1229.

Run with uv run --no-project --with numpy --with python-flint==0.9.0
python scripts/check_1229_disjoint_failure_bound.py.
"""

import csv
import gzip
import hashlib
from itertools import accumulate
from math import lcm

import numpy as np
from flint import fmpz_mat

from check_1229_joint_codes import DATA, folded_taps
from check_1229_sparse_frobenius import SUPPORT_DIGEST


def folded_rows():
    path = DATA / "degree-1229-irreducible-supports.csv.gz"
    if hashlib.sha256(gzip.decompress(path.read_bytes())).hexdigest() != SUPPORT_DIGEST:
        raise ArithmeticError("support census digest mismatch")
    rows = []
    with gzip.open(path, "rt", newline="") as stream:
        for row in csv.DictReader(stream):
            if not int(row["missing_mask"]):
                taps = folded_taps(tuple(int(row[k]) for k in "abc"))
                rows.append(tuple(j-1 for j in taps))
    if len(rows) != 319572 or any(len(r) not in (2, 3) for r in rows):
        raise ArithmeticError("unexpected survivor census")
    return rows


def check_gram(rows, degrees, weights):
    # With incidence matrix B, certify BB' <= J+diag(weights) via its
    # 614-dimensional Schur complement. All matrix checks use exact integers.
    n = len(degrees)
    levels = sorted(set(weights))
    scale = lcm(*levels)
    total = sum(scale//w for w in weights)
    cells = {w: np.zeros((n, n), dtype=np.int64) for w in levels}
    for r, w in zip(rows, weights, strict=True):
        for j in r:
            for k in r:
                cells[w][j,k] += 1
    gram = fmpz_mat(n, n)
    for w in levels:
        gram += (scale//w)*fmpz_mat(cells[w].tolist())
    b = fmpz_mat([[gram[i,i]] for i in range(n)])
    denominator = scale*(scale+total)
    matrix = b*b.transpose() - (scale+total)*gram
    for i in range(n):
        matrix[i,i] += denominator

    # Floating point proposes a triangular factor. Strict row diagonal
    # dominance of the exact residual proves positive definiteness.
    approx = np.array(matrix.tolist(), dtype=float) / float(denominator)
    precision = 1 << 24
    trial = np.linalg.cholesky(approx-0.001*np.eye(n))
    factor = fmpz_mat(np.rint(precision*trial).astype(np.int64).tolist())
    residual = precision**2*matrix-denominator*(factor*factor.transpose())
    if any(residual[i,i] <= sum(abs(residual[i,j]) for j in range(n) if j != i) for i in range(n)):
        raise ArithmeticError("the proposed factor did not certify the matrix inequality")


def main():
    rows = folded_rows()
    n = len(rows)
    degrees = [0]*614
    for r in rows:
        for j in r:
            degrees[j] += 1
    weights = [50 + 100*((max(degrees[j] for j in r)+99)//100) for r in rows]
    check_gram(rows, degrees, weights)
    degree_squares = sum(d*d for d in degrees)
    incidences = sum(len(r)-1 for r in rows)
    for colors, expected_pairs, expected_primitive in (
            (12, 3900086326, 78355), (13, 3575674754, 68075), (14, 3297607693, 58149)):
        base = -degree_squares-(colors-1)*sum(weights)+colors*incidences
        costs = [sum(degrees[j] for j in r)+(colors-1)*w-colors*(len(r)-1)
                 for r, w in zip(rows, weights, strict=True)]
        omitted = [0, *accumulate(sorted(costs))]

        def lower(removed):
            numerator = (n-removed)**2+base+omitted[removed]
            return max(0, -((-numerator)//(2*colors)))

        threshold = next(k for k in range(n+1) if lower(k) <= 2**31)
        if (lower(0), threshold) != (expected_pairs, expected_primitive):
            raise ArithmeticError("disjoint-pair bound differs from the certificate")
        print(f"{colors} colors force {lower(0):,} disjoint pairs if every survivor fails. "
              f"A 31-bit code for all such pairs guarantees {threshold:,} primitive reciprocal pairs.")


if __name__ == "__main__":
    main()
