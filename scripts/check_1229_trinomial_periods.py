"""Certify the two largest quotient-ring periods of degree-1229 trinomials.

Run with uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_trinomial_periods.py.
Pass --bounds to print all 614 factorizations by degree and their ranked period upper bounds as CSV.
"""

import argparse
import csv
import sys
from hashlib import sha256
from math import gcd, lcm, prod
from pathlib import Path

from flint import fmpz

from check_factor_base import polynomial
from check_product_range import verify_primitive_modulus


DATA = Path(__file__).resolve().parents[1] / "data"
DEGREE_DIGEST = "40fc7c598b65612809922741ad1fae8b9bdbcae5294f159857f115916e7503fe"

# Prime lists include multiplicities. The 568 and 661 lists also occur
# in Witnesses561To576.lean and Witnesses657To672.lean, respectively.
PRIMES = {
    568: (3, 5, 17, 569, 2273, 228479, 1433633, 48544121, 56409643, 148587949,
          212885833, 4999465853, 5585522857, 472287102421, 13952598148481,
          561089862628529469701880307617682175171538701774485416358584106265670728689),
    661: (1330270433, 3370159489168519, 1009157848082361225065617,
          118420287267066844820208926433723871,
          17858769391813189478549404315577297646468853412925918136831275019859096428810527270736800933577430978666397275839559),
    549: (7, 73, 367, 38431, 55633, 1386525709821079, 2305843009213693951,
          37201708625305146303973352041,
          38640785003914161847393041706513240920778826121806619738430718567496016974391844765260849),
    680: (3, 5, 5, 11, 17, 17, 31, 41, 137, 953, 1021, 1361, 4421, 26317,
          43691, 61681, 131071, 354689, 550801, 12717361, 23650061, 1392971637361,
          2879347902817, 7226904352843746841, 9520972806333758431, 26831423036065352611,
          8088220746627020943841, 630894905395143528221826310327361),
}

LEADERS = {392: (568, 661), 464: (549, 680)}


def check(export_bounds):
    for d, row in PRIMES.items():
        if prod(row) != 2**d-1 or not all(fmpz(p).is_prime() for p in set(row)):
            raise ArithmeticError(f"incomplete or nonprime order factors in degree {d}")

    with (DATA / "degree-1229-trinomial-factors.csv").open() as stream:
        masks = {int(row["tap"]): int(row["factor_mask"]) for row in csv.DictReader(stream)}
    if set(masks) != set(range(1, 615)):
        raise ArithmeticError("missing trinomial reciprocal representative")

    x = polynomial(2)
    base = x**1229+1
    digest = sha256()
    bounds, balanced = [], []
    for k in range(1, 615):
        f = base+x**k
        h = polynomial(masks[k])
        if not 0 < h.degree() < 1229 or f % h:
            raise ArithmeticError(f"invalid archived divisor at tap {k}")
        balanced.append((min(h.degree(), 1229-h.degree()), k))

        unit, factors = f.factor()
        degrees = sorted(g.degree() for g, _ in factors)
        if unit != 1 or any(e != 1 for _, e in factors) or sum(degrees) != 1229:
            raise ArithmeticError(f"unexpected factor degrees or multiplicities at tap {k}")
        digest.update((" ".join(map(str, (k, *degrees)))+"\n").encode())
        bound = lcm(*(2**d-1 for d in degrees))
        bounds.append((bound, k, degrees))

        if k in LEADERS:
            if tuple(degrees) != LEADERS[k] or gcd(*degrees) != 1:
                raise ArithmeticError(f"unexpected leading degree split at tap {k}")
            for g, _ in factors:
                verify_primitive_modulus(g, PRIMES[g.degree()])

    if digest.hexdigest() != DEGREE_DIGEST:
        raise ArithmeticError("FLINT factor degrees disagree with the independent NTL census")
    bounds.sort(reverse=True)
    if [row[1] for row in bounds[:3]] != [392, 464, 584] or not bounds[0][0] > bounds[1][0] > bounds[2][0]:
        raise ArithmeticError("unexpected period ranking")
    if sorted(balanced, reverse=True)[:3] != [(568, 392), (549, 464), (483, 584)]:
        raise ArithmeticError("archived proper-factor bounds disagree with the leading ranks")

    if export_bounds:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(("rank", "tap", "factor_degrees", "period_upper_bound"))
        for rank, (bound, tap, degrees) in enumerate(bounds, 1):
            writer.writerow((rank, tap, " ".join(map(str, degrees)), bound))
    else:
        for bound, k, degrees in bounds[:2]:
            d, e = degrees
            print(f"Taps {k} and {1229-k}: exact period (2^{d}-1)(2^{e}-1).")
        print("All 614 degree splits agree with the independent census.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bounds", action="store_true")
    check(parser.parse_args().bounds)
