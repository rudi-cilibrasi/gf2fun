"""Check the exact minimum thirteenth-power weight of a degree-1229 pentanomial root."""
import argparse
from functools import cache
from math import gcd
from pathlib import Path

import numpy as np

from check_1229_frobenius_height import read_supports
from check_1229_power_images import census
from check_cubed_parity import polynomial
from check_cubing_chains import primitive
from check_large_trinomial_samples import samples
from check_sparse_ninth_eleventh_powers import audit, classify, norm_pattern
from check_three_point_sparse_pullbacks import require


WITNESSES = ((6,1205,1211), (203,609,1026), (295,344,639), (310,609,919))


@cache
def canonical_pattern(m, residues):
    # Every affine change by a unit permutes the factors of the formal root-of-unity norm.
    choices = []
    for a in range(1,m):
        if gcd(a,m) != 1:
            continue
        for b in set(residues):
            digits = tuple(a*(r-b) % m for r in residues)
            perm = tuple(sorted(range(5),key=digits.__getitem__))
            choices.append((tuple(digits[i] for i in perm),perm))
    r,perm = min(choices)
    reverse = [perm.index(i) for i in range(5)]
    return [[v[i] for i in reverse] for v in cached_norm(m,r)]


cached_norm = cache(norm_pattern)


def even_example():
    n=130
    source = (0,3,26,104,n)
    target = (0,2,3,128,n)
    for s in ((0,3,n),source,target):
        require(primitive(polynomial(s),n),"composite-order example failed")
    require(polynomial(target).compose_mod(polynomial((13,)),polynomial(source)).is_zero(),
            "thirteenth-power relation failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--flats",type=Path,help="also classify arbitrary degrees with compiled check_sparse_power_collision_flats.cpp")
    parser.add_argument("--jobs",type=int,default=1,help="independent profile workers for --flats (1 to 8)")
    args = parser.parse_args()
    minimum,rows,counts = census(13,np.array(read_supports()).T,pattern_for=canonical_pattern)
    require(minimum == 17 and counts[minimum] == 8 and
            tuple(s for s, image in rows) == WITNESSES, "incorrect minimum or extremizers")
    for s, image in rows:
        print(s, image)
    print("Minimum thirteenth-power weight 17 across 639166 inputs, attained eight times.")
    pairs = samples(756839,[279695])
    powers = {r[5]:tuple(r[1:4]) for r in pairs if r[6] == 0}
    require(powers[5] == (55939,223756,279695) and powers[65] == (4303,275392,279695),
            "large thirteenth-power pair failed")
    even_example()
    print("Degree 130: primitive fifth- and 65th-power pentanomials of a common primitive trinomial.")
    if args.flats:
        audit(13,classify(13,args.flats,args.jobs))


if __name__ == "__main__":
    main()
