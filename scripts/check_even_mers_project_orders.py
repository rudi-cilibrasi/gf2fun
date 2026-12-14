"""Replay the two even-degree Mers Project rows with FLINT, NTL and PARI/GP.

Build search_low_pentanomials.cpp and prime_degree_trinomials.cpp with
c++ -O3 -std=c++17 SOURCE -lntl -lgmp -o OUTPUT. Pass both paths in this order.
"""
import argparse
import json
import subprocess
from concurrent.futures import ProcessPoolExecutor
from math import prod
from pathlib import Path

from flint import fmpz, nmod_poly

from check_factor_base import DATA, modulus
from check_primo_certificate import check_primo
from check_product_range import prime_index_powers

CERTIFICATES = {674: 1100000000956073311, 736: 1100000002586751121,
                769: 1100000000293168659}


def require(condition, why):
    if not condition:
        raise ArithmeticError(why)


def check_order(job):
    n, taps, expected, factors = job
    order, remainder = divmod((1 << n)-1, expected)
    require(not remainder, "invalid index")
    primes = sorted({p for p in factors if order % p == 0})
    f = modulus(n, taps)
    x = nmod_poly([0, 1], 2)
    require(x.pow_mod(order, f) == 1, f"order multiple failed at {n}, {taps}")
    for p, value in prime_index_powers(x, order, primes, f):
        require(value != 1, f"missing order factor {p} at {n}, {taps}")
    return n, taps, expected


def check(args):
    rows = json.loads((DATA/'even-mers-project-orders.json').read_text())
    require(set(rows) == {'4832', '7370'}, "wrong degrees")
    certified = set()
    jobs = []
    for degree, row in rows.items():
        n = int(degree)
        factors = row['order_factors']
        require(prod(factors) == (1 << n)-1 and min(factors) > 1, "wrong group order")
        for p in sorted(set(factors)):
            identifier = CERTIFICATES.get(len(str(p)))
            if identifier:
                check_primo(DATA/'mers-project-primality'/f'{identifier}.cert.gz', p, args.gp)
                certified.add(identifier)
            else:
                require(fmpz(p).is_prime(), "composite entry")
        lines = subprocess.check_output(
            [args.pentas.resolve(), degree, '3', '47', '--all'], text=True).splitlines()
        triples = row['irreducible_taps_and_index']
        require([list(map(int, line.split(','))) for line in lines] ==
                [[n, a, b, c] for a, b, c, _ in triples], "incomplete pentanomial census")
        require(triples[0] == {4832: [5,30,33,1], 7370: [20,21,29,1]}[n] and
                triples[1][2] > triples[0][2], "incorrect unique minimum")
        jobs.extend((n, taps, index, factors) for *taps, index in triples)
    require(certified == set(CERTIFICATES.values()), "missing certificate")
    lines = subprocess.check_output([args.tris.resolve(), '--irreducible-only'],
                                    input='670\n4832\n7370\n', text=True).splitlines()
    require(lines == ['degree,irreducible_taps','670,153 273','4832,','7370,1683 3003'],
            "unexpected trinomial census")
    # Every prime of the subfield order occurs among those of the extension.
    for tap in [153, 273]:
        jobs.append((670, [tap], 1, rows['7370']['order_factors']))
    with ProcessPoolExecutor(args.jobs) as pool:
        for n, taps, index in pool.map(check_order, jobs):
            print(f"degree {n}, taps {taps}, index {index}", flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pentas', type=Path)
    parser.add_argument('tris', type=Path)
    parser.add_argument('--gp', default='gp')
    parser.add_argument('--jobs', type=int, default=4)
    check(parser.parse_args())
