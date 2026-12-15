"""Check the twelve-factor bound and disjoint-tap failure count in degree 1229.

Use --replay to regenerate the four new 49-product prefixes with GMP-ECM.
Use --field to repeat the large-pencil field checks.
"""
import argparse
import csv
import gzip
import json
from math import comb, gcd, lcm, prod
from pathlib import Path

import gmpy2
import numpy as np

from check_1229_both_sides import check_minus
from check_1229_floor_70 import EDGES, LAST
from check_1229_joint_codes import check_field_powers, folded_taps
from check_1229_order_358182 import FULL
from check_1229_order_358966 import (
    C, DATA, KNOWN, SHAPE, STEP, U, V as PREVIOUS, check_full, check_row,
    evaluation_sets, later_base, replay, require,
)
from check_1229_tap_pencils import check as pencils

CERT = DATA/'degree-1229-twelve.json.gz'
J = 6743630099247053450365
V = 2847214524501945816
PAIRS = 319572


def read(name):
    path = DATA/f'degree-1229-{name}.json.gz'
    with gzip.open(path) as stream:
        return json.load(stream)


def uniform(base):
    end = check_minus(argparse.Namespace(replay=False))
    rows = read('full-windows')['windows']
    require(len(rows) == 6, 'first six windows')
    for i, row in enumerate(rows):
        end = check_full(row, base, *EDGES[i:i+2], end)
    final = json.loads((DATA/'degree-1229-floor-70.json').read_text())['final']
    end = check_full(final, base, *LAST, end)
    early = read('order-358182')['windows']
    full = (early[:4]+read('cubing-103')[:2]+read('order-358701')['complete']
            +read('order-358840')+[read('staged-return')])
    require(len(full) == 11, 'continuation count')
    for i, row in enumerate(full):
        end = check_full(row, base, *FULL[i:i+2], end)
    require(end == U, 'complete coverage')
    return early[4]


def prefixes(args):
    base = pow(3, STEP*lcm(*range(1, 3843)), C)
    require(base == later_base(10**15) and C*KNOWN == 2**1229-1, 'inputs')
    bridge = uniform(base)
    rows = []
    for name in ('order-358376', 'order-358493', 'order-358548', 'return-split',
                 'order-358652', 'order-358701', 'order-358749', 'order-358795',
                 'order-358801', 'order-358904', 'order-358966'):
        record = read(name)
        if isinstance(record, dict):
            record = record['prefixes'] if 'prefixes' in record else record['windows']
        rows.extend(record)
    require(len(rows) == 54, 'old prefix count')
    end = U
    for i in range(7, len(rows)):
        if i == 8:
            end = check_full(bridge, base, *FULL[12:14], end)
        lo, hi = check_row(i, rows[i], base)
        require(lo <= end+1 <= hi, 'gap in previous coverage')
        end = hi
    require(end == PREVIOUS, 'old coverage endpoint')
    with gzip.open(CERT) as stream:
        archive = dict(enumerate(json.load(stream), 54))
    require(len(archive) == 4, 'new prefix count')
    for i, row in archive.items():
        lo, hi = check_row(i, row, base)
        require(lo <= end+1 <= hi, 'new coverage gap')
        end = hi
        if args.replay:
            replay(i, args=args, base=base, archive=archive)
    wheel, _, size, count = SHAPE
    first, shifts = evaluation_sets(wheel, count)
    residues = {0}
    for group in first:
        residues = {(a+b) % 15 for a in residues for b in group}
    omitted = {2*(s-a) % 15 for s in shifts[49:] for a in residues}
    require(wheel % 15 == 0 and prod(map(len, first)) == size and len(shifts) == count,
            'wheel shape')
    require(omitted == {8, 11, 13, 14} and all(gcd(1+STEP*q, 15) > 1 for q in omitted),
            'omitted shifts')
    require(end == V and 3*U < V < 4*U and STEP % 8 == 2, 'multiplier bounds')
    require(J == 1+STEP*3*U and J < 2**73 and J**13 > C, 'twelve factors')
    require(int(gmpy2.iroot(C, 13)[0])//STEP == 2720252359136165172, 'cutoff')
    require((KNOWN*J)**1000 > 2**358991 and KNOWN*J**11 > 2**1084, 'order bounds')
    require((KNOWN*C)**1000 < 2**431346*J**11000 and
            (KNOWN*J**2)**1000 > 2**431505, 'index bounds')
    require((KNOWN*(1+STEP*V))**1000 > 2**359045, 'narrow interval')
    require({(1+3*STEP*q) % 120 for q in range(60) if q % 15 in omitted
             and gcd(q, 60) == 1 and (1+3*STEP*q) % 8 in (1, 7)
             and gcd(1+3*STEP*q, 15) == 1} == {7, 103}, 'smallest prime residues')
    print('196 new products through', end, 'and at most twelve factors with multiplicity')


def disjoint(m):
    q, r = divmod(m, 12)
    same = 12*comb(q, 2)+q*r
    return (198*same-189801*m-75000-4324788800+199)//200


def incidence():
    gram = np.zeros((614, 614), dtype=np.int64)
    counts = [0]*4
    with gzip.open(DATA/'degree-1229-irreducible-supports.csv.gz', 'rt', newline='') as stream:
        for row in csv.DictReader(stream):
            if int(row['missing_mask']):
                continue
            labels = folded_taps(tuple(int(row[k]) for k in 'abc'))
            require(1 <= min(labels) <= max(labels) <= 614, 'folded label')
            counts[len(labels)] += 1
            for i in labels:
                for j in labels:
                    gram[i-1, j-1] += 1
    require(counts == [0, 0, 750, PAIRS-750], 'support sizes')
    d = gram.diagonal()
    require(d.max() == 2544 and int(d @ np.maximum(d-1800, 0)) == 43247888,
            'excess incidences')
    diagonal = np.maximum(d, 1800)+101
    m = PAIRS+100*1901
    a = (np.diag(diagonal)-gram)*m+np.outer(d, d)
    # Floating point only proposes a witness. Check it entirely over the integers.
    proposed = np.rint(np.linalg.cholesky(a-400000*np.eye(614))*1000)
    require(np.max(np.abs(proposed)) < 21000000, 'witness size')
    w = proposed.astype(np.int64)
    require(np.max(np.abs(a)) < 2*10**9 and
            614*21000000**2+2*10**15 < 2**62, 'matrix arithmetic range')
    err = 10**6*a-w@w.T
    require(np.max(np.abs(err)) < 10**12 and 614*10**12 < 2**63, 'row sum range')
    require(np.all(2*np.diag(err) > np.abs(err).sum(axis=1)), 'positive definiteness')
    require(PAIRS == 12*26631 and PAIRS-12*2**14 == 122964, 'single failure bound')
    require(disjoint(PAIRS) == 3887650424, 'disjoint failures')
    cut = PAIRS-78462
    require(disjoint(cut) <= 2**31 < disjoint(cut+1) and
            198*(cut//12) > 189801, 'joint code threshold')
    print('Integer matrix certificate verified. Forced disjoint pairs:', disjoint(PAIRS))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--field', action='store_true')
    args = parser.parse_args()
    prefixes(args)
    incidence()
    members = pencils(False, 12)
    if args.field:
        check_field_powers(members)
