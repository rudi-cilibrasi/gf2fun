"""Check two P-1 prefixes and the degree-1229 completion and sampling tests.

Use --replay for the two new GMP-ECM 7.0.5 prefixes. By default export
or test a deterministic list with eleven consecutive holes and one
degree-15 completion. Supply --holes with eleven optional masks to
change the holes, and --extra with the final mask(s) to test.
"""
import argparse
import gzip
import json
from collections import Counter
from math import comb
from pathlib import Path

from check_1229_cubing_103 import U, windows as complete
from check_1229_order_358493 import (
    CERT as PREVIOUS, COFACTOR, DATA, KNOWN, PRIOR, STEP, V as START, audit as earlier,
    check_known_order, check_row, checked_period_logs, coordinate, graph, irreducible,
    later_base, modulus, replay, require, single,
)
from check_1229_period_graph import SMALL, WEIGHTS, closure, triples, validate
from check_1229_triple_moment import CERT as LONG, expand, moment
from check_factor_base import irreducible_counts, polynomial
from period_coordinate import CANDIDATES, DEGREE

CERT = DATA / 'degree-1229-order-358548.json.gz'
V = 2017814523672355626
FLOOR = 4959788099186650128709
HOLES = (8245, 11141, 8333, 12361, 10129, 16309, 10025, 15381, 14277, 12109, 11029)
COMPLETIONS = {15: 1, 16: 2, 17: 2, 18: 3}


def audit(windows, base):
    require(len(windows) == 2, 'incomplete continuation')
    end = START
    for i, row in enumerate(windows, 34):
        lo, hi = check_row(i, row, base)
        require(lo <= end+1 and end < hi, 'gap in coverage')
        end = hi
        print('Window', i, lo, hi)
    require(end == V < 3*U and FLOOR == 1+STEP*V < 2**75, 'endpoint')
    require((KNOWN*FLOOR)**1000 > 2**358548, 'order')
    for b, k in ((73, 7), (74, 11), (75, 12), (78, 13)):
        require((FLOOR+1)**(k-1)*2**(b*(14-k)) > COFACTOR, 'multiplicity')
    print('Survivor orders exceed 2^358.548')


def cap(counts, weights, length=159, limit=70):
    a, b, z = moment(counts, weights, length, limit)
    require(a > 1227*z, 'no index bound')
    return b//(a-1227*z)


def estimates(counts):
    require(sum(counts.values()) == 9555 and min(counts.values()) > 0, 'core counts')
    with gzip.open(LONG) as stream:
        long = list(expand(json.load(stream)[0]['weights'], 301))
    bound = cap(counts, long, 301, 140)
    require(bound == 1805031504668740950714545362237415826488059 < FLOOR**2, 'core index')
    with gzip.open(WEIGHTS) as stream:
        weights = []
        for shift, i, values in json.load(stream):
            require(0 <= i <= i+len(values) <= 160, 'weight range')
            weights.append((shift, [0]*i+values+[0]*(160-i-len(values))))
    require(comb(305, 11) == 44351943510289482600 > 2**65, 'hole count')
    for h in (10, 11):
        n = counts.copy()
        n.update({13: 305-h, 26: 315-2*h, 52: 315-2*h})
        bound = cap(n, weights)
        require(bound == {10: 4745322528250978673235, 11: 5391901577472366895615}[h],
                'hole estimate')
    n[26] += 5
    ceiling = cap(n, weights)
    require(ceiling == 5322983270664674329616 < 1+STEP*3*U, 'multiplier')
    require((ceiling-1)//STEP == 2165574967723626659, 'prime parameter')
    expected = {15: 4959614136686527773301, 16: 4796687544514257627732,
                17: 4920372929927580337652, 18: 4878104176769206266077}
    for d, number in COMPLETIONS.items():
        bound = cap(n+Counter({d: number}), weights)
        require(bound == expected[d] < FLOOR, 'completion failed')
        print('Extra degree', d, 'count', number, 'index cap', bound)
    available = irreducible_counts(20)
    for d, total, bad, bits in ((15, 1595, 530, 51), (16, 2046, 708, 49),
                                (17, 7710, 950, 97), (18, 14500, 1278, 112),
                                (19, 27592, 1726, 128), (20, 52320, 2338, 143)):
        require(available[d]-counts[d] == total, 'wrong pool')
        require(cap(counts+Counter({d: bad+1}), weights) < FLOOR, 'sampling threshold')
        require(comb(bad, 32) << bits < comb(total, 32), 'sampling bound')
        if d == 15:
            require(comb(bad, 80) << 133 < comb(total, 80), 'degree-15 sample')
        print('Degree', d, 'at most', bad, 'of', total, 'fail individually')


def selection(inputs, rows, eligible, holes, extra):
    core, optional, edges, bases, counts = graph(inputs, eligible, rows)
    fixed = closure(rows, core)
    listed = (fixed-edges.keys()) | triples(fixed)[0]
    require(Counter(x.bit_length()-1 for x in listed) == counts, 'wrong fixed list')
    estimates(counts)
    missing = set(holes)
    require(len(missing) == 11 and missing <= optional, 'invalid holes')
    arrows = {pair for z, pair in edges.items() if z.bit_length() == 27}
    require(set(zip(HOLES, HOLES[1:])) <= arrows, 'default path')
    inside = sum(u in missing and v in missing for u, v in arrows)
    require(inside >= 5, 'need five internal arrows')
    selected = core | set(SMALL[:3]) | (optional-missing)
    validate(selected, core, optional, edges, bases)
    if extra is None:
        extra = [next(x for x in range(2**15+1, 2**16, 2)
                      if x not in listed and irreducible(polynomial(x)))]
    d = extra[0].bit_length()-1
    require(d in COMPLETIONS and len(set(extra)) == len(extra) == COMPLETIONS[d],
            'wrong completion size')
    require(all(2**d < x < 2**(d+1) and x not in listed and irreducible(polynomial(x))
                for x in extra), 'invalid extra mask')
    print('Internal arrows', inside, 'completion', extra)
    return selected | set(extra)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--holes', nargs=11, type=int, default=HOLES)
    parser.add_argument('--extra', nargs='+', type=int)
    parser.add_argument('--export', type=Path)
    parser.add_argument('--logs', nargs='+', type=Path)
    parser.add_argument('--taps', type=int, nargs=3, default=CANDIDATES['product'])
    args = parser.parse_args()
    complete(argparse.Namespace(replay=False))
    base = later_base(10**15)
    with gzip.open(PREVIOUS) as stream:
        earlier(json.load(stream)['windows'], base)
    with gzip.open(CERT) as stream:
        windows = json.load(stream)['windows']
    audit(windows, base)
    if args.replay:
        archive = dict(enumerate(windows, 34))
        for i in archive:
            replay(i, args=args, base=base, archive=archive)
    with gzip.open(PRIOR) as stream:
        inputs, _, rows, eligible = single(json.load(stream))
    selected = selection(inputs, rows, eligible, args.holes, args.extra)
    if args.export:
        args.export.write_text(''.join(f'{x}\n' for x in sorted(selected)))
    if args.logs:
        require(len(set(args.taps)) == 3 and all(0 < i < DEGREE for i in args.taps),
                'invalid taps')
        f = modulus(DEGREE, args.taps)
        require(irreducible(f), 'reducible candidate')
        check_known_order(f)
        logs, given = checked_period_logs('period', args.logs, {}, selected, f, coordinate(f), KNOWN)
        require(selected == logs.keys(), 'missing logarithms')
        print('Primitive by', given, 'verified projected logs for', args.taps)


if __name__ == '__main__':
    main()
