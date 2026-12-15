"""Verify two P-1 prefixes and every eleven-hole period test.

Use --replay with GMP-ECM 7.0.5 to reproduce the new products.
--export writes the selected masks. --logs checks projected logarithms.
"""
import argparse
import gzip
import json
from math import comb
from operator import mul
from pathlib import Path

from check_1229_order_358548 import (
    CANDIDATES, COFACTOR, DATA, DEGREE, HOLES, KNOWN, PRIOR, SMALL, STEP, U,
    check_known_order, check_row, checked_period_logs, coordinate, graph,
    irreducible, later_base, modulus, replay, require, single, validate,
)
from check_1229_period_graph import forest_count
from check_1229_return_split import CERT as PREVIOUS, V as START
from check_factor_base import irreducible_counts

CERT = DATA/'degree-1229-order-358652.json.gz'
V = 2168614523052505746
FLOOR = 5330454497663059123669


def audit(windows, args):
    base = later_base(10**15)
    with gzip.open(PREVIOUS) as stream:
        previous = json.load(stream)['prefixes']
    require(check_row(37, previous[-1], base)[1] == START, 'old endpoint')
    archive = dict(enumerate(windows, 38))
    require(len(archive) == 2, 'missing prefix')
    end = START
    for i, row in archive.items():
        lo, hi = check_row(i, row, base)
        require(lo <= end+1 and hi > end, 'gap in coverage')
        end = hi
        if args.replay:
            replay(i, args=args, base=base, archive=archive)
    require(end == V < 3*U and FLOOR == 1+STEP*V < 2**75, 'endpoint')
    require((KNOWN*FLOOR)**1000 > 2**358652, 'order')
    for b, k in ((73, 8), (74, 11), (75, 12), (77, 13)):
        require((FLOOR+1)**(k-1)*2**(b*(14-k)) > COFACTOR, 'multiplicity')
    print('Cofactor primes above', FLOOR, 'survivor orders above 2^358.652')


def pair_bound(counts, weights, omissions):
    available = irreducible_counts(68)
    m = {d: available[d]-counts[d] for d in range(13, 69) if available[d] != counts[d]}
    require(m[13] == omissions and min(m.values()) > 0 and max(counts) <= 68, 'degree counts')
    sizes = {(): 1}
    for d in m:
        sizes[d,] = sizes[-d,] = m[d]
    pairs = {}
    for d in m:
        for e in m:
            if d+e <= 68:
                w = m[d]*(m[e]-(d == e))
                pairs[d, e] = sizes[d, -e] = w
                if d <= e:
                    sizes[d, e] = sizes[-d, -e] = w//(1+(d == e))
    vectors = {}
    total = [0]*160
    for key, (t, lo, a) in zip(sizes, weights, strict=True):
        require(0 <= lo <= 160-len(a) and 0 <= t <= 200 and
                all(type(x) is int and 0 <= x < 2**20 for x in a), 'bad weights')
        y = [0]*160
        for j, x in enumerate(a, lo):
            y[j] = x << t
            total[j] += sizes[key]*y[j]
        vectors[key] = y

    # Integer form of 2^80 times the correlation. At even displacements
    # the two odd indices together give a divisor of two.
    def correlation(x, y, k):
        a = sum(map(mul, x[:160-k], y[k:]))
        if not k % 2:
            a += sum(map(mul, x[:160-k:2], y[k::2]))
        return a << (79-k//2)

    kernel = [1+sum(d*n for d, n in counts.items() if k % d == 0) for k in range(160)]
    norm = loops = edges = 0
    for key, y in vectors.items():
        norm += sizes[key]*correlation(y, y, 0)
        support = [j for j, x in enumerate(y) if x]
        if support:
            loops += 2*sizes[key]*sum(kernel[k]*correlation(y, y, k)
                                       for k in range(1, support[-1]-support[0]+1))
    for d in m:
        def link(x, y):
            return 2*d*correlation(vectors[x], vectors[y], d)
        edges += m[d]*(link((), (d,))+link((-d,), ()))
        for e in m:
            if (d, e) in pairs:
                i, j = sorted((d, e))
                edges += pairs[d, e]*(
                    link((e,), (i, j))+link((-i, -j), (-e,))+
                    link((-e,), (d, -e))+link((e, -d), (e,)))
    penalty = 2*sum((1+2**k)*correlation(total, total, k) for k in range(1, 160))
    surplus = loops+edges-1227*norm
    require(norm > 0 and surplus > 0, 'insufficient moment')
    return norm, surplus, penalty


def split_pairs(counts, weights):
    norm, surplus, penalty = pair_bound(counts, weights, 11)
    print('Index bound', penalty//surplus, 'score', 1227+(surplus*FLOOR-penalty)/(norm*FLOOR))
    require(penalty//surplus == 5328106112570419290887 < FLOOR, 'index bound')


def selection(args, weights):
    with gzip.open(PRIOR) as stream:
        inputs, _, rows, eligible = single(json.load(stream))
    core, optional, edges, bases, counts = graph(inputs, eligible, rows)
    require(sum(counts.values()) == 9555 and comb(305, 11) == 44351943510289482600,
            'incorrect list size')
    counts.update({13: 294, 26: 293, 52: 293})
    split_pairs(counts, weights)
    short = {z: edge for z, edge in edges.items() if z.bit_length() <= 53}
    forest_count(optional, short, 4, 694, holes=11)
    forest_count(optional, edges, 10, 1049, holes=11)
    if args.selection:
        items = list(map(int, args.selection.read_text().split()))
        require(len(items) == 3197, 'incorrect input length')
        selected = set(items)
    else:
        missing = set(args.holes)
        require(len(missing) == 11 and missing <= optional, 'invalid omissions')
        selected = core | set(SMALL[:3]) | (optional-missing)
    require(len(selected) == 3197, 'incorrect selection')
    validate(selected, core, optional, edges, bases)
    return selected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ecm', type=Path, default=Path('ecm'))
    parser.add_argument('--replay', action='store_true')
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument('--holes', nargs=11, type=int, default=HOLES)
    choice.add_argument('--selection', type=Path)
    parser.add_argument('--export', type=Path)
    parser.add_argument('--logs', nargs='+', type=Path)
    parser.add_argument('--taps', type=int, nargs=3, default=CANDIDATES['product'])
    args = parser.parse_args()
    with gzip.open(CERT) as stream:
        record = json.load(stream)
    audit(record['windows'], args)
    selected = selection(args, record['weights'])
    print('Verified 3197 generators')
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
