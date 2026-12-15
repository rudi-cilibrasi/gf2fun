"""Verify 3196 period generators for every twelve omissions.

Use --holes for twelve omissions or --selection for a substituted list.
--export writes the masks. --logs verifies supplied projected logarithms.
"""
import argparse
import gzip
import json
from math import comb
from pathlib import Path

from check_1229_order_358652 import (
    CANDIDATES, CERT, DEGREE, HOLES, KNOWN, PRIOR, SMALL, check_known_order,
    checked_period_logs, coordinate, forest_count, graph, irreducible, modulus, pair_bound,
    require, single, validate,
)
from check_1229_order_358840 import J


def check_list(selected, core, optional, edges, bases):
    require(len(selected) == 3196, 'incorrect selection')
    retained = selected & optional
    for z in selected & edges.keys():
        retained.update(optional.intersection(edges[z]))
    missing = optional-retained
    require(len(missing) == 12, 'incorrect omissions')
    # An isolated direct vertex changes no component of the supplied graph.
    validate(selected | {min(missing)}, core, optional, edges, bases)


def selection(args, weights):
    with gzip.open(PRIOR) as stream:
        inputs, _, rows, eligible = single(json.load(stream))
    core, optional, edges, bases, counts = graph(inputs, eligible, rows)
    require(sum(counts.values()) == 9555, 'incorrect list size')
    require(comb(305, 12) == 1086622616002092323700, 'omission sets')
    short = {z: e for z, e in edges.items() if z.bit_length() <= 53}
    forest_count(optional, short, 4, 694, holes=12)
    forest_count(optional, edges, 10, 1048, holes=12)
    counts.update({13: 293, 26: 291, 52: 291})
    _, surplus, penalty = pair_bound(counts, weights, 12)
    require(penalty//surplus == 6057395007469592943626 < J, 'index bound')
    print('Index bound', penalty//surplus)
    if args.selection:
        items = list(map(int, args.selection.read_text().split()))
        require(len(items) == 3196, 'incorrect input length')
        selected = set(items)
    else:
        missing = set(args.holes)
        require(len(missing) == 12 and missing <= optional, 'invalid omissions')
        selected = core | set(SMALL[:3]) | (optional-missing)
    check_list(selected, core, optional, edges, bases)
    return selected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument('--holes', nargs=12, type=int, default=HOLES+(8293,))
    choice.add_argument('--selection', type=Path)
    parser.add_argument('--export', type=Path)
    parser.add_argument('--logs', nargs='+', type=Path)
    parser.add_argument('--taps', type=int, nargs=3, default=CANDIDATES['product'])
    args = parser.parse_args()
    with gzip.open(CERT) as stream:
        record = json.load(stream)
    selected = selection(args, record['weights'])
    print('Verified 3196 generators')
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
