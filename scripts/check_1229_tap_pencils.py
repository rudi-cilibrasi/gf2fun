"""Count common failure pairs that differ by a single tap and verify the sharp coloring bound."""

import argparse
import csv
import gzip
from collections import Counter, defaultdict, deque
from itertools import combinations
from math import comb

from check_1229_joint_codes import CAPACITY, DATA, DEGREE, check_field_powers


def representative(taps):
    return min(taps, tuple(DEGREE - t for t in reversed(taps)))


def census():
    supports = []
    anchors = []
    pencils = defaultdict(list)
    with gzip.open(DATA / "degree-1229-irreducible-supports.csv.gz", "rt", newline="") as stream:
        for row in csv.DictReader(stream):
            if int(row["missing_mask"]):
                continue
            taps = representative(tuple(int(row[k]) for k in "abc"))
            keys = sorted({representative(pair) for pair in combinations(taps, 2)})
            for key in keys:
                pencils[key].append(len(supports))
            supports.append(taps)
            anchors.append(keys)
    if len(supports) != 319572 or len(set(supports)) != len(supports):
        raise ArithmeticError("incorrect number of distinct surviving reciprocal classes")
    return supports, anchors, pencils


def check(list_members, capacity=CAPACITY):
    supports, anchors, pencils = census()
    large = {k: group for k, group in pencils.items() if len(group) > capacity}
    histogram = Counter(map(len, large.values()))
    sizes = {13: 86, 14: 32, 15: 15, 16: 6, 17: 4, 18: 2, 19: 1}
    if histogram != {k: count for k, count in sizes.items() if k > capacity}:
        raise ArithmeticError("incorrect distribution of large pencils")
    fixed = (263, 483)
    third_taps = []
    for i in large[fixed]:
        taps = supports[i]
        if not set(fixed).issubset(taps):
            taps = tuple(DEGREE - t for t in reversed(taps))
        third, = set(taps) - set(fixed)
        third_taps.append(third)
    if sorted(third_taps) != [299, 334, 359, 520, 564, 570, 641, 733, 753, 769,
                              792, 877, 916, 919, 985, 1077, 1089, 1196, 1216]:
        raise ArithmeticError("the 19 single-tap choices differ")
    incidences = Counter(i for group in large.values() for i in group)
    shared = {i for i, count in incidences.items() if count > 1}
    vertex_count, shared_count, excess, pairs = {
        12: (2005, 5, 258, 12936), 13: (889, 3, 112, 6228), 14: (443, 1, 52, 3316)
    }[capacity]
    if (len(incidences) != vertex_count or len(shared) != shared_count
            or any(incidences[i] != 2 for i in shared)):
        raise ArithmeticError("unexpected overlap of the large pencils")
    edges = {tuple(sorted(e)) for group in large.values() for e in combinations(group, 2)}
    if (sum((size-capacity)*count for size, count in histogram.items()) != excess
            or len(edges) != sum(comb(size, 2)*count for size, count in histogram.items())
            or len(edges) != pairs):
        raise ArithmeticError("incorrect number of forced collisions or distinct pairs")
    if list_members:
        print("anchor_a,anchor_b,representative_a,representative_b,representative_c")
        for key, group in sorted(large.items()):
            for i in group:
                print(*key, *supports[i], sep=",")

    def neighbors(i):
        result = {j for key in anchors[i] for j in pencils[key]}
        result.remove(i)
        return result

    # A proper precoloring on these endpoints leaves only within-pencil
    # repetitions to arrange. Include every vertex that is in two large pencils.
    pinned = set(incidences)
    special = shared.copy()
    for i in pinned:
        for j in neighbors(i) & pinned:
            if i < j and (i, j) not in edges:
                special.update((i, j))
    boundary = {i: neighbors(i) & special for i in special}
    palette = set(range(capacity))
    colors = [-1] * len(supports)
    for i in sorted(special, key=lambda i: (-len(boundary[i]), i)):
        colors[i] = min(palette - {colors[j] for j in boundary[i]})
    erased = shared.copy()
    for key, group in sorted(large.items()):
        seen = {colors[i] for i in group if colors[i] >= 0}
        free = iter(i for i in group if colors[i] < 0)
        for color in sorted(palette - seen):
            colors[next(free)] = color
        # Double the colors of all shared vertices first. Erasing such a
        # vertex removes one repeated color from each of its two pencils.
        shared_colors = {colors[i] for i in group if i in shared}
        if len(shared_colors) > len(group)-capacity:
            raise ArithmeticError("too many shared vertices to double in one pencil")
        repeats = sorted(palette, key=lambda c: (c not in shared_colors, c))
        for i, color in zip(free, repeats):
            colors[i] = color
            if color not in shared_colors:
                erased.add(i)

    # A removed vertex with fewer than capacity neighbors can be colored
    # on reinsertion. Keep all members of large pencils pinned.
    degree = [len(neighbors(i)) for i in range(len(supports))]
    if sum(degree) != 2*1496102:
        raise ArithmeticError("incorrect number of adjacent reciprocal pairs")
    pending = deque(i for i, d in enumerate(degree) if i not in pinned and d < capacity)
    removed = []
    while pending:
        i = pending.popleft()
        removed.append(i)
        for j in neighbors(i):
            if j not in pinned:
                degree[j] -= 1
                if degree[j] == capacity - 1:
                    pending.append(j)
    if len(removed) + len(pinned) != len(supports):
        raise ArithmeticError("uncolored vertices survive the deletion process")
    for i in reversed(removed):
        colors[i] = min(palette - {colors[j] for j in neighbors(i)})
    if any(c not in palette for c in colors):
        raise ArithmeticError("incomplete coloring")
    collisions = {(i, j) for i in range(len(supports)) for j in neighbors(i)
                  if i < j and colors[i] == colors[j]}
    if len(collisions) != excess or len(erased) != excess-shared_count or any(
            i not in erased and j not in erased for i, j in collisions):
        raise ArithmeticError("coloring or 51-vertex deletion does not attain the lower bound")
    print(f"The {len(large)} large pencils have {vertex_count:,} distinct members and {pairs:,} distinct pairs. "
          f"Every {capacity}-coloring has at least {excess} adjacent pairs of equal color. "
          f"A checked coloring of all {len(supports):,} survivors attains {excess}, "
          f"and deleting {len(erased)} vertices removes every collision.")
    return {supports[i] for i in pinned}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--field", action="store_true", help="also replay the field witnesses in all large pencils")
    parser.add_argument("--list-members", action="store_true", help="list the 28 families by tap pair")
    parser.add_argument("--colors", type=int, choices=(12, 13, 14), default=CAPACITY)
    args = parser.parse_args()
    members = check(args.list_members, args.colors)
    if args.field:
        check_field_powers(members)
