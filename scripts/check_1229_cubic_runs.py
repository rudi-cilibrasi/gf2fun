"""Verify the remaining two cubic archives and simultaneous primitive runs.

Run check_1229_quartic_cubics.py for row one and use its same backends.
"""
import argparse
from pathlib import Path

from check_1229_quartic_cubics import replay, require

LOW, HIGH = -20987904, 36705282
P, Q = 36871, 46703
FIRST = [(-20986012, -20977715), (-20984400, -20978650), (-20958305, -20951281)]


def failures(first, high):
    a, b = first
    return set(range(a, high+1, P)) | set(range(b, high+1, Q))


def gaps(lo, hi, bad):
    holes = [lo-1, *sorted(bad), hi+1]
    return sorted(((y-x-1, x+1) for x, y in zip(holes, holes[1:])), reverse=True)


def starts(lo, hi, bad):
    runs = gaps(lo, hi, bad)
    require(runs[0][0] == P-1, "individual maximum")
    return {x for length, x in runs if length == P-1}


def common(families, offsets):
    aligned = [set(x-t for x in f) for f, t in zip(families, offsets, strict=True)]
    return len(set.intersection(*aligned))


def alignments():
    bad = [failures(ab, HIGH) for ab in FIRST]
    require(list(map(len, bad)) == [2801, 2801, 2799], "exclusion counts")
    union = set.union(*bad)
    require(len(union) == 8401 and HIGH-LOW+1-len(union)-36 == 57684750, "joint count")
    spans = gaps(LOW, HIGH, union)
    require(spans[:37] == [(25743-4*i, -20836915+700549*i) for i in range(37)],
            "largest unshifted gaps")
    three = [starts(LOW, HIGH, row) for row in bad]
    require(list(map(len, three)) == [329]*3, "individual counts")

    # For each shift the bits label starts from the first list.
    def shift_masks(other):
        masks = {}
        for i, a in enumerate(sorted(three[0])):
            for b in other:
                masks[b-a] = masks.get(b-a, 0) | (1 << i)
        return masks

    left, right = map(shift_masks, three[1:])
    require(len(left) == len(right) == 1146, "possible offsets")
    attainable = {}
    for a, x in left.items():
        for b, y in right.items():
            n = (x & y).bit_count()
            if n:
                width = max(0, a, b)-min(0, a, b)
                attainable[width] = max(n, attainable.get(width, 0))
    require(min(attainable) == 27707 and attainable[27707] == 246, "minimum span")
    require(max(attainable.values()) == 328 and
            min(w for w, n in attainable.items() if n == 328) == 212062, "optimal alignment")
    require(common(three, [0, 1612, 27707]) == 246 and
            common(three, [0, 185967, 212062]) == 328, "three-row witnesses")

    # Product and Seroussi progressions from the earlier degree-seven check.
    lo, hi = -8200*1024, 1025**2+16*1024**2
    other = [starts(lo, hi, failures(ab, hi))
             for ab in [(-8384453, -8374649), (-8359996, -8378552)]]
    require(list(map(len, other)) == [149, 150], "earlier families")
    require(common(three+other, [8323, 194290, 220385, 0, -49285]) == 149, "five families")
    # Each row can cover all 149 starts in two disjoint windows.
    for row, a, b in zip(three, [-12601559, -12415592, -12389497],
                         [18923146, 18408564, 18434659], strict=True):
        require(b-a > hi-lo, "overlapping windows")
        for delta in (a, b):
            require(all(x+delta in row for x in other[0]), "incomplete window")
    require(149-2*12-3*6 == 107, "adaptive bound")
    sharpness(other+three)
    print("all alignment counts verified", flush=True)


def sharpness(families):
    """An adversarial loss pattern for the bound using twelve holes per row."""
    offsets = [0, -49285, 8323, 194290, 220385]
    middle = [*range(24, 30), *range(61, 67)]
    selections = [range(4, 16), range(21, 33), middle, middle, middle]
    kept = []
    for row, delta, c, indices in zip(families, offsets, [5, 5, 0, 10, 15],
                                      selections, strict=True):
        seq = sorted(y for y in row if (y-delta-min(families[0])-c*P) % (19*P) == 0)
        deleted = {seq[j] for j in indices}
        require(len(deleted) == 12, "hole count")
        kept.append(row-deleted)

    # Bits refer to surviving Product starts. Any successful translation
    # must realize a difference of two surviving starts in every row.
    candidates = []
    for row in kept[1:]:
        masks = {}
        for j, x in enumerate(sorted(kept[0])):
            for y in row:
                masks[y-x] = masks.get(y-x, 0) | (1 << j)
        candidates.append([m for m in masks.values() if m.bit_count() >= 108])
    require(list(map(len, candidates)) == [9, 57, 57, 57], "candidate translations")
    possible = {(1 << len(kept[0]))-1}
    for masks in candidates:
        possible = {x & y for x in possible for y in masks if (x & y).bit_count() >= 108}
    require(not possible, "108 common starts after adversarial losses")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True)
    parser.add_argument("--lines", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--row", type=int, choices=(2, 3))
    args = parser.parse_args()
    alignments()
    for row in [2, 3]:
        if args.row is None or args.row == row:
            replay(args, row-1, FIRST[row-1], f"degree-1229-quartic-cubics-{row}.bin.gz")


if __name__ == "__main__":
    main()
