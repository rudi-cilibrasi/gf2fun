"""Reconstruct sharp signed and projective quotient sets from the published digits."""
import argparse
import gzip
import hashlib
import struct
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"
P, Q, DEGREE = 36871, 46703, 1229
DIGEST = "ff67b26b1cd3b33c00a57bb5129313f9e9fb2c3b2799d39cd2da53ca9b197cd5"
SPARSE_ROWS = (0, 2, 3, 4, 5, 8, 9, 19, 20, 49, 57, 89, 118, 136, 233)
PROJECTIVE_ROWS = (0, 3, 26, 377, 13911)
MAXIMAL_FOUR = (5, 4590, 117752, 172357)


def signed_cosets(prime):
    table = [0] * prime
    count = 0
    for x in range(1, prime):
        if table[x]:
            continue
        y = x
        for _ in range(DEGREE):
            assert table[y] == table[-y] == 0
            table[y] = table[-y] = 1 << count
            y = 2*y % prime
        assert y == x
        count += 1
    assert (prime - 1) == 2*DEGREE*count
    return table


def mask(bits):
    return sum(1 << bit for bit in bits)


def seven_set_coverage(signatures):
    sevens = list(combinations(range(19), 7))
    table = {mask(t): bytearray((len(sevens)+7)//8) for t in combinations(range(19), 3)}
    for i, subset in enumerate(sevens):
        for t in combinations(subset, 3):
            table[mask(t)][i//8] |= 1 << (i % 8)
    covers = {t: int.from_bytes(s, "little") for t, s in table.items()}
    full = (1 << len(sevens)) - 1
    missed = []
    for left, right in signatures.items():
        covered = 0
        for triple in right:
            covered |= covers[triple]
        missing = full ^ covered
        while missing:
            bit = missing & -missing
            missed.append((left, mask(sevens[bit.bit_length()-1])))
            missing ^= bit
    assert len(sevens) == 50388
    return missed


def check(raw):
    assert hashlib.sha256(raw).hexdigest() == DIGEST and len(raw) == 8*319583
    p, q = signed_cosets(P), signed_cosets(Q)
    cells = Counter()
    left_zero = set()
    signatures = defaultdict(set)
    selected = {}
    admissible = 0
    for i, (a, b, c, d) in enumerate(struct.iter_unpack("<4H", raw)):
        left = (p[a], p[b], p[(b-a) % P])
        right = (q[c], q[d], q[(d-c) % Q])
        if a and c:
            cells[left[0], right[0]] += 1
        if not a:
            left_zero.add(right[0])
        A, B = left[0] | left[1] | left[2], right[0] | right[1] | right[2]
        if A.bit_count() == B.bit_count() == 3:
            admissible += 1
            signatures[A].add(B)
        if i in (*SPARSE_ROWS, *PROJECTIVE_ROWS, *MAXIMAL_FOUR, 193926, 195321):
            selected[i] = (left[0], right[0], A, B)
    assert len(cells) == 285 and min(cells.values()) == 1019 and max(cells.values()) == 1209
    assert len(left_zero) == 5 and 0 not in left_zero
    assert admissible == 219940 and len(signatures) == 455
    assert sum(map(len, signatures.values())) == 172959

    def pack(rows, projective, extra=None):
        A = B = 0
        for i in rows:
            l, r, a, b = selected[i]
            if not projective:
                a, b = l, r
            assert a.bit_count() == b.bit_count() == (3 if projective else 1)
            assert not (A & a or B & b)
            A |= a
            B |= b
        if extra is not None:
            l, r = selected[extra][:2]
            assert l == 0 and r and not B & r
        return A, B

    assert pack(SPARSE_ROWS, False, 193926)[0].bit_count() == 15
    assert pack(PROJECTIVE_ROWS, True, 195321)[0].bit_count() == 15
    missed = seven_set_coverage(signatures)
    A, B = pack(MAXIMAL_FOUR, True)
    assert missed == [((1 << 15) - 1 - A, (1 << 19) - 1 - B)] == [(16904, 377349)]
    print("Unmodified sparse roots attain 36,871; all 285 regular residue cells occur.")
    print("Five full projective blocks attain 36,870; a single sparse root extends them to 36,871.")
    print("219,940 admissible blocks, 172,959 signatures, exactly one forbidden last-step pair.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=Path, default=DATA/"degree-1229-sparse-projective-digits.bin.gz")
    args = parser.parse_args()
    raw = args.digits.read_bytes()
    check(gzip.decompress(raw) if args.digits.suffix == ".gz" else raw)
