"""Check cancellation of a repeated binomial by a trinomial shift."""

from collections import Counter
from math import gcd

from check_sparse_trace_spacing import remainder
from check_two_row_sections import sections


def verify():
    counts = Counter()
    for c in range(2, 81, 2):
        e = c & -c
        r = c//e
        Q = sum(1 << j for j in range(0, c, r))
        for b in range(2, 81):
            D = max(b, c)
            L = e
            while L-e < D or (L//e-1) % r:
                L *= 2
            t = L-e+1
            for i in range(D):
                out = sum(1 << s for s in range(c) if (t+s*L-i) % c == 0)
                word = sum(1 << s for s in range(r) if (1+e*s-i) % c == 0)
                assert out == word*Q
                if i < r:
                    assert word == (1 << (i//e) if i % e == 1 else 0)
                if D <= 20:
                    p = 1 << i
                    for j in range(L.bit_length()-1):
                        p = list(sections(p, (0, c)))[(t >> j) & 1]
                    assert p == out
                    counts["direct sections"] += 1
                counts["monomials"] += 1

            for a in range(1, b):
                if gcd(a, b, c) != 1:
                    continue
                A = 1 | (1 << a) | (1 << b)
                hit = False
                for gap, shift in ((a, b), (b, a), (b-a, -a)):
                    u = gap & -gap
                    if gap//u != r:
                        continue
                    assert r <= b
                    # Check Q^u = T^(shift*(e-1)) mod A without negative powers.
                    power = sum(1 << (j*u) for j in range(0, c, r))
                    k = shift*(e-1)
                    assert remainder(power << max(-k, 0), A) == remainder(1 << max(k, 0), A)
                    hit = True
                    counts["identities"] += 1
                assert hit or b != c
                counts["triples"] += hit
                counts["equal widths"] += b == c
    print(counts)


if __name__ == "__main__":
    verify()
