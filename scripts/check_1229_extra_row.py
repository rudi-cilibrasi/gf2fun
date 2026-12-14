"""Check the extra row argument in small fields and the degree-1229 bounds."""

from math import comb, prod

from check_1229_primitive_runs import loss
from check_1229_translated_directions import (
    FIELD, FLOOR, GROUP, KNOWN, N, P, Q, amplify, bound, floor_root, require, starts,
)


def small_fields():
    cases = 0
    branches = set()
    general = 0
    direct = 0
    for f in (0b111, 0b1011, 0b10011, 0b100101, 0b1000011, 0x83, 0x11d, 0x211,
              0x409, 0x805, 0x1053, 0x201b, 0x402b, 0x8003, 0x1002d):
        q = 1 << (f.bit_length()-1)
        powers = []
        x = 1
        for _ in range(q-1):
            powers.append(x)
            x <<= 1
            if x >= q:
                x ^= f
        require(x == 1 and len(set(powers)) == q-1, "field model")
        logs = {x: i for i, x in enumerate(powers)}
        for m in range(3, q):
            if (q-1) % m:
                continue
            if any((2**i-1) % m == 0 for i in range(1, f.bit_length()-1)):
                continue
            step = (q-1)//m
            h = powers[::step]
            if q <= 4096:
                # Enumerate jH itself, including cases with m^2 >= q.
                sizes = [1, m]
                current = set(h)
                for _ in range(2, 41):
                    if len(current) < q:
                        current = {x^y for x in current for y in h}
                    sizes.append(len(current))
                for j in range(1, 11):
                    if j == 1 or (sizes[2]-1)*sizes[j] > q-1:
                        require(6*sizes[4*j] >= min(2*m*sizes[j], 3*(q-1)), "direct growth")
                        direct += 1
            if m*m >= q:
                continue
            two = {x^y for x in h for y in h}
            num = {logs[x] % step for x in two if x}
            three = {logs[x^1] % step for x in two if x != 1}
            # Test A=H and unions of cosets in the size range of
            # the second argument, also varying membership of zero.
            samples = [set(h)]
            count = (q-1)//(len(two)-1)//m+1
            if m*m*count < q and count <= 40:
                union = {powers[k+i] for k in range(0, q-1, step) for i in range(count)}
                samples.extend([union, union | {0}])
            for j, a in enumerate(samples, 1):
                if m*len(a) >= q:
                    continue
                # A+A and 2H are H-invariant, so work modulo H.
                reps = {logs[x] % step for x in a if x}
                den = {logs[powers[i]^y] % step for i in reps for y in a if powers[i] != y}
                slopes = {(u-v) % step for u in num for v in den}
                outside = any((u-v) % step not in slopes for u in three for v in reps)
                if j == 1 or (len(two)-1)*len(a) > q-1:
                    require(outside or 2*len(slopes) >= len(a), "direction bound")
                    branches.add(outside)
                    cases += 1
                    general += j > 1
    require(cases == 24 and general == 16 and branches == {False, True}, "small-field coverage")
    require(direct == 390, "sumset coverage")
    print("Checked", cases, "grids and", direct, "sumset bounds.")


def audit(m, parts, runs):
    v = {4: m*m//3}
    require(2*v[4] < GROUP, "four summands")
    v[2] = floor_root(m*m*v[4], 3)
    require(m*v[4] <= GROUP, "growth at four")
    v[5] = floor_root(v[4]**13*m//2, 13)
    v[17] = amplify(4, v[4], m)
    v[16] = floor_root(v[17]**15*m, 16)
    require(m*v[17] >= GROUP, "growth at seventeen")
    v[18] = floor_root(v[17]**51*(GROUP//2), 52)
    if 21 in parts:
        v[21] = amplify(5, v[5], m)
    if 20 in parts:
        require((v[2]-1)*v[5] > GROUP and m*v[5] < GROUP, "extra row at five")
        v[20] = m*v[5]//3
    k = len(parts)
    require(m**(k-2)*prod(v[j] for j in parts) > FIELD**k, "Fourier product")
    if m == bound(P):
        require(sum(comb(N, j) for j in range(61)) < m//64
                and 2*61*63*12 > N*64, "exceptional frequency")
        require(64*m*m*v[17]**3*v[21] > FIELD**4 and N > 8*24, "cancellation")
    print("Lengths", parts, "total", sum(parts))
    for p, bits in runs:
        require(starts(v[4], m, p) > 2**bits, "primitive starts")


def spaces(m, d, bits):
    size = m*m//3
    require(all(pow(2, j, N) != 1 for j in range(1, d)), "splitting degree")
    failure = sum((1 << max(0, i-1))*loss(m, size, 1 << i) for i in range(d))
    require((1-failure)*size > 2**bits, "primitive space count")


def main():
    small_fields()
    require(bound(P) < bound(Q) < KNOWN*FLOOR, "order comparison")
    audit(bound(P), [17, 18, 18, 21], [(P, 679), (Q, 681)])
    audit(KNOWN*FLOOR, [16, 17, 17, 17], [(P, 694)])
    spaces(bound(P), 13, 695)
    spaces(KNOWN*FLOOR, 15, 705)
    short = 1 + 2458*5947441500*2**33
    end = 1 + 2458*5947441500*2**36
    audit(KNOWN*short, [20, 20, 20], [(P, 707)])
    audit(KNOWN*end, [18, 18, 20], [(P, 713)])


if __name__ == "__main__":
    main()
