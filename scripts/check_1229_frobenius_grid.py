"""Check the unrestricted binary grid lemma and its additive basis bounds."""

from collections import Counter
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_1229_translated_directions import (
    FIELD, FLOOR, GROUP, KNOWN, N, P, Q, bound, floor_root, require,
)


def field(f):
    q = 1 << (f.bit_length()-1)
    powers = []
    x = 1
    for _ in range(q-1):
        powers.append(x)
        x <<= 1
        if x >= q:
            x ^= f
    require(x == 1 and len(set(powers)) == q-1, "primitive field modulus")
    return powers, {x: i for i, x in enumerate(powers)}


def general_grids():
    rng = Random(1229)
    counts = Counter()
    products = 0
    for f in (7, 11, 19, 37, 67, 131, 285, 529, 1033):
        powers, logs = field(f)
        g = len(powers)
        basis = [1 << j for j in range(g.bit_length())]
        if g <= 7:
            sets = [s for k in range(2, (g+1)//2+1) for s in combinations(range(g+1), k)]
            grids = product(sets, sets)
        else:
            grids = []
            for _ in range(200):
                rows = rng.randint(2, min(g//2, 30))
                cols = rng.randint(2, min(g//rows, 30))
                grids.append((rng.sample(range(g+1), rows), rng.sample(range(g+1), cols)))
        for a, b in grids:
            if len(a)*len(b) > g+1:
                continue
            num = {x^y for x in a for y in a}
            den = {x^y for x, y in combinations(b, 2)}
            slopes = {(logs[x]-logs[y]) % g for x in num if x for y in den}
            ext = {x^s for x in num for s in basis}
            slopes.update((logs[x]-logs[y]) % g for x in ext if x for y in b if y)
            size = len(slopes)+1
            step = 1 << (len(b).bit_length()-1)
            cut = min(step, len(b)-step//2)
            require(size >= min(g+1, cut*len(a)), "shifted grid")
            counts[g] += 1
            if g <= 127:
                span = {0}
                for x in a:
                    span.update({z^x for z in span})
                if len(span) == g+1:
                    ab = {powers[(logs[x]+logs[y]) % g] if x and y else 0
                          for x in a for y in b}
                    two = {x^y for x in ab for y in ab}
                    four = {x^y for x in two for y in two}
                    require(6*len(four) >= min(2*len(a)*len(b), 3*g), "four products")
                    products += 1
    require(sum(counts.values()) == 9276, "arbitrary grid coverage")
    print("Checked 9276 further grids and", products, "four-product bounds.")


def direct_growth():
    tests = 0
    for f in (7, 11, 19, 37, 67, 131, 285, 529, 1033, 2053, 4179):
        powers, _ = field(f)
        g = len(powers)
        for m in range(3, g+1, 2):
            if g % m or any((2**i-1) % m == 0 for i in range(1, g.bit_length())):
                continue
            h = set(powers[::g//m])
            v = [1, m]
            current = h
            for _ in range(2, 41):
                if len(current) <= g:
                    current = {x^y for x in current for y in h}
                v.append(len(current))
            for j in range(1, 11):
                require(6*v[4*j] >= min(2*m*v[j], 3*g), "fourfold growth")
                require(3*v[j+1]**(3*j) >= v[j]**(3*j-1)*min(m*v[j], g), "one-step growth")
                tests += 1
            if m > 3:
                k = 1
                while m**(k+1) <= 3**(k-1)*g:
                    k += 1
                require(v[min(2*4**k, 40)] == g+1, "cover")
    require(tests == 390, "direct growth coverage")
    print("Checked both growth bounds directly in", tests, "cases.")


def one_relation_checks():
    # If ord_m(2)=m-1, the m roots of unity have just one linear
    # relation, their full sum. Complementary subsets have opposite
    # parity, so the parity-restricted binomial sum is exact.
    checks = 0
    for m in range(19, 251, 2):
        if len({pow(2, j, m) for j in range(m-1)}) != m-1:
            continue
        g = 2**(m-1)-1

        def size(length):
            return sum(comb(m, i) for i in range(length % 2, min(length, m)+1, 2))

        for j in range(2, m):
            v = size(j)
            if (size(2)-1)*v > g:
                break
            require(6*size(4*j) >= min(2*m*v, 3*g), "one-relation growth")
            require(3*size(j+1)**(3*j) >= v**(3*j-1)*min(m*v, g), "one-relation step")
            checks += 1
    require(checks == 762, "one-relation coverage")
    print("Checked", checks, "cases outside the earlier size condition.")


def small_fields():
    counts = Counter()
    for f in (7, 11, 19, 37, 67, 131, 285, 529, 1033, 2053, 4179,
              0x201b, 0x402b, 0x8003, 0x1002d):
        powers, logs = field(f)
        g = len(powers)
        n = g.bit_length()
        for m in range(3, g+1, 2):
            if g % m or any((2**i-1) % m == 0 for i in range(1, n)):
                continue
            index = g//m
            h = powers[::index]
            if index < 2:
                continue
            b = 2
            while b < 2*index:
                low = index % b
                if low <= b//2 and low < index:
                    u, rem = divmod(m*low+1, b)
                    require(not rem and 0 < u < m and u.bit_count() > 1, "binary descent")
                    require(any((logs[1^x]*(m*low)) % g for x in h if x != 1),
                            "no failed fixed point")
                    counts["descent"] += 1
                b *= 2
            if m > 150:
                continue
            # Nonzero slopes form cosets of H even for a noninvariant A.
            num = {logs[1^x] % index for x in h if x != 1}
            extra = {logs[1^x^y] % index for x in h for y in h if x^y != 1}
            for size in range(2, min(index, 12)+1):
                for a in (powers[:size], [0]+powers[:size-1], h[:size]):
                    if len(a) != size:
                        continue
                    den = {logs[x^y] % index for x, y in combinations(a, 2)}
                    slopes = {(x-y) % index for x in num for y in den}
                    added = {(x-logs[y]) % index for x in extra for y in a if y}
                    outside = bool(added-slopes)
                    require(2*len(slopes) >= size or outside, "direction count")
                    counts["outside" if outside else "inside"] += 1
    require(counts == {"inside": 337, "outside": 253, "descent": 93}, "coverage")
    print("Grid checks", dict(counts))


def audit(m, parts, cancel=False):
    require(3*m < GROUP, "group size")
    v = {4: m*m//3}
    require(m*v[4] <= GROUP, "growth at four")
    v[5] = floor_root(v[4]**12*m//3, 12)
    require(m*v[5] <= GROUP, "twenty summands")
    v[16] = m*v[4]//3
    v[20] = m*v[5]//3
    v[15] = floor_root(m*v[16]**14, 15)
    require(m*v[16] >= GROUP, "growth at sixteen")
    for j in (16, 17):
        v[j+1] = floor_root(v[j]**(3*j-1)*(GROUP//3), 3*j)
    k = len(parts)
    product = m**(k-2)*prod(v[j] for j in parts)
    if cancel:
        require(k == 4 and sum(comb(N, j) for j in range(61)) < m//64 and
                2*61*63*12 > N*64, "exceptional orbit")
        require(product*N**2 > 24**2*FIELD**k, "Fourier cancellation")
    else:
        require(product > FIELD**k, "Fourier product")
    print("Lengths", parts, "total", sum(parts), "with cancellation" if cancel else "direct")


def main():
    small_fields()
    general_grids()
    direct_growth()
    one_relation_checks()
    require(bound(P) < bound(Q) < KNOWN*FLOOR, "order comparison")
    audit(bound(P), [16, 16, 16, 20], True)
    audit(KNOWN*FLOOR, [15, 16, 16, 16])
    short = 1 + 2458*5947441500*2**33
    end = 1 + 2458*5947441500*2**36
    audit(KNOWN*short, [18, 20, 20])
    audit(KNOWN*end, [17, 17, 20])


if __name__ == "__main__":
    main()
