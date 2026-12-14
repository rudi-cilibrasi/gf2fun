"""Integer consequences of the translated direction lemma and small-field checks.

Run with Python 3.11 and python-flint. No census files are regenerated.
"""
from fractions import Fraction
from math import comb, gcd

from check_1229_primitive_runs import loss
from check_1229_uniform_order_348 import FIELD, GROUP, N, floor_root
from check_1229_uniform_order_349 import FLOOR, KNOWN, P, PRIMES, Q, bound, require


def small_fields():
    # Multiplication by T in polynomial bases with these primitive moduli.
    tests = 0
    for f in (0b111, 0b1011, 0b10011, 0b100101, 0b1000011, 0x83, 0x11d, 0x211, 0x409, 0x805, 0x1053):
        q = 1 << (f.bit_length()-1)
        powers = []
        x = 1
        for _ in range(q-1):
            powers.append(x)
            x <<= 1
            if x >= q:
                x ^= f
        require(x == 1 and len(set(powers)) == q-1, 'field model')
        for step in range(1, q-1):
            if (q-1) % step:
                continue
            h = set(powers[::step])
            m = len(h)
            if m*m >= q or any((2**i-1) % m == 0 for i in range(1, f.bit_length()-1)):
                continue
            logs = {x: i for i, x in enumerate(powers)}
            # H-H is H-invariant. Count nonzero ratios modulo H by
            # subtracting discrete logs modulo the subgroup index.
            den = {logs[1^y] % step for y in h if y != 1}
            a = h
            examples = []
            for i in range(1, min(step, 10)):
                coset = set(powers[i::step])
                examples.extend([coset, h | coset, h | coset | {0}])
            for _ in range(4):
                if m*len(a) >= q:
                    break
                examples.append(a)
                a = {x^y for x in a for y in h}
            for a in examples:
                if m*len(a) >= q:
                    continue
                b = a | {x^1 for x in a}
                num = {logs[x^y] % step for x in b for y in b if x != y}
                directions = {(u-v) % step for u in num for v in den}
                require(m*len(directions)+1 >= m*len(a), 'translated directions')
                tests += 1
    require(tests == 171, 'small-field coverage')
    print('Checked translated directions in', tests, 'small cases.')


def amplify(j, v, m):
    t = v*m
    require(m >= 2**(12*j+2) and GROUP >= t*2**(12*j+1), 'growth margin')
    return t


def starts(v, m, p):
    fraction = Fraction(1, p)*(1-Fraction(13*(p-1), FLOOR))
    for u in PRIMES:
        if u > p:
            fraction *= 1-Fraction(p-1, u)
    return (1-loss(m, v, 1))*v*fraction


def audit(m, lengths, bits, cancel=False):
    five = amplify(1, m, m)
    require(m*five <= GROUP, 'six-summand growth margin')
    sizes = {5: five, 4: floor_root(m*five**3, 4),
             6: floor_root(five**16*m//2, 16)}
    for j in (4, 5, 6):
        sizes[4*j+1] = amplify(j, sizes[j], m)
    for j in (19, 20):
        sizes[j] = floor_root(m**(21-j)*sizes[21]**(j-1), 20)
    product = m*m
    for j in lengths:
        product *= sizes[j]
    require(len(lengths) == 4, 'four sets')
    if cancel:
        require(sum(comb(N, j) for j in range(61)) < m//64 and
                2*61*63*12 > N*64, 'trace bias')
        require(product*N**2 > 24**2*FIELD**4, 'Fourier cancellation')
    else:
        require(product > FIELD**4, 'Fourier main term')
    print('Length', sum(lengths), 'cancellation' if cancel else 'direct')
    for k, p, b in bits:
        s = starts(sizes[k], m, p)
        print(k+1, 'powers, length', p-1, 'starts above 2^', int(s).bit_length()-1)
        require(s > 2**b, 'primitive starts')


if __name__ == '__main__':
    small_fields()
    require(FIELD == 2**1229 and GROUP == FIELD-1 and P == 36871 and Q == 46703,
            'group data')
    require(bound(P) < bound(Q) < KNOWN*FLOOR, 'order bounds')
    audit(bound(P), [21, 21, 21, 25], [(5, P, 681), (5, Q, 683)], True)
    audit(KNOWN*FLOOR, [20, 20, 21, 21], [(5, P, 695)])
    end = 1+2458*5947441500*2**36
    require(end == 1004597056647412580352001 and gcd(end, GROUP//KNOWN) == 1,
            'order interval')
    short = 1+2458*5947441500*2**33
    audit(KNOWN*short, [17, 19, 21, 21], [(4, P, 616)])
    audit(KNOWN*end, [17, 17, 21, 21], [(4, P, 623), (5, P, 715)])
