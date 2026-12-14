"""Exact numerical bounds for primitive runs and rational images of short sums."""
from fractions import Fraction as Q
from math import isqrt

from check_degree_1229 import COFACTOR, GROUP, KNOWN, N, PRIMES
from check_1229_floor_69 import FLOOR
from check_1229_primitive_additive_translates import floor_root, outward
from check_1229_uniform_order import width

FIELD = GROUP+1
PREVIOUS = (width(28) << 31)+(width(27) << 30)
UNIFORM = (KNOWN//46703)*(1+2*N*PREVIOUS)
SURVIVORS = KNOWN*FLOOR
RECIPROCALS = sum(Q(1,p) for p in PRIMES)+Q(13,FLOOR)


def sumset(m, terms):
    size = m*m*GROUP//(GROUP+(m-1)**2)
    if terms == 6:
        return size
    assert terms == 5
    return floor_root(m*size**4,5)


def loss(m, size, roots):
    moment = (Q(2*FIELD,m*m)+(4*roots-1)*(isqrt(FIELD)+1))/size
    scale = 10**24
    error = Q(isqrt(isqrt(int(moment*scale**4)))+1,scale)
    assert error**4 > moment
    return Q(roots,size)+RECIPROCALS+17*error


def runs(m, terms, p, bits):
    size = sumset(m,terms-1)
    active = Q(1,p)
    for u in PRIMES:
        if u > p:
            active *= 1-Q(p-1,u)
    active *= 1-Q(13*(p-1),FLOOR)
    primitive = (1-loss(m,size,1))*size
    if p == 36871:
        length = 1 << 69
        fraction = (1-Q(length,FLOOR))**13
        target = {(UNIFORM,7):649,(SURVIVORS,6):600,(SURVIVORS,7):672}[m,terms]
        assert FLOOR > length and fraction*primitive > 2**target
        print(f'{terms} powers, projected length 2^69, more than 2^{target} starts')
    count = active*primitive
    assert count > 2**bits
    print(f'{terms} powers, length {p-1}, more than 2^{bits} starts')


def images(m, height, dimension, bits):
    size = sumset(m,6)
    bad = Q(0)
    if height:
        tests = 4**height-4**(height//2)
        bad += tests*loss(m,size,2*height)
    for i in range(dimension):
        # GL(i,2) has no factor 1229 in its order.
        assert all(pow(2,j,N) != 1 for j in range(1,i+1))
        bad += (1 << max(0,i-1))*loss(m,size,1 << i)
    assert (1-bad)*size > 2**bits
    print(f'height {height}, dimension {dimension}, good fraction > '
          f'{outward(1-bad,8,False)}, count > 2^{bits}')


def main():
    assert PREVIOUS == 3990575232791347200 and UNIFORM > 2**344
    assert PRIMES[:2] == (36871,46703) and FLOOR > PRIMES[1]
    assert KNOWN*COFACTOR == GROUP and (FLOOR+1)**14 > COFACTOR
    assert all(GROUP%p == 0 and GROUP%(p*p) != 0 for p in PRIMES)
    runs(UNIFORM,7,36871,670)
    runs(UNIFORM,7,46703,672)
    runs(SURVIVORS,6,36871,622)
    runs(SURVIVORS,7,36871,693)
    images(UNIFORM,6,10,684)
    images(UNIFORM,0,12,684)
    images(SURVIVORS,7,12,707)
    images(SURVIVORS,0,15,704)


if __name__ == '__main__':
    main()
