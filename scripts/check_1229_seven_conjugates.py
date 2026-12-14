"""Exact verification of the capped divisor sieve at weight 295. Requires NumPy."""
import json
from fractions import Fraction as Q
from itertools import accumulate
from math import comb, isqrt

import numpy as np

from check_1229_weight_295 import (
    DATA as BASE, N, D, U, ORDER, POLYS, MASS_DEN, GRID, SLOPES,
    log_upper, determining_words, fourier_spectra, grid_power, pointwise, krawtchouk_row,
)
from check_1229_weight_295_primitive_space import PRIMES

DATA = BASE.with_name('degree-1229-seven-conjugates.json')
Z, CAP = 344, 9


def masses():
    # The row index records the exact number of irreducible factors.
    irr = [0]*(2*Z+1)
    costs = np.zeros((CAP+1,Z+1), dtype=object)
    costs[0,0] = MASS_DEN
    budget, ratio = 2*Z, Q(1)
    for k in range(1,2*Z+1):
        irr[k] = (2**k-sum(j*irr[j] for j in range(1,k) if k%j == 0))//k
        if k == 1:
            continue
        norm = 2**k-1
        take = min(irr[k],budget//k)
        ratio *= Q(norm+1,norm)**take
        budget -= k*take
        for j in range(CAP,0,-1):
            for a in range(1,min(j,irr[k],Z//(k+1))+1):
                h = a*(k+1)
                costs[j,h:] += costs[j-a,:-h]*comb(irr[k],a)//norm**a
    assert ratio < 4
    # exp((16/75) sum_{k=2}^Z 1/k) < 4 for the unweighted spectrum.
    x = Q(16,75)*sum(Q(1,k) for k in range(2,Z+1))
    assert 0 < x < 64 and (1-x/64)**-64 < 4
    return list(accumulate(costs.sum(axis=0)))


def characters(spec,bounds):
    # For fixed full recurrence degree m, count all moduli together.
    # Parity is uniquely determined by the presence of T+1.
    km,kc = spec.shape[1]-1,spec.shape[2]-1
    histogram = np.zeros(32769,dtype=np.int64)
    assert 16*Q(5,2)**(2*CAP) <= 2**28
    for m in range(2,2*Z+2):
        f = m-1
        a = min(2*CAP,2*Z-f)
        if a == 0 or D//m > km or U//m > kc:
            continue
        values = spec[0] + (28-f)*GRID
        for slope,sp,(opt,both) in zip(SLOPES,spec[1:],bounds[1:],strict=True):
            assert both >= slope
            values = np.minimum(values,sp+opt+(2*Z-f-a)*slope-f*GRID+a*both)
        words = determining_words(m,2*m,km,kc)
        for b in range(2,6):
            h = min(2*m,(D+U)//b)
            pref = list(accumulate(comb(h,j) for j in range((km+kc)//b+1)))
            cost = np.array([log_upper(b*x)+GRID*(2*m-h) for x in pref])
            words = np.minimum(words,cost[(np.arange(km+1)[:,None]+np.arange(kc+1))//b])
        values += words
        assert values.max() < 0, (m,values.max())
        histogram += np.bincount(np.minimum(-values.ravel(),len(histogram)-1),
                                 minlength=len(histogram))
    return POLYS/2*sum(int(histogram[i])*grid_power(-int(i)) for i in np.flatnonzero(histogram))


def check():
    old = json.loads(BASE.read_text())
    data = json.loads(DATA.read_text())
    A = np.array(data['amplitude'],dtype=object)
    scale = 1 << old['scale_bits']
    field,small = old['field'],data['majorant']
    assert A.shape == (47,25) and field[0] == scale and small[0] > 0
    f,field_cost,_,defect = pointwise(field,small,A,scale)
    principal,spec,bounds = fourier_spectra(A,scale,masses(),Z=Z,slopes=(0,*SLOPES))
    error = characters(spec,bounds)
    available = 1-field_cost-defect-principal-error
    print('field, defect, principal, characters, remaining',
          *[float(x) for x in (field_cost,defect,principal,error,available)])
    assert available > Q(1834,10000)
    return Q(1834,10000),f,small,scale


def groups(available,f,small,scale):
    floor = 675272797510261798345
    cofactor = ORDER
    for p in PRIMES:
        cofactor, rem = divmod(cofactor,p)
        assert not rem and cofactor % p
    assert (floor+1)**14 > cofactor
    weight = [comb(D,i) for i in range(D+1)]
    v = [sum(x*k for x,k in zip(small,krawtchouk_row(D,i,len(small)-1)))
         for i in range(D+1)]
    norm = Q(sum(comb(D,j)*abs(x) for j,x in enumerate(small)),scale)
    first = sum(Q(1,p) for p in PRIMES[:2])
    other = sum(Q(1,p) for p in PRIMES[2:])+Q(13,floor)
    short = POLYS/(50*scale*(1 << D))
    H = 1 << 47
    # list size, average height bound, score cap in units of 2^40,
    # lower exponent per end
    for m,height,j,exponent in [(3,1,2,657),(64,43,6,655),(84,8,10,653),
                                 (90,90,27,649),(96,24,37,649),(96,33,51,648)]:
        b = 2*height+1
        assert m*height < PRIMES[0]
        E = Q((1 << D)*(1+isqrt(ORDER))*(2*D+b),ORDER)
        low = sum(w*(max(0,max(0,x)-y)+(2*m-1)*max(0,-y))
                  for w,x,y in zip(weight,f,v))
        high = sum(w*max(0,x-scale*H) for w,x in zip(weight,f))
        small_loss = m*(Q(small[0],scale)*first+2*E*norm)+short*low
        large_loss = m*H*(other+15*E)+short*high
        margin = available-small_loss-large_loss
        cap = j << 40
        spill = sum(w*max(0,x-scale*cap) for w,x in zip(weight,f))
        count = (margin-short*spill)*ORDER/(N*(1 << D)*cap)
        assert count > 2**exponent and 2*count-2**U > 2**(exponent+1)
        print(f'{m} tests, mean height <= {height}, margin {float(margin):.8f}, '
              f'count > 2^{exponent+1} across both ends')


if __name__ == '__main__':
    groups(*check())
