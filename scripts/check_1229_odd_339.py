"""Verify the two-ended eight-bit test for weight 339 and ten odd terms."""
import json
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path

import numpy as np
from flint import acb, arb, ctx

import check_1229_odd_343 as previous

DATA = Path(__file__).resolve().parents[1] / 'data' / 'degree-1229-odd-339.json'
MASKS = (0, 1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 24, 25, 26,
         32, 36, 40, 48, 64, 68, 72, 80, 96, 128, 132, 136, 144, 160, 192)


def units(length):
    values = np.array([1])
    for i in range(1, length+1, 2):
        rows = [values]
        while len(rows) < 1 << (length//i).bit_length():
            rows.append((rows[-1] ^ (rows[-1] << i)) % (1 << (length+1)))
        values = np.array(rows)
    assert np.array_equal(np.sort(values.ravel()), np.arange(1, 1 << (length+1), 2))
    return values.squeeze()


def mass():
    ctx.prec = 80
    a = units(4)
    c = np.arange(32).reshape((2,)*5 + (1,)*a.ndim)
    low = 0
    for i in range(5):
        low = low ^ (((a >> i) & 1)*(c << i))
    high = units(6)
    top = sum(((high >> (2*i)) & 1) << (i-1) for i in range(1, 4))
    masks = ((low % 32).reshape(low.shape + (1,)*top.ndim)) + (top << 5)
    assert np.all(np.bincount(masks.ravel(), minlength=256) == 128)
    values = np.isin(masks, MASKS).astype(int).astype(object)
    for j in range(values.ndim):
        values = np.apply_along_axis(lambda row: acb.dft(row.tolist()), j, values)
    bound = sum(map(abs, values.flat))/values.size
    print('Fourier mass', bound, flush=True)
    assert bound < arb('13.504')


def check():
    mass()
    tails = previous.tail_bounds(330, DATA)
    n, g = 1229, 595
    group = (1 << n)-1
    scale = Q(group, 1 << g)
    p = Q(n << (n-1), group)
    field = (isqrt(1 << n)+1)*(1205*Q(13504, 1000)+17*1189)/scale
    # The shared table indexes y by 344-y. Here y=340-b with b=1+wt(mask)+k.
    loss = sum(comb(11,k)*tails.get(5+mask.bit_count()+k, p/Q(619,4))
               for mask in MASKS for k in range(12))/2**19
    score = Q(len(MASKS), 256)-field-Q(1, 20000)-loss
    print('Field error', float(field), 'sieve charge', float(loss))
    print('Normalized count', float(score), 'count divided by 2^613', float(score*scale/(n << 613)))
    assert score > Q(65, 100000) and score*scale > n << 613


if __name__ == '__main__':
    check()
