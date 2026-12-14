"""Integer replay of the degree-1229 adaptive divisor sieve. Requires NumPy."""
import json
from fractions import Fraction
from functools import cache
from itertools import accumulate
from math import comb, isqrt
from pathlib import Path

import numpy as np

from check_primitive_weight_bound import krawtchouk_row

N, D, U, Z = 1229, 516, 196, 330
ORDER = 2**N-1
POLYS = Fraction(N*2**(N-1), ORDER)
DATA = Path(__file__).resolve().parents[1] / 'data' / 'degree-1229-weight-295.json'
BITS = 760
MASS_DEN = 1 << 100
GRID = 320
SLOPES = (16, 48, 96, 160, 240, 320)
ZERO = -2_000_000


def ceilrat(x):
    return -(-x.numerator // x.denominator)


def ceil_log2(x):
    return (x-1).bit_length()


MANTISSA = [0]+[ceil_log2(j**GRID)-8*GRID for j in range(1, 513)]


def log_upper(x):
    if not x:
        return ZERO
    e = x.bit_length()-1
    shift = e-8
    mantissa = ((x-1) >> shift)+1 if shift >= 0 else x << -shift
    return GRID*e+MANTISSA[mantissa]


def root_floor(n, k):
    lo, hi = 0, 1 << ((n.bit_length()+k-1)//k)
    while lo+1 < hi:
        m = (lo+hi)//2
        if m**k <= n:
            lo = m
        else:
            hi = m
    return lo


@cache
def grid_power(e):
    """Dyadic upper bound on 2^(e/GRID), including negative e."""
    q, r = divmod(e, GRID)
    return grid_fraction(r)*Fraction(2)**q


@cache
def grid_fraction(r):
    num = 1 << (GRID*32+r)
    base = root_floor(num, GRID)
    return Fraction(base+int(base**GRID < num), 2**32)


def factor_data():
    limit = 2*Z
    ir = [0]*(limit+1)
    for k in range(1, limit+1):
        ir[k] = (2**k-sum(j*ir[j] for j in range(1, k) if k%j == 0))//k
    costs = [0]*(Z+1)
    costs[0] = MASS_DEN
    budget, required = limit, Fraction(1)
    cheapest = [k for k in range(2, limit+1) for _ in range(min(ir[k],limit//k))]
    max_factors = sum(b <= limit for b in accumulate(cheapest))
    counts = np.zeros((limit+1, max_factors+1), dtype=object)
    counts[0, 0] = 1
    for k in range(2, limit+1):
        norm = 2**k-1
        used = min(ir[k], budget//k)
        required *= Fraction(norm+1, norm)**used
        budget -= used*k
        if k+1 <= Z:
            new = costs.copy()
            for a in range(1, min(ir[k], Z//(k+1))+1):
                c, den = comb(ir[k], a), norm**a
                shift = a*(k+1)
                for j in range(Z-shift+1):
                    new[j+shift] += costs[j]*c//den
            costs = new
        nxt = counts.copy()
        for a in range(1, min(ir[k], limit//k)+1):
            nxt[k*a:, a:] += comb(ir[k], a)*counts[:-k*a, :-a]
        counts = nxt
    if required >= 4:
        raise ArithmeticError("required-prime factor bound exceeded")
    return list(accumulate(costs)), counts


def product_overlap(d, degree, w):
    """Number of ordered support pairs with given weights and a fixed difference."""
    mat = np.zeros((degree+1, degree+1), dtype=object)
    for a in range(w+1):
        for b in range(degree-max(a, w-a)+1):
            mat[a+b, w-a+b] = comb(w, a)*comb(d-w, b)
    return mat


def fourier_spectra(A, scale, costs, *, Z=Z, slopes=SLOPES):
    km, kc = (v-1 for v in A.shape)
    levels = [[Z-(ceil_log2(comb(D,i)*comb(U,j))+1)//2
               for j in range(kc+1)] for i in range(km+1)]
    principal = sum(Fraction(comb(D,i)*comb(U,j)*int(A[i,j])**2*MASS_DEN,
                             scale**2*costs[levels[i][j]])
                    for i in range(km+1) for j in range(kc+1))
    mid = [product_overlap(D, km, w) for w in range(2*km+1)]
    end = [product_overlap(U, kc, v) for v in range(2*kc+1)]
    spectra = []
    bounds = []
    for slope in slopes:
        M = np.array([[ceilrat(Fraction((1 << BITS)*abs(A[i,j])*MASS_DEN,
                                         scale*costs[levels[i][j]])
                               *grid_power(slope*(levels[i][j]-Z)))
                       for j in range(kc+1)] for i in range(km+1)], dtype=object)
        vals = []
        for matrix in mid:
            prod = M.T @ matrix @ M
            vals.append([log_upper(sum((prod*e).flat))-2*BITS*GRID for e in end])
        spectra.append(np.array(vals, dtype=np.int32))
        if slope == 0:
            # Return the unweighted spectrum. The caller supplies the factor bound.
            bounds.append(None)
            continue
        # Bound the optional Euler product by exp(x) <= (1-x/64)^(-64).
        eta = grid_power(-2*slope)
        series = sum(eta**k/k for k in range(2, 101)) + eta**101/(101*(1-eta))
        x = Fraction(ceilrat(65536*Fraction(4,3)*eta*series), 65536)
        if not 0 < x < 64:
            raise ArithmeticError('optional Euler upper bound out of range')
        opt = (1-x/64)**-64
        log_opt = ceil_log2(ceilrat(4*opt))
        both = (2+grid_power(-3*slope))**GRID
        both_bound = ceil_log2(ceilrat(both))
        bounds.append((GRID*log_opt, both_bound))
    return POLYS*principal/2, np.array(spectra), bounds


@cache
def possible_supports(d, length, w):
    return sum(comb(length, j) for j in range(max(0, w+length-d), min(w,length)+1))


def determining_words(m, length, km, kc):
    H = np.full((km+1,kc+1), GRID*length, dtype=np.int32)
    for d, deg, middle in ((D,km,True),(U,kc,False)):
        one = [comb(d,w) << max(0,length-d) for w in range(deg+1)]
        for b in range(1, deg+2):
            size = min(length, d//b)
            pf = list(accumulate(comb(size,j) for j in range(min(size,deg//b)+1)))
            for w in range(deg+1):
                value = pf[min(w//b, len(pf)-1)]-int(size>=m)
                one[w] = min(one[w], b*value << (length-size))
        one = np.array([log_upper(v) for v in one], dtype=np.int32)
        H = np.minimum(H, one[:,None] if middle else one[None,:])
    size = min(length,D+U)
    low, high = max(0,size-D), min(size,U)
    for h in {(low*(4-j)+high*j+2)//4 for j in range(5)}:
        left = np.array([log_upper(possible_supports(D,size-h,w)) for w in range(km+1)])
        right = np.array([log_upper(possible_supports(U,h,v)) for v in range(kc+1)])
        H = np.minimum(H, left[:,None]+right[None,:]+GRID*(length-size))
    H[:D//m] = ZERO
    H[:,:U//m] = ZERO
    return H


def character_error(spec, bounds, counts):
    km, kc = spec.shape[1]-1, spec.shape[2]-1
    slopes = np.array(SLOPES, dtype=np.int32)
    log_opt, log_both = np.array(bounds, dtype=np.int32).T
    hist = np.zeros(32769, dtype=np.int64)
    for m in range(1, 2*Z+2):
        if D//m > km or U//m > kc:
            continue
        full = determining_words(m, 2*m, km, kc)
        fixed = determining_words(m, m, km, kc)
        for f in (m-1, m):
            if not 1 <= f <= 2*Z:
                continue
            for a in range(1, min(f//2, 2*Z-f, counts.shape[1]-1)+1):
                count = counts[f,a]
                if not count:
                    continue
                c = (2*Z-f-a)*slopes-GRID*f+a*log_both+log_opt
                val = np.min(spec+c[:,None,None],axis=0)
                val += np.minimum(full, fixed+log_upper(count))
                if val.max() >= 0:
                    raise ArithmeticError("individual character upper bound too large")
                # Every exponent at most -32768/320 is replaced by that cutoff.
                idx = np.minimum(-val.ravel(), len(hist)-1)
                hist += np.bincount(idx, minlength=len(hist))
    total = sum(int(hist[i])*grid_power(-int(i)) for i in np.flatnonzero(hist))
    return POLYS*total/2


def pointwise(field, subgroup, A, scale):
    fdeg, sdeg = len(field)-1,len(subgroup)-1
    km,kc = (v-1 for v in A.shape)
    mid = np.array([krawtchouk_row(D,i,max(km,fdeg,sdeg)) for i in range(D+1)],
                   dtype=object)
    end = np.array([krawtchouk_row(U,y,kc) for y in range(U+1)],dtype=object)
    f = mid[:,:fdeg+1] @ field
    v = mid[:,:sdeg+1] @ subgroup
    b = mid[:,:km+1] @ A @ end.T
    efield = Fraction((1 << D)*(1+isqrt(ORDER))*2*D, ORDER)
    def l1(vector):
        return Fraction(sum(comb(D,k)*abs(x) for k,x in enumerate(vector)), scale)
    g = Fraction(subgroup[0], scale*20000)+18*efield*l1(subgroup)
    excess = sum(comb(D,i)*(max(0,max(0,f[i])-v[i])+17*max(0,-v[i])) for i in range(D+1))
    g += POLYS*Fraction(excess, scale << D)
    defect = sum(comb(D,i)*comb(U,y)*max(0, f[i]*scale-b[i,y]**2)
                 for i in range(D+1) for y in range(1-i%2,U+1,2) if i+y>=295)
    return f, efield*l1(field), g, POLYS*Fraction(defect, scale**2 << (D+U))


def check():
    data = json.loads(DATA.read_text())
    scale = 1 << data['scale_bits']
    field, subgroup = data['field'], data['subgroup']
    A = np.array(data['amplitude'],dtype=object)
    if field[0] != scale or subgroup[0] <= 0:
        raise ArithmeticError("incorrect field or subgroup normalization")
    f, field_error, group, defect = pointwise(field,subgroup,A,scale)
    costs,counts = factor_data()
    principal,spec,bounds = fourier_spectra(A,scale,costs)
    nonconstant = character_error(spec,bounds,counts)
    score = 1-field_error-group-principal-nonconstant-defect
    for name,val in [('field error',field_error),('failed subgroups',group),('heavy defect',defect),
                     ('sieve constant',principal),('sieve characters',nonconstant),('score',score)]:
        print(f'{name:<18} {float(val):.10f}')
    if score <= 0:
        raise ArithmeticError("insufficient score")
    if score <= Fraction(584,10000):
        raise ArithmeticError('insufficient normalized score')
    cap = 70 << 40
    excess = 0
    for i in range(D+1):
        light = sum(comb(U,y) for y in range(1-i%2, min(U,293-i)+1, 2))
        excess += comb(D,i)*light*max(0,f[i]-scale*cap)
    count = (Fraction(584,10000)*ORDER/(N*(1 << D))-Fraction(excess,scale))/cap
    if count <= 2**652 or 2*count-2**U <= 2**653:
        raise ArithmeticError('insufficient ordinary count')
    print('More than 2^652 primitive degree-1229 polynomials have at most 295 terms at each end.')
    print('More than 2^653 distinct primitive polynomials occur across both ends.')
    return score,count


if __name__ == '__main__':
    check()
