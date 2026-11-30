"""Check the discriminant obstruction for an even lower-run exponent."""
from collections import Counter
from math import gcd

from flint import fq_default_poly_ctx

from check_trinomial_norm_scalar_orbits import exact_order


def main():
    ring = fq_default_poly_ctx(2,2,'w')
    x = ring.gen()
    omega = ring.base_field().gen()
    counts = Counter()
    for a in range(1,42,2):
        for i in range(3,9):
            top = (1 << (i-1))*a
            if top>200:
                break
            leading = sum((x**(a << j) for j in range(i)),ring.zero())
            for b in range(2,top,2):
                if gcd(a,b)>1:
                    continue
                gap = top-b
                allowed = b==2 or (b%4==2 and any(((1<<j)-2)%gap==0 for j in range(2,i)))
                lower = ring.zero()
                for length in range(1,9):
                    last = b << (length-1)
                    if last >= top:
                        break
                    lower += x**last
                    for c in (omega,omega+1):
                        h = leading+lower+c
                        factors = h.factor()[1]
                        if any(e!=1 for _,e in factors):
                            raise ArithmeticError('repeated relative factor')
                        odd = len(factors)%2
                        if odd and not (b==2 or (length==1 and allowed)):
                            raise ArithmeticError(f'odd factor count for {(i,length,a,b)}')
                        if i==3 and length==1 and a>1:
                            expected = b==top-2 or (b==2 and (a-2)%3!=0)
                            if odd!=expected:
                                raise ArithmeticError(f'wrong exact parity for {(a,b)}')
                        counts[i] += 1
    for b in (2,26):
        mask = (1<<56) | (1<<7) | (1<<b) | (1<<(2*b)) | 1
        if exact_order(mask)!=(1<<56)-1:
            raise ArithmeticError('nonprimitive example at an endpoint')
    print('Verified relative factorizations by run length',dict(sorted(counts.items())))
    print('Both even endpoints give primitive degree-56 pentanomials.')


if __name__=='__main__':
    main()
