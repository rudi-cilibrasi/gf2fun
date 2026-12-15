"""Exact integer verification of the triangular smooth weight and splitting table."""

from check_1229_narrow_orders import C, J, require

ROWS = [(12, 28, 121), (11, 35, 158), (10, 43, 195), (9, 50, 232),
        (8, 57, 268), (7, 65, 305), (6, 72, 341), (5, 80, 378),
        (4, 87, 414), (3, 94, 451), (2, 102, 487)]
SCALE = 10**15


def weights(b, top):
    f = [0]*9+[995*SCALE//1000]*(b-8)
    for i in range(b+1, top+1):
        if i <= b+8:
            v = SCALE*999//1000 - (SCALE*(100*(i-b)+201)+100*b-1)//(100*b)
        else:
            total = sum(f[i-j] for j in range(1, b-3))
            v = (100*(total+f[i-1])+99*f[i-b+3])//(100*i)
        f.append(min(v, f[-1]))
    return f[-1]


def verify():
    require(2**72 < J and J**13 > C, "factor budget")
    # For k < 11 majorize the prime-power sum
    # by rounding each prime logarithm up in units of 1/128.
    for k in range(1, 11):
        u = 0
        for p in range(2, 2**k+1):
            if any(p % j == 0 for j in range(2, p)):
                continue
            d = p
            while d <= 2**k:
                u += (p**128).bit_length()*2**k//d
                d *= p
        require(128*2**k*(2*k+1) >= 2*u, "small prime-power sum")
    require(1000*(11+2) < 7*2**11 and 12*102*1000 < J, "tail error")
    require(200*J+12*200*256 < J*256, "initial triangle")
    require(1000*J+12*1000*2**28 < J*2**28, "initial losses")
    for s, b, t in ROWS:
        w = weights(b, t)
        margin = 2457*w-SCALE
        require(margin > 0 and (margin*2**t)**2 * J**(s-2) >
                C*(2457*SCALE)**2, "character comparison")
        print(s, b, t, w)


if __name__ == "__main__":
    verify()
