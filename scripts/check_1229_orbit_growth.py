"""Check orbit-counted sumset growth, additive bases and short primitive runs."""
from fractions import Fraction as F
from math import factorial, isqrt, prod

from check_1229_four_powers import (FIELD, FLOOR, GENERAL, GROUP, KNOWN, P, PRODUCT,
                                    Q, SEROUSSI, bound, require)
from check_1229_frobenius_grid import field, floor_root


def small_examples():
    cases = 0
    for modulus in (7, 11, 19, 37, 67, 131, 285, 529, 1033, 2053, 4179):
        powers, _ = field(modulus)
        g = len(powers)
        q = g+1
        for m in range(3, g+1):
            if g % m or any((2**i-1) % m == 0 for i in range(1, q.bit_length()-1)):
                continue
            h = powers[::g//m]
            a = set(h)
            two = len({x ^ y for x in h for y in h})
            require(4*two**2 >= m*min(m*m, 2*q), "two sums")
            for j in range(1, 11):
                x = len(a)
                if x < q:
                    a = {z ^ y for z in a for y in h}
                y = len(a)
                # Check the unsplit inequality before rounding.
                require(min(2*q, m*x)*m*x**j <= 2*(two*x*y**j + m*y**(j+1)),
                        "orbit growth")
                cases += 1
    print("Checked", cases, "growth inequalities in small fields")


def additive(m, threshold, parts, large):
    t = 1 << threshold
    # The large-doubling case uses four sums of products of two copies of 2H.
    z = t*t//3
    require(2*z < GROUP and large*16 <= sum(parts)
            and m**(large-2)*z**large > FIELD**large, "large doubling")
    # In the other case bound |5H| using the orbit growth inequality at j=4.
    v4 = m*m//3
    require(m*v4 < FIELD and 2*v4 < GROUP, "range at four")
    v5 = min(floor_root(v4**4*m*m//(4*t), 4), floor_root(v4**5*m//4, 5))
    sizes = {16: m*v4//3, 20: m*v5//3}
    require(2*max(sizes.values()) < GROUP, "product truncation")
    require(m**(len(parts)-2)*prod(sizes[j] for j in parts) > FIELD**len(parts),
            "small doubling")
    require((sum(parts)-large*16) % 2 == 0, "padding")
    print(f"At threshold 2^{threshold} use {parts} or {large} copies of 16")


def short_runs(m, k, bits, starts):
    if k == 3:
        require(m*m < FIELD, "two-sum truncation")
        size = isqrt(m**3//4)
        fourth = (F(2*FIELD, m*m)+3*(isqrt(FIELD)+1))/size
        scale = 10**24
        error = F(isqrt(isqrt(int(fourth*scale**4)))+1, scale)
        require(error**4 > fourth, "incorrect fourth root")
    else:
        require(k == 2, "invalid number of terms")
        size = m
        error = F(isqrt(FIELD)+1, m)
    base = size*(1-F(1, size)-F(1, P)-F(12, FLOOR)-13*error)
    primitive = base*(1-F(1, P))*(1-F(1, Q))*(1-F(15, FLOOR))
    density = min(F(1, Q), F(1, P)*(1-F(P-1, Q)))*(1-F(15*(Q-1), FLOOR))
    require(primitive > 2**bits and base*density > 2**starts, "primitive or run count")
    print(f"{k} powers: > 2^{bits} primitive, > 2^{starts} optimal starts")


def concentration(m, a, k, t, inactive):
    require(m+2**(631+a) < m*m//2 and k < P, "representation count")
    cost = F(1, 2**a)+F(12, FLOOR)+(F(1, P) if inactive == 13 else 0)
    moment = (F(factorial(k)*FIELD, 2**(a*k))+(2*k-1)*(isqrt(FIELD)+1))/2**t
    require(moment < ((1-cost)/inactive)**(2*k), "pinned ratio loss")
    print(f"At least 2^{a} representations imply fewer than 2^{t} ratios under failure")


def main():
    small_examples()
    require(P == 36871 and Q == 46703 and KNOWN < bound(P) < bound(Q) < GENERAL,
            "order comparison")
    additive(bound(P), 530, [16, 16, 16, 20], 4)
    additive(GENERAL, 558, [20, 20, 20], 3)
    additive(PRODUCT, 558, [16, 20, 20], 3)
    additive(SEROUSSI, 558, [16, 16, 20], 3)
    require(2**422 < KNOWN*FLOOR**2 < (KNOWN//Q)*FLOOR**3
            and 2**619 < (KNOWN//Q)*FLOOR**5, "cofactor order levels")
    fourth = (F(2*FIELD, bound(P)**2)+3*(isqrt(FIELD)+1))/2**631
    require(fourth < ((1-F(1, 2**631)-F(1, P)-F(12, FLOOR))/13)**4,
            "two-sum cutoff")
    concentration(bound(P), 66, 10, 693, 13)
    concentration(GENERAL, 84, 8, 676, 12)
    concentration(PRODUCT, 94, 7, 669, 12)
    concentration(SEROUSSI, 100, 6, 683, 12)
    short_runs(2**422, 3, 629, 612)
    short_runs(KNOWN*FLOOR**2, 3, 643, 626)
    short_runs((KNOWN//Q)*FLOOR**3, 3, 728, 710)
    short_runs(2**619, 2, 617, 600)
    short_runs((KNOWN//Q)*FLOOR**5, 2, 629, 612)


if __name__ == "__main__":
    main()
