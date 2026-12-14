"""Check cofactor prime counts, cubing periods and index bounds for degree 1229.

Use --interval BACKEND for the new direct search. Compile the backend as in
check_1229_order_interval_relations.py. Optionally supply --return-time T
and prime divisors with --primes or use --split-time to look for them.
"""
import argparse
from math import gcd, isqrt, lcm, prod
from pathlib import Path

from flint import fmpz, nmod_poly

from check_1229_cube_period import END as E, signed_orders
from check_1229_order_358493 import COFACTOR as C, FLOOR as J, GROUP, KNOWN, STEP, U, V
from check_1229_order_interval_relations import run
from check_1229_orbit_growth import floor_root, short_runs
from check_degree_1229 import check_known_order
from check_factor_base import irreducible, modulus

CUT = 2**76
LIMIT = (CUT-1)//STEP
CAP = LIMIT//(U+1)
PRODUCT = (27, 50, 77)
TAPS = [(2, 6, 15), (166, 249, 332), (332, 726, 1089), PRODUCT]


def insert(table, key, value):
    table[key] = min(table.get(key, value), value)


def groups():
    # One q. For each residue and range, process each multiplier at most once.
    best = {}
    for a in range(60):
        if gcd(a, 60) != 1:
            continue
        for bound in (U, V):
            if bound == U and a % 15 not in (8, 11, 13, 14):
                continue
            local = {(0, 1): 1}
            for t in range(1, CAP+1):
                r = (1+STEP*t*a) % 120
                p = 1+STEP*t*(bound+1)
                if r % 8 not in (1, 7) or gcd(r, 15) > 1 or p >= CUT:
                    continue
                for (n, b), v in list(local.items()):
                    if n < 13:
                        insert(local, (n+1, b*r % 120), v*p)
            for key, v in local.items():
                if key[0]:
                    insert(best, key, v)
    return best


def cluster_bounds():
    assert (J+1)**11*CUT**2 > C and (J+1)**14 > C
    assert U < V < 3*U and J == 1+STEP*V and CAP == 47 and C % 120 == 7
    d = STEP*U
    assert J < 4*d and 3*V > 7*U and 5*V > 12*U
    assert J**6*(4*d)**6*CUT > C
    least = J**5*(4*d)**5*(7*d)**3
    assert 100*least > 69*C and 7*least > 4*C and 12*least > 7*C
    short = {}
    for a in range(1, 60, 2):
        if a % 15 in (8, 11, 13, 14):
            short[a] = [t for t in range(1, 12)
                        if (1+STEP*t*a) % 8 in (1, 7) and gcd(1+STEP*t*a, 15) == 1]
    assert short == {11: [5, 9], 13: [3, 4, 7], 23: [5, 8, 9], 29: [3, 8, 11],
                     41: [11], 43: [4, 9], 53: [3, 8], 59: [5, 8, 9]}
    assert prod(1+STEP*t*13 for t in [3, 4]*5+[7]*3) % 8 == 1 != C % 8
    table = groups()
    states = {(0, 1): 1}
    for h in range(1, 7):
        nxt = {}
        for (n, a), v in states.items():
            for (m, b), w in table.items():
                if n+m <= 13:
                    insert(nxt, (n+m, a*b % 120), v*w)
        states = nxt
        twelve = min(v for (n, _), v in states.items() if n == 12)*CUT
        thirteen = states.get((13, C % 120))
        assert 100*twelve > 118*C
        if h <= 5:
            assert thirteen is None or 4*thirteen > 5*C
        print("Groups", h, "bounds relative to C", twelve/C, None if thirteen is None else thirteen/C)


def periods():
    a = signed_orders()
    assert gcd(3, GROUP) == 1 and STEP*a*U**6 > 2**604
    assert STEP*a*U**7 > 2**663
    largest = C//(J+1)**12//STEP
    assert largest//(U+1) == 237 and largest < 2**68
    stride = STEP*a*lcm(*range(1, 238))
    assert stride.bit_length() == 586 and pow(3, stride, KNOWN) == 1
    print("Stride bits", stride.bit_length())
    assert E < U and LIMIT < 2**65
    for m in range(1, 14):
        # m distinct orders after removing small factors, at most one exceptional.
        upper = C//((J+1)**(13-m)*STEP**m)
        assert E*U**(m-1) < upper < E*U**m
        assert upper.bit_length() < (E*U**m).bit_length()
        print("Band", m, "bit range", (E*U**(m-1)).bit_length(), upper.bit_length())


def additive(m):
    q = GROUP+1
    assert 2**365 < m < 3*2**364
    c = m-2**364
    t = 11*2**551

    def grid(a):
        assert 1229 <= a and a*m < q
        return a*m*c//(m+c)

    assert 2*t*t < 3*GROUP and m*(t*t//3)**3 > q**3
    v4 = grid(m)
    v5 = floor_root(v4**4*c*m//(t+2**44*m), 4)
    assert c*v4 < q and v5 < 2**44*v4
    assert m*grid(v4)**2*grid(v5) > q**3
    print("52 powers verified for the Product order bound")
    lower = KNOWN*(J+1)**2
    z2 = isqrt(lower**3//4)
    z4 = lower**2//3
    z8 = lower*z2//3
    assert lower**2 < q and 2*max(z4, z8) < GROUP
    assert lower**2*z4*z8**3 > q**4
    print("28 powers verified for two cofactor factors")
    short_runs(lower, 3, 644, 627)


def interval(backend):
    width = 4*3*5*7*11*13*17*((1 << 29)//184320)
    end = 1+STEP*width*2**36
    prior = 1004597056647412580352001
    assert ((1 << 29)//184320)*184320 == 536739840
    assert width == 2973210240 and end == 502212296816697928581121
    assert gcd(C, end) == 1 and prior > end > C//(J+1)**12 == 380538341034727479100190
    assert KNOWN*end > 2**365 and KNOWN*(J+1)**2 > 2**430
    additive(KNOWN*end)
    for taps in TAPS:
        f = modulus(1229, taps)
        assert irreducible(f)
        check_known_order(f)
    if backend:
        for mode in ("control", "wheel-control"):
            run(backend, PRODUCT, 20, 21, mode)
        run(backend, PRODUCT, 29, 36, "wheel")
    else:
        print("Interval arithmetic checked. Use --interval to repeat the search.")


def extract(value, primes):
    factors = []
    for q in sorted(set(primes)):
        if U < q <= LIMIT:
            for t in range(1, CAP+1):
                p = 1+STEP*t*q
                if p >= CUT:
                    break
                if value % p == 0:
                    assert fmpz(p).is_prime()
                    while value % p == 0:
                        value //= p
                        factors.append(p)
    return factors, value


def split_time(time, stride):
    # Every q sought is coprime to the stride. Only accept proved primes.
    reduced = time//gcd(time, stride)
    if reduced == 1:
        return []
    return [int(p) for p, _ in fmpz(reduced).factor_smooth(68)
            if U < p <= LIMIT and time % p == 0 and p.is_prime()]


def test_return(time, primes, taps, split):
    if len(taps) != 3 or not 0 < taps[0] < taps[1] < taps[2] < 1229:
        raise ValueError("invalid taps")
    if time <= 0 or any(q < 2 or time % q or not fmpz(q).is_prime() for q in primes):
        raise ValueError("expected a positive time and prime divisors of it")
    f = modulus(1229, taps)
    assert irreducible(f)
    check_known_order(f)
    x = nmod_poly([0, 1], 2)
    power = pow(3, time, GROUP)
    if x.pow_mod(power, f) != x:
        raise ValueError("the proposed cubing time does not return this root")
    g = gcd(C, power-1)
    if g != C:
        assert 1 < g < C
        print("Nonprimitive. Proper factor of C", g)
        return
    if split:
        stride = STEP*signed_orders()*lcm(*range(1, 238))
        primes = list(primes)+split_time(time, stride)
    factors, rem = extract(C, primes)
    if rem != 1 and fmpz(rem).is_prime():
        factors.append(rem)
        rem = 1
    assert prod(factors)*rem == C
    print("Recovered factors", factors, "remainder", rem)
    for p in sorted(set(factors)):
        if x.pow_mod(GROUP//p, f) == 1:
            print("Nonprimitive. Missed prime", p)
            return
    print("Primitive" if rem == 1 else "Inconclusive. Composite remainder.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interval", type=Path)
    parser.add_argument("--return-time", type=int)
    parser.add_argument("--split-time", action="store_true")
    parser.add_argument("--primes", type=int, nargs="*", default=[])
    parser.add_argument("--taps", type=int, nargs=3, default=PRODUCT)
    args = parser.parse_args()
    if (args.primes or args.split_time) and args.return_time is None:
        parser.error("supply --return-time with --primes or --split-time")
    cluster_bounds()
    periods()
    interval(args.interval)
    # A planted shared q with two different multipliers.
    q = 650614524985982749
    pair = [1+STEP*t*q for t in (3, 4)]
    assert fmpz(q).is_prime() and extract(prod(pair), [q]) == (pair, 1)
    assert split_time(q*STEP, STEP) == [q]
    if args.return_time is not None:
        test_return(args.return_time, args.primes, tuple(args.taps), args.split_time)
