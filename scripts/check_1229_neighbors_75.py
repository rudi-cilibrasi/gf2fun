"""Check degree-1229 cofactor restrictions through 2^75.

--minus recomputes the new GMP-ECM 7.0.5 P-1 window. --plus recomputes
the two new power traces and all four projected products serially with
python-flint 0.9.0 and gmpy2. The older two fifth-root traces can be
recomputed with check_1229_universal_pplus.py --replay.
"""
import argparse
from hashlib import sha256
import json
from math import gcd, lcm
from pathlib import Path

from flint import fmpz_mod_poly_ctx
from gmpy2 import iroot, is_prime, mpz, primorial

from check_1229_floor_70 import DATA as SELECTIVE, END, PREVIOUS, audit as check_floor
from check_1229_selective_floor import check_full
from check_1229_semismooth import COFACTOR, STEP, later_base, maximal_power, prime_interval, run_window
from check_1229_shapes_75 import DATA as SHAPES, J, audit as check_shapes
from check_1229_universal_pplus import (
    RECORD, exponent as old_exponent, initial, power_trace, require,
)

DATA = Path(__file__).resolve().parents[1]/'data'/'degree-1229-neighbors-75.json'
WIDTH, ROWS = 3*510510, 360000
LIMIT = WIDTH*(2*ROWS+1)
ROOT = 1 << 615


def minus(row, args):
    check_shapes(json.loads(SHAPES.read_text()), argparse.Namespace(bases=False, replay=False))
    archive = json.loads(SELECTIVE.read_text())
    check_floor(archive)
    base = later_base(10**14)
    lo, hi = 10**15, 4*10**15
    bound = check_full(row, base, lo, hi, 1066786155735732)
    require(bound == 4120699807673212 and row['count'] == 30 and J//(bound+1) == 3729,
            'wrong interval or first multiplier bound')
    require(3729 <= 3842 and J//(PREVIOUS+1) == 55 and J//(END+1) == 30,
            'wrong final multiplier bounds')
    for window in archive['windows']:
        require(all(r in (3, 5) for i, r in window['excluded']), 'unexpected excluded prime')
    require([i for i in range(1, 56) if i % 15 == 1 and i % 4 != 2] == [1, 16, 31]
            and (2**74-1)//(STEP*(END+1)) == 15, 'wrong selective cases')
    require([i for i in range(1, 56) if STEP*i % 48 == 0] == [24, 48]
            and all(STEP*i % 5 for i in (24, 48)), 'exceptional classes')
    if args.minus:
        args.transcripts = args.maxmem = None
        require(run_window(args, 'stage2', lo, hi, base, 4600) == row, 'window mismatch')
    print('30 additional products checked. All t <= 55, with 31 excluded.')


def algebra(n, s, k):
    # The defining relations are b^2 = 2+s or b^4 = 4*b^2+s-2.
    if k == 2:
        c = 2+s

        def mul(x, y):
            a, b = x
            u, v = y
            return (a*u+(b*v % n)*c) % n, (a*v+b*u) % n
    else:
        require(k == 4, 'wrong extension degree')
        c = s-2

        def mul(x, y):
            a, b, d, e = x
            u, v, w, z = y
            t = e*z
            h = (d*w+b*z+e*v+4*t) % n
            j = (d*z+e*w) % n
            return ((a*u+c*h) % n, (a*v+b*u+c*j) % n,
                    (a*w+b*v+d*u+4*h+c*(t % n)) % n, (a*z+b*w+d*v+e*u+4*j) % n)

    def sub(x, y):
        return tuple((a-b) % n for a, b in zip(x, y, strict=True))

    return mul, sub


def start(n, s, k):
    # 2+4/(1+b)
    h = 4*pow(-1-s, -1, n) % n
    if k == 2:
        return (2+h) % n, -h % n
    return (2-3*h) % n, 3*h % n, h, -h % n


def lucas(x, exponent, mul, sub):
    a = two = (mpz(2),)+(mpz(0),)*(len(x)-1)
    b = x
    for bit in bin(exponent)[2:]:
        middle = sub(mul(a, b), x)
        side = a if bit == '0' else b
        square = mul(side, side)
        outer = sub(square, two)
        a, b = (outer, middle) if bit == '0' else (middle, outer)
    return a


def tower_exponent():
    smooth = mpz(1)
    for i in range(1, 76):
        smooth *= primorial(min(10**6, int(iroot(2**75+1, i)[0])))
    g = lcm(*(2**i-1 for i in range(1, 1230)))
    return smooth*g**3


def tables(n, s, x, width, rows):
    mul, sub = algebra(n, s, len(x))
    two = (mpz(2),)+(mpz(0),)*(len(x)-1)
    stride = sub(mul(x, x), two)
    # V_{-1} = V_1. Only odd baby indices are needed.
    a = b = x
    babies = []
    for i in range(1, width+1, 2):
        if gcd(i, 2*width) == 1:
            babies.append(int(b[0]))
        a, b = b, sub(mul(b, stride), a)
    stride = lucas(x, 2*width, mul, sub)
    a, b = two, stride
    giants = []
    for _ in range(rows+1):
        giants.append(int(a[0]))
        a, b = b, sub(mul(b, stride), a)
    return babies, giants


def product(n, babies, giants):
    ctx = fmpz_mod_poly_ctx(int(n))
    pool = []
    for r in babies:
        f = ctx([-r, 1])
        i = 0
        while i < len(pool) and pool[i] is not None:
            f *= pool[i]
            pool[i] = None
            i += 1
        if i == len(pool):
            pool.append(f)
        else:
            pool[i] = f
    poly = ctx.one()
    for f in pool:
        if f is not None:
            poly *= f
    z = mpz(1)
    for value in poly.multipoint_evaluate(giants):
        z = z*int(value) % n
    return int(z)


def controls():
    for k in (2, 4):
        count = 0
        for p in range(8*k+1, 4000, 16*k):
            if not is_prime(p):
                continue
            for s in range(p):
                if s*s % p != 2:
                    continue
                roots = [b for b in range(p) if
                         ((b*b if k == 2 else (b*b-2)**2)-2-s) % p == 0]
                require(len(roots) == k, 'tower polynomial did not split')
                x = start(p, s, k)
                for b in roots:
                    require(pow(2+b, (p-1)//2, p) == p-1 and
                            sum(c*b**i for i, c in enumerate(x)) % p ==
                            2*(3+b)*pow(1+b, -1, p) % p, 'wrong discriminant or trace')
                require(lucas(x, p+1, *algebra(p, s, k)) == (2,)+(0,)*(k-1), 'wrong order')
                count += 1
        require(count == 128//k, 'control count')
    for k, p, s, rows in ((2, 241, 22, 10), (4, 97, 14, 4)):
        n = p*1009
        x = lucas(start(n, s, k), 2, *algebra(n, s, k))
        babies, giants = tables(n, s, x, 6, rows)
        z = product(n, babies, giants)
        direct = 1
        for b in babies:
            for g in giants:
                direct = direct*(g-b) % n
        require(z == direct and gcd(z, n) == p, 'missed planted factor')


def exceptions(cap, cutoff, expected):
    # All p in these last branches are 1 modulo 48 and 2458.
    bound = 2**100+1
    modulus = lcm(48, STEP)
    require(modulus == 58992 and 2*(cutoff+1)**3*(LIMIT+1) > bound, 'large powers')
    count = 0
    for r in prime_interval(5, cutoff):
        if r == 1229:
            continue
        b = maximal_power(r, 2**cap+1)
        if r > 17 and 2*b*(LIMIT+1) > bound:
            continue
        power = b*r
        first = 2*pow(power, -1, modulus) % modulus
        for t in range(first, bound//power+1, modulus):
            candidate = t*power-1
            if COFACTOR % candidate == 0:
                raise ArithmeticError(f'new divisor {candidate}')
            count += 1
    require(count == expected, 'exception count')
    print(f'{count} possible divisors ruled out for cutoff {cutoff}.')


def plus(record, replay):
    controls()
    n, root = mpz(COFACTOR), mpz(ROOT)
    require((root**2-2) % n == 0 and gcd(5*22, n) == 1, 'bad trace inputs')
    require(LIMIT == 1102703131530 and WIDTH == 2*3**2*5*7*11*13*17
            and sum(gcd(i, 2*WIDTH) == 1 for i in range(1, WIDTH+1, 2)) == 276480,
            'wrong coverage')
    require((2**75+1)//(LIMIT+1) == 34260292532
            and (2**75+1)//(2**22+1)**3 == 511, 'complementary factor')
    exceptions(73, 2**22, 17832878)
    exceptions(75, 10**6, 5377206)
    for r in range(1, 960, 48):
        require((r % 32 == 17 or r % 64 == 33) == (r % 192 != 1)
                and ((r % 192 == 1 and r % 5 == 1) == (r == 1)), 'wrong cover')
    old = json.loads(RECORD.read_text())
    e = tower_exponent()
    require(e.bit_length() == 6395583 and
            sha256(e.to_bytes((e.bit_length()+7)//8, 'big')).hexdigest() == record['exponent'],
            'tower exponent')
    for k, row in zip((2, 4), record['tower'], strict=True):
        x = tuple(map(mpz, row['trace']))
        require(len(x) == k and all(0 <= c < n for c in x), 'invalid power trace')
        if replay:
            require(x == lucas(start(n, root, k), e, *algebra(n, root, k)), 'tower trace')
        check_product(n, root, x, row['product'], replay)
    for i, value in zip((2, 3), record['fifth'], strict=True):
        x = tuple(map(mpz, old['branches'][i]['trace']))
        require(len(x) == 2 and (x[1] == 0) == (i == 2), 'wrong fifth-root trace')
        if replay:
            require(x == power_trace(initial(COFACTOR)[i], old_exponent(), COFACTOR, None),
                    'fifth-root trace')
        # In the quadratic algebra b^2=2+s, s=3 gives b^2=5.
        check_product(n, mpz(3), x, value, replay)
    print('Four projected products checked. Both planted factors recovered.')


def check_product(n, s, x, value, replay):
    z = int(value)
    require(0 < z < n and gcd(z, n) == 1, 'nonunit product')
    if replay:
        require(product(n, *tables(n, s, x, WIDTH, ROWS)) == z, 'product mismatch')
        print('Product replayed', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--minus', action='store_true')
    parser.add_argument('--plus', action='store_true')
    parser.add_argument('--ecm', default='ecm')
    args = parser.parse_args()
    record = json.loads(DATA.read_text())
    minus(record['window'], args)
    plus(record, args.plus)
