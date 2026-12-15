"""Decode a bounded integer into degree-1229 cofactor primes.

--code is an integer in the combined enumeration, starting at zero.
--replay checks the full wheel interval at multiplier 10^20.
--encode takes an already known factorization of C, with repetitions.
"""

import argparse
from functools import lru_cache
from math import gcd, prod

import gmpy2
from check_1229_bridge import STEP, C, J
from check_1229_eleven_stripped import SHIFT, D, initial, prime, require
from flint import fmpz_mod_poly_ctx, fmpz_poly

W = 4 * 3 * 5 * 7 * 11 * 13 * 17
STRIDE = 4 * W
ROWS = 2**19
WIDTH = STRIDE * ROWS
FIRST = J // STEP
MINBIT = 72
TOP = 943
TILES = 1024


@lru_cache(None)
def residues():
    small = [a for a in range(W) if a % 4 in (0, 3) and gcd(1 + STEP * a, W) == 1]
    return tuple(i * W + a for i in range(4) for a in small)


def wheel(n, index, rows=ROWS):
    """Least candidate in one complete wheel interval dividing n."""
    ctx = fmpz_mod_poly_ctx(n)
    choices = residues()

    def block(lo, hi):
        if hi - lo == 1:
            return ctx([1 + STEP * choices[lo], 1])
        mid = (lo + hi) // 2
        return block(lo, mid) * block(mid, hi)

    f = block(0, len(choices))
    start = index * rows
    for i in range(0, rows, 1 << 18):
        points = [
            STEP * STRIDE * (start + j) for j in range(i, min(rows, i + (1 << 18)))
        ]
        values = f.multipoint_evaluate(points)
        for point, v in zip(points, values, strict=True):
            if gcd(int(v), n) > 1:
                for a in choices:
                    candidate = point + 1 + STEP * a
                    if candidate > 1 and n % candidate == 0:
                        return candidate
    return None


def lattice(n, lo, width, m):
    """Find the least dividing candidate using at most TILES translated bases."""
    radius = width // (2 * TILES)
    matrix = initial(n, STEP, m, lo + radius, radius)
    for left in range(lo, lo + width, 2 * radius):
        reduced, transform = matrix.lll(transform=True)
        v = [int(reduced[0, i]) for i in range(D)]
        require(
            transform * matrix == reduced
            and 0 < D * sum(c * c for c in v) < (STEP * left) ** (2 * m),
            "LLL vector",
        )
        poly = fmpz_poly([v[j] // radius**j for j in range(D)])
        for root in sorted(int(r) for r, _ in poly.roots()):
            if -radius <= root < radius:
                p = 1 + STEP * (left + radius + root)
                if n % p == 0:
                    return p
        matrix = reduced * SHIFT
    return None


@lru_cache(None)
def layout(a, t):
    # p in [2^a,2^(a+1)), current composite below 2^t.
    # In the lattice branch anchor the first block at the lower endpoint
    # so the lower bound on 1+STEP*left is valid throughout.
    low = max(FIRST, (2**a + STEP - 2) // STEP)
    high = (2 ** (a + 1) - 2) // STEP
    m = a * D // t
    b = (2 * a * m * D - t * m * (m + 1) - D * (D - 1) // 2 - (D**D).bit_length()) // (
        D * (D - 1)
    )
    if (2 * TILES << max(b, 0)) <= WIDTH:
        return low // WIDTH * WIDTH, WIDTH, 0, high // WIDTH - low // WIDTH + 1
    width = 2 * TILES << b
    return low, width, m, (high - low) // width + 1


@lru_cache(None)
def count(k, lower, t):
    if k == 1:
        return int(lower < t)
    if k * lower >= t:
        return 0
    blocks = layout(lower, t)[3]
    return count(k, lower + 1, t) + blocks * count(k - 1, lower, t - lower)


def encode(factors, t=TOP):
    factors = sorted(factors)
    require(len(factors) in range(2, 13) and prod(factors) < 2**t, "product size")
    start = sum(count(j, MINBIT, t) for j in range(len(factors) + 1, 13))
    lower = MINBIT
    for i, p in enumerate(factors):
        require(
            prime(p) and p > J and (p - 1) % STEP == 0 and p % 8 in (1, 7),
            "prime shape",
        )
        k = len(factors) - i
        if k == 1:
            break
        a = p.bit_length() - 1
        start += count(k, lower, t) - count(k, a, t)
        lo, width, _, _ = layout(a, t)
        index = ((p - 1) // STEP - lo) // width
        start += index * count(k - 1, a, t - a)
        lower, t = a, t - a
    return start


def decode(code, t=TOP):
    require(code >= 0, "negative code")
    for k in range(12, 1, -1):
        size = count(k, MINBIT, t)
        if code < size:
            break
        code -= size
    else:
        raise ValueError("code out of range")
    lower = MINBIT
    while k > 1:
        for a in range(lower, (t - 1) // k + 1):
            lo, width, m, blocks = layout(a, t)
            tail = count(k - 1, a, t - a)
            if code < blocks * tail:
                break
            code -= blocks * tail
        else:
            raise ArithmeticError("invalid suffix")
        j, code = divmod(code, tail)
        yield a, lo + j * width, width, m
        k, lower, t = k - 1, a, t - a
    require(code == 0, "terminal code")


def recover(n, code, t=TOP):
    result = []
    original = n
    for a, lo, width, m in decode(code, t):
        if n % STEP != 1 or n >= 2**t:
            return None
        p = lattice(n, lo, width, m) if m else wheel(n, lo // WIDTH)
        if not p or p.bit_length() != a + 1 or n % p or not prime(p):
            return None
        result.append(p)
        n //= p
        t -= a
    if not prime(n):
        return None
    result.append(n)
    require(original == prod(result), "product verification")
    return sorted(result)


def summary():
    require(
        D == 24 and C.bit_length() == TOP and J.bit_length() == MINBIT + 1, "bounds"
    )
    require(
        FIRST * STEP + 1 == J and WIDTH == 2141234135040 and len(residues()) == 737280,
        "wheel",
    )
    total = 0
    expected = [293, 337, 376, 410, 438, 459, 468, 468, 468, 468, 468]
    first_bits = [27, 34, 43, 53, 66, 83, 105, 137, 165, 200, 230]
    for k in range(12, 1, -1):
        size = count(k, MINBIT, TOP)
        total += size
        options = sum(n for lo, width, m, n in first_ranges(k))
        require(
            total.bit_length() == expected[12 - k]
            and options.bit_length() == first_bits[12 - k],
            "code lengths",
        )
        print(k, options.bit_length(), size.bit_length(), total.bit_length())
        for rank in (total - size, total - 1, total - size // 2):
            require(len(list(decode(rank))) == k - 1, "rank boundary")
    return total


def first_ranges(k):
    top = (int(gmpy2.iroot(C, k)[0]) - 1) // STEP
    for a in range(MINBIT, (top * STEP + 1).bit_length()):
        lo, width, m, n = layout(a, TOP)
        yield lo, width, m, min(n, 1 + (top - lo) // width)


def first_factor(code):
    require(code >= 0, "negative index")
    for lo, width, m, n in first_ranges(2):
        if code < n:
            left = lo + code * width
            p = lattice(C, left, width, m) if m else wheel(C, left // WIDTH)
            if p and 1 < p < C and C % p == 0:
                return p
            return None
        code -= n
    raise ValueError("interval out of range")


def controls(large):
    def nextp(a):
        return next(
            1 + STEP * t
            for t in range(a, a + 10000)
            if t % 4 in (0, 3) and prime(1 + STEP * t)
        )

    cases = [(223, 451), (113, 230)]
    if large:
        cases.append((465, 943))
    for a, t in cases:
        lo, width, m, _ = layout(a, t)
        p = nextp(lo + width // TILES + 1)
        q = nextp((p - 1) // STEP + 10)
        rank = encode([p, q], t)
        require(
            m > 0 and list(decode(rank, t)) == [(a, lo, width, m)], "lattice decoding"
        )
        require(recover(p * q, rank, t) == [p, q], "translated example")
    p = nextp((FIRST // WIDTH + 1) * WIDTH + 29 * STRIDE)
    q = nextp((p - 1) // STEP + 20)
    require((p, q) == (6998457319692639930953, 6998457319692640098097), "planted pair")
    for k in range(2, 13):
        factors = [p] * (k - 1) + [q]
        rank = encode(factors)
        steps = list(decode(rank))
        require(
            all(lo <= (p - 1) // STEP < lo + w for _, lo, w, _ in steps),
            "repeated prime",
        )
        if k == 3 and large:
            require(recover(p * p * q, rank) == factors, "wheel recovery")
    print("Verified rank boundaries, planted encodings and lattice recovery")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument(
        "--large",
        action="store_true",
        help="include full wheel and large lattice controls",
    )
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--code", type=int)
    choice.add_argument("--first", type=int, help="index for finding one divisor")
    choice.add_argument("--encode", type=int, nargs="+")
    args = parser.parse_args()
    summary()
    controls(args.large)
    if args.replay:
        i = 10**20 // WIDTH
        require(wheel(C, i) is None, "new divisor in reference interval")
        print("Checked all candidates from", i * WIDTH, "through", (i + 1) * WIDTH - 1)
    if args.encode:
        require(prod(args.encode) == C, "incorrect product")
        print("Code", encode(args.encode))
    if args.first is not None:
        print("Divisor", first_factor(args.first))
    if args.code is not None:
        print("Factors", recover(C, args.code))
