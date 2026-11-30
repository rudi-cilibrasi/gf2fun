"""Verify the two elliptic cardinalities, a restricted factor sieve and a 361-digit prime.

The default replays both progression products and the ECPP chain. Use --gp
for a second ECPP replay with PARI, or --receipts-only to skip the expensive
products. The sieve reuses the FLINT block algorithm in batch_degree_1229.
"""

import argparse
import gzip
import json
import math
from pathlib import Path
import subprocess

from flint import fmpz


DEGREE = 1229
SMALL_E0 = (2, 2, 2459, 230757041, 451777943)
SMALL_E1 = (5, 833758517)
PRIME_FLOOR = 1 + 2 * DEGREE * 2**40
DATA = Path(__file__).resolve().parents[1] / "data" / "degree-1229-quadratic-elliptic-primes.json.gz"


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def cardinalities():
    """Return (#E0, #E1) over GF(2^1229) for base-field traces -1 and -2."""
    def count(trace):
        previous, current = 2, trace
        for _ in range(2, DEGREE + 1):
            previous, current = current, trace * current - 2 * previous
        return 2**DEGREE + 1 - current

    return count(-1), count(-2)


def add(left, right, a, n):
    """Add affine points with only unit divisions, valid modulo every prime dividing n."""
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if (y + v) % n == 0:
            return None
        check(y == v, "incompatible equal-x points in ECPP addition")
        slope = (3 * x * x + a) * pow(2 * y, -1, n) % n
    else:
        slope = (v - y) * pow(u - x, -1, n) % n
    z = (slope * slope - x - u) % n
    return z, (slope * (x - z) - y) % n


def multiply(k, point, a, n):
    result = None
    for bit in bin(k)[2:]:
        result = add(result, result, a, n)
        if bit == "1":
            result = add(result, point, a, n)
    return result


def check_ecpp(chain, expected, expected_length=51):
    """Force a prime-order point exceeding Hasse's bound at any p <= sqrt(n)."""
    check(len(chain) == expected_length and chain[0][0] == expected, "wrong ECPP target")
    n, trace, c, _, _ = chain[-1]
    q = (n + 1 - trace) // c
    check(2 < q < 2**64 and fmpz(q).is_prime(), "the ECPP terminal is composite")
    for n, trace, c, a, (x, y) in reversed(chain):
        check(n > q and c > 0 and n + 1 - trace == q * c, "broken ECPP chain")
        # This convenient integer sufficient bound is slightly stronger than required.
        check(q > (math.isqrt(math.isqrt(n)) + 2)**2, "ECPP prime below Hasse threshold")
        b = (y*y - x**3 - a*x) % n
        check(math.gcd(n, 6 * (4*a**3 + 27*b*b)) == 1, "bad reduction in ECPP chain")
        point = multiply(c, (x % n, y % n), a, n)
        check(point is not None and multiply(q, point, a, n) is None, "wrong ECPP point order")
        q = n


def pari_check(chain, gp):
    encoded = json.dumps(chain, separators=(",", ":"))
    replay = subprocess.run([gp, "-qf"], input=f"print(primecertisvalid({encoded}));\n",
                            text=True, capture_output=True, check=True)
    check(replay.stdout.splitlines() == ["1"], "PARI rejected the ECPP proof")


def sieve(rows, n0, residual, recompute):
    """Every prime p of residual is 1 mod 2458.

    For such a p one root alpha of T^2+T+2 in GF(p^2) obeys
    alpha^1229=1, since n0=(1-alpha^1229)(1-beta^1229) modulo p.
    Its order is 1229 since 1229 is prime and p does not divide 4.
    If alpha is outside GF(p), beta=alpha^p, so (alpha*beta)^1229=1
    gives p | 2^1229-1, excluded by the verified gcd. Thus 1229 | p-1.
    These p are odd, proving the progression.
    """
    check(len(rows) == 2, "expected two progression products")
    for row, k, modulus, divisor in zip(rows, (15, 20), (n0 // (4*2459), residual),
                                        (230757041 * 451777943, 1), strict=True):
        step = 2 * DEGREE
        check(row["log_block"] == k and row["step"] == step
              and row["bound"] == 1 + step * 2**(2*k), "wrong progression bounds")
        residue = row["product"]
        check(0 <= residue < modulus and math.gcd(residue, modulus) == row["gcd"] == divisor,
              "wrong progression product gcd")
        if recompute:
            from batch_degree_1229 import block_product
            check(block_product(modulus, step, k, method="lagrange") == residue,
                  "wrong product residue")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", nargs="?", const="gp", help="also use PARI/GP to verify the ECPP certificate")
    parser.add_argument("--receipts-only", action="store_true", help="skip recomputing the progression products")
    args = parser.parse_args()
    with gzip.open(DATA, "rt") as stream:
        receipt = json.load(stream)
    n0, n1 = cardinalities()
    check(n1 == 2**DEGREE - 2**615 + 1, "wrong supersingular cardinality")
    check(math.gcd(n0*n1, 2**DEGREE-1) == 1, "unexpected common factor with the field group")
    check(all(fmpz(p).is_prime() for p in (*SMALL_E0, *SMALL_E1, DEGREE)), "a small factor is composite")
    small0, small1 = math.prod(SMALL_E0), math.prod(SMALL_E1)
    residual, rem0 = divmod(n0, small0)
    prime, rem1 = divmod(n1, small1)
    check(rem0 == rem1 == 0 and math.gcd(residual, small0) == math.gcd(prime, small1) == 1,
          "incorrect factor multiplicities")
    check(len(str(residual)) == 349 and pow(2, residual-1, residual) != 1,
          "missing compositeness witness for the residual")
    check(len(str(prime)) == 361, "wrong prime size")
    chain = receipt["trace_minus_two_ecpp"]
    check_ecpp(chain, prime)
    if args.gp:
        pari_check(chain, args.gp)
    print("E1 = 5 * 833758517 * P361. All three factors are prime.", flush=True)
    print("E0 = 4 * 2459 * 230757041 * 451777943 * C349. C349 is composite.", flush=True)
    sieve(receipt["trace_minus_one_progressions"], n0, residual, not args.receipts_only)
    if args.receipts_only:
        print("Both archived progression residues have the claimed gcds.")
    else:
        check(residual < PRIME_FLOOR**23, "cofactor exceeds the prime-count bound")
        print(f"Every prime divisor of C349 exceeds {PRIME_FLOOR:,}.")
        print("C349 has between two and 22 prime factors, counted with multiplicity.")


if __name__ == "__main__":
    main()
