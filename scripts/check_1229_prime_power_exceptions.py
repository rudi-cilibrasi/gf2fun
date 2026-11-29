"""Exclude repeated large prime powers in small possible factors of the degree-1229 cofactor.

Write p = 1 + 2458*k for a prime divisor p <= 2^73. If a prime power r^a
with a >= 2 and r^a > B1 divides k, then r <= sqrt(MAX_INDEX) and
t = k/r^a <= MAX_INDEX/(B1+1). The initial exponent is divisible by 2458*t.
One block exponent is divisible by r^a, so Fermat's theorem would put p in
that block's gcd. The verifier checks that every gcd is one.

Since MAX_INDEX < min(B1^2, B2), every remaining k divides lcm(1,...,B1)
times at most one prime between B1 and B2. Concluding that p exceeds 2^73
requires a separate unit gcd for the ordinary two-stage P-1 computation.

Replay with uv run --no-project --with gmpy2 --with python-flint==0.9.0 python
scripts/check_1229_prime_power_exceptions.py --workers 8
"""
import argparse
import hashlib
from concurrent.futures import ProcessPoolExecutor
from itertools import islice
from math import gcd, isqrt, prod

import gmpy2
from check_degree_1229 import COFACTOR, N, REMAINDER


STEP = 2 * N
B1 = 1_300_000_000_000
B2 = 13_003_635_092_095_477_830
FACTOR_BOUND = 2**73
MAX_INDEX = (FACTOR_BOUND - 1) // STEP
BLOCK = 4_000_000
RESIDUE_SHA256 = "0aa536925a6d044b5dc778d656491416c482cb41ae26d0ebeee578907b96c4f9"


def prime_interval(lo, hi):
    """Sieve the primes in the closed interval."""
    sieve = bytearray(b'\x01') * (hi - lo + 1)
    for p in range(2, isqrt(hi) + 1):
        if lo <= p <= hi and not sieve[p - lo]:
            continue
        first = max(((lo + p - 1) // p) * p, p*p)
        if first <= hi:
            sieve[first-lo::p] = b'\x00' * ((hi-first)//p + 1)
    return (lo + i for i in range(len(sieve)) if sieve[i])


def maximal_power(p, bound):
    power = p
    while power <= bound // p:
        power *= p
    return power


def balanced_product(values):
    parts = []
    while group := tuple(islice(values, 256)):
        parts.append(gmpy2.mpz(prod(group)))
    while len(parts) > 1:
        paired = [parts[i] * parts[i+1] for i in range(0, len(parts)-1, 2)]
        if len(parts) % 2:
            paired.append(parts[-1])
        parts = paired
    return parts[0] if parts else gmpy2.mpz(1)


def check_block(task):
    lo, hi, base = task
    primes = prime_interval(lo, hi)
    if lo**3 > MAX_INDEX:
        exponent = balanced_product(primes)**2
    else:
        exponent = balanced_product(maximal_power(p, MAX_INDEX) for p in primes)
    residue = int(gmpy2.powmod(base, exponent, COFACTOR))
    divisor = gcd(residue-1, COFACTOR)
    if divisor != 1:
        raise ArithmeticError(f"block [{lo}, {hi}] has gcd {divisor}")
    return lo, hi, residue


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--residues", action="store_true", help="print each block and its residue")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    if REMAINDER or gcd(3, COFACTOR) != 1 or not MAX_INDEX < min(B1**2, B2):
        raise ArithmeticError("incorrect P-1 or cofactor parameters")
    t_bound = MAX_INDEX // (B1 + 1)
    small = balanced_product(maximal_power(p, t_bound) for p in prime_interval(2, t_bound))
    base = int(gmpy2.powmod(3, STEP * small, COFACTOR))
    limit = isqrt(MAX_INDEX)
    tasks = [(lo, min(lo + BLOCK - 1, limit), base) for lo in range(2, limit + 1, BLOCK)]
    digest = hashlib.sha256()
    with ProcessPoolExecutor(args.workers) as pool:
        for lo, hi, residue in pool.map(check_block, tasks):
            line = f"{lo} {hi} {residue}\n"
            digest.update(line.encode("ascii"))
            if args.residues:
                print(line, end="", flush=True)
    if digest.hexdigest() != RESIDUE_SHA256:
        raise ArithmeticError("block residues differ from the original run")
    print(f"All prime-power exceptions through {FACTOR_BOUND} excluded by {len(tasks)} coprime residues.")


if __name__ == "__main__":
    main()
