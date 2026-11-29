"""Bound the largest prime factor of (p-1)/2458 for p | C and p <= 2^73.

Let K=floor((2^73-1)/2458), H=floor(cuberoot(K)), and Y=floor(sqrt(K)).
For k <= K, remove all powers of primes <= H. At most two prime factors
remain, counted with multiplicity. If there are two, at least one is <= Y.
Thus E, formed from maximal small prime powers and one copy of each prime
in (H,Y], leaves k/gcd(k,E) equal to 1 or a prime q > H.

For x=3^(2458 E), this bounds the order of x modulo p to 1 or q. A unit
gcd for x-1 excludes order 1. GMP-ECM's fast P-1 stage 2 covers odd q
coprime to its wheel P throughout its reported effective interval
(pm1fs2.c, test_P and the stage-2 product loop). Check every product's
gcd, the interval, the wheel, and that stage 1 left our base unchanged.

After excluding q <= B1, any remaining q occurs once in k, and k/q <=
K/(B1+1). Replacing E by lcm(1,...,floor(K/(B1+1))) suffices for the
next interval. The same argument applies at the next interval boundary.

With --independent-low, a separate exact polynomial convolution computes
the product of x^k-1 for every 1 <= k <= B1. A unit gcd then proves that
the order of x modulo every prime divisor of C exceeds B1.

The universal stage treats all p | C. If every prime divisor of
k=(p-1)/2458 were <= 10^7, k would divide the product of all maximal
prime powers with base <= 10^7 and size <= (C-1)/2458. A unit gcd for
the corresponding residue minus one excludes this possibility. The
remaining part of k is supported on primes > 10^7. If it were <= 10^14,
it would be a single prime, detected by a second stage through 10^14.

The linear stage removes every prime dividing |GL(1229,2)| from the
order of the universal base. It tests that the remaining order modulo
every prime divisor of C still exceeds 10^14.

Requires GMP-ECM 7.0.5 and the dependencies of check_1229_prime_power_exceptions.
Run with an ecm executable on PATH, or supply its path using --ecm.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
from collections import Counter
from math import gcd, isqrt
from pathlib import Path

import gmpy2
from flint import fmpz, fmpz_mod_poly_ctx

from check_1229_prime_power_exceptions import (
    B1, BLOCK, COFACTOR, MAX_INDEX, REMAINDER, STEP, balanced_product,
    maximal_power, prime_interval,
)


H = int(gmpy2.iroot(MAX_INDEX, 3)[0])
Y = isqrt(MAX_INDEX)
UNIVERSAL_LIMIT = 10**7
FIRST_BASE_CHAIN_SHA256 = "30a43a8188216e971715fc0075d86cae0f4571f447ee981d7af462690a34c678"
ARCHIVE = Path(__file__).resolve().parents[1] / "data/degree-1229-cofactor-shapes.json"
WINDOWS = {
    "low": (H, B1, 1500),
    "middle": (B1, 10**14, 1500),
    "high": (10**14, 10**15, 6000),
}


def first_base():
    residue = gmpy2.powmod(3, STEP, COFACTOR)
    digest = hashlib.sha256()
    for lo in range(2, Y + 1, BLOCK):
        hi = min(lo + BLOCK - 1, Y)
        powers = (maximal_power(p, MAX_INDEX) if p <= H else p
                  for p in prime_interval(lo, hi))
        residue = gmpy2.powmod(residue, balanced_product(powers), COFACTOR)
        digest.update(f"{lo} {hi} {residue}\n".encode("ascii"))
    if digest.hexdigest() != FIRST_BASE_CHAIN_SHA256:
        raise ArithmeticError("the common-base residue chain differs from the archived run")
    return int(residue)


def later_base(lower):
    limit = MAX_INDEX // (lower + 1)
    powers = (maximal_power(p, limit) for p in prime_interval(2, limit))
    return int(gmpy2.powmod(3, STEP * balanced_product(powers), COFACTOR))


def universal_base():
    bound = (COFACTOR-1) // STEP
    residue = gmpy2.powmod(3, STEP, COFACTOR)
    block = 250_000
    for lo in range(2, UNIVERSAL_LIMIT+1, block):
        hi = min(lo+block-1, UNIVERSAL_LIMIT)
        powers = (maximal_power(p, bound) for p in prime_interval(lo, hi))
        residue = gmpy2.powmod(residue, balanced_product(powers), COFACTOR)
    return int(residue)


def universal_base_by_layers():
    """Group the same maximal prime powers by their exponent using GMP primorials."""
    bound = (COFACTOR-1) // STEP
    cutoffs = Counter(min(UNIVERSAL_LIMIT, int(gmpy2.iroot(bound, a)[0]))
                      for a in range(1, bound.bit_length()))
    residue = gmpy2.powmod(3, STEP, COFACTOR)
    for cutoff, repeat in cutoffs.items():
        primorial = gmpy2.primorial(cutoff)
        for _ in range(repeat):
            residue = gmpy2.powmod(residue, primorial, COFACTOR)
    return int(residue)


def linear_base(universal):
    odd_part = balanced_product((1 << i)-1 for i in range(1, STEP//2+1))
    bound = (COFACTOR-1) // STEP
    multiplicity = 0
    while (UNIVERSAL_LIMIT+1)**(multiplicity+1) <= bound:
        multiplicity += 1
    residue = universal
    for _ in range(multiplicity):
        residue = gmpy2.powmod(residue, odd_part, COFACTOR)
    return int(residue)


def wheel_primes(wheel):
    if wheel < 1:
        raise ValueError("invalid stage-two wheel")
    p = 2
    while p*p <= wheel:
        if wheel % p == 0:
            yield p
            while wheel % p == 0:
                wheel //= p
        p += 1
    if wheel > 1:
        yield wheel


def geometric_product(modulus, base, width, rows):
    """Return the ordinary product of base**k-1 for 1 <= k <= width*rows.

    Write y=x^width and F(Z)=prod(Z-x^i,0<=i<width). Its coefficient at
    width-j is (-1)^j*x^binom(j,2)*[width choose j]_x. With
    S[j]=prod(1-x^i,j<i<=width), multiplying by S[0] changes the
    Gaussian binomial to S[j]*S[width-j]. A chirp convolution evaluates
    S[0]*F(y^b) at b=1,...,rows using bj=binom(b+j,2)-binom(b,2)-binom(j,2).
    """
    modulus, x = fmpz(modulus), fmpz(base)
    ring = fmpz_mod_poly_ctx(modulus)
    y = pow(x, width, modulus)
    inverse_x, inverse_y = pow(x, -1, modulus), pow(y, -1, modulus)
    suffix = [None] * (width + 1)
    suffix[width] = fmpz(1)
    power = y
    for j in range(width, 0, -1):
        suffix[j-1] = suffix[j] * (1-power) % modulus
        power = power * inverse_x % modulus
    scale = suffix[0]
    if scale.gcd(modulus) != 1:
        raise ArithmeticError(f"geometric denominator gcd {scale.gcd(modulus)}")
    # Reversed coefficients, scaled by y^(-binom(width-j,2)).
    coefficients = []
    weight = pow(inverse_y, width*(width-1)//2, modulus)
    ratio, ratio_step = -pow(y, width-1, modulus), x * inverse_y % modulus
    for j in range(width+1):
        coefficients.append(suffix[j] * suffix[width-j] * weight % modulus)
        weight = weight * ratio % modulus
        ratio = ratio * ratio_step % modulus
    del suffix
    polynomial = ring(coefficients)
    del coefficients
    # The coefficient at width+b-1 evaluates at Z=y^b, scaled by y^binom(b,2).
    chirp = []
    term, ratio = fmpz(1), y
    for _ in range(width+rows):
        chirp.append(term)
        term = term * ratio % modulus
        ratio = ratio * y % modulus
    values = polynomial.mul_low(ring(chirp), width+rows)
    del chirp, polynomial
    raw = values[width]
    for j in range(width+1, width+rows):
        raw *= values[j]
    # F(y^b) contributes the unit x^binom(width,2) per row.
    units = pow(scale, rows, modulus) * pow(y, (rows+1)*rows*(rows-1)//6, modulus)
    units = units * pow(x, rows*width*(width-1)//2, modulus) % modulus
    return int(int(raw) * pow(units, -1, modulus) % modulus)


def product_digest(products):
    return hashlib.sha256("".join(f"{v}\n" for v in products).encode("ascii")).hexdigest()


def check_window_numbers(base, lower, upper, low, high, wheel, products):
    if low > lower or high < upper:
        raise ValueError("incomplete stage-two interval")
    if not 0 < base < COFACTOR or gcd(base, COFACTOR) != 1 or gcd(base-1, COFACTOR) != 1:
        raise ArithmeticError("stage-one gcd differs from 1")
    if any(p > lower for p in wheel_primes(wheel)):
        raise ArithmeticError("a wheel prime is inside the requested interval")
    for value in products:
        if not 0 <= value < COFACTOR or gcd(value, COFACTOR) != 1:
            raise ArithmeticError(f"stage-two product has gcd {gcd(value, COFACTOR)}")


def extract_products(output):
    return [int(v) for v in re.findall(r"^Product of R\[i\] = (\d+)$", output, re.MULTILINE)]


def stage_parameters(output):
    shape = re.findall(r"^P = (\d+), l = (\d+), s_1 = (\d+), k = s_2 = (\d+), m_1 = (-?\d+)$",
                       output, re.MULTILINE)
    if len(shape) != 1:
        raise ValueError("missing or ambiguous stage-two parameters")
    return tuple(map(int, shape[0]))


def effective_interval(wheel, length, first_size, count, start):
    """Recover the covered interval from the CRT set maxima in sets_long.c."""
    if wheel < 3 or wheel % 2 == 0 or not 0 < first_size < length:
        raise ValueError("invalid wheel or evaluation dimensions")
    phi, maximum = wheel, 0
    for p in wheel_primes(wheel):
        power = p
        while wheel % (power*p) == 0:
            power *= p
        phi = phi // p * (p-1)
        local = (power+p)//2-2 if p % 4 == 1 else (power-1)//2
        maximum += wheel // power * local
    if first_size*count != phi:
        raise ValueError("the evaluation sets do not cover the wheel's units")
    rows = length - first_size
    return ((2*start-1)*wheel + 2*maximum + 1,
            (2*(start+rows)+1)*wheel - 2*maximum - 1)


def check_output(output, base, lower, upper):
    def fields(pattern):
        matches = re.findall(pattern, output, flags=re.MULTILINE)
        if len(matches) != 1:
            raise ValueError(f"expected a single output line matching {pattern}")
        return matches[0]

    fields(r"^GMP-ECM 7\.0\.5 .*\[P-1\]$")
    if int(fields(r"^Input number is (\d+) .*")) != COFACTOR:
        raise ValueError("wrong input cofactor")
    low, high, input_base = map(int, fields(
        r"^Using B1=1, B2=(-?\d+)-(\d+), polynomial x\^1, x0=(\d+)$"))
    if input_base != base or int(fields(r"^x=(\d+)$")) != base:
        raise ValueError("stage one changed the requested base")
    wheel, length, first_size, count, start = stage_parameters(output)
    if effective_interval(wheel, length, first_size, count, start) != (low, high):
        raise ValueError("printed bounds disagree with the stage-two geometry")
    products = extract_products(output)
    indices = [(int(i), int(n)) for i, n in
               re.findall(r"^Multi-point evaluation (\d+) of (\d+):$", output, re.MULTILINE)]
    if count < 1 or len(products) != count or indices != [(i, count) for i in range(1, count+1)]:
        raise ValueError("one or more stage-two products are missing")
    fields(r"^Step 2 took \d+ms.*$")
    check_window_numbers(base, lower, upper, low, high, wheel, products)
    return low, high, wheel, count, product_digest(products)


def window_record(output, base, lower, upper):
    lo, hi, wheel, count, digest = check_output(output, base, lower, upper)
    _, length, first_size, _, start = stage_parameters(output)
    return {"base": str(base), "requested": [lower, upper], "effective": [lo, hi], "wheel": wheel,
            "length": length, "first_size": first_size, "start": start, "count": count,
            "products": list(map(str, extract_products(output))), "sha256": digest}


def check_archive(record, *, derived_bases=False):
    intervals = {label: (lo, hi) for label, (lo, hi, _) in WINDOWS.items()}
    intervals["universal"] = (UNIVERSAL_LIMIT, UNIVERSAL_LIMIT**2)
    intervals["linear"] = intervals["universal"]
    if (int(record["cofactor"]) != COFACTOR or set(record["windows"]) != set(intervals)
            or record["geometric_bound"] != B1):
        raise ValueError("incorrect cofactor, windows or geometric interval")
    value = int(record["geometric_product"])
    if not 0 <= value < COFACTOR or gcd(value, COFACTOR) != 1:
        raise ValueError("invalid stored geometric product")
    for label, (lower, upper) in intervals.items():
        row = record["windows"][label]
        products = list(map(int, row["products"]))
        if (row["requested"] != [lower, upper] or row["count"] != len(products) or not products
                or row["sha256"] != product_digest(products)):
            raise ValueError(f"incorrect stored {label} interval or products")
        derived = effective_interval(row["wheel"], row["length"], row["first_size"],
                                     row["count"], row["start"])
        if tuple(row["effective"]) != derived:
            raise ValueError(f"incorrect stored {label} stage-two geometry")
        check_window_numbers(int(row["base"]), lower, upper, *row["effective"], row["wheel"], products)
    if derived_bases:
        for label in ("middle", "high"):
            if later_base(intervals[label][0]) != int(record["windows"][label]["base"]):
                raise ArithmeticError(f"incorrect stored {label} base")
        universal = int(record["windows"]["universal"]["base"])
        if linear_base(universal) != int(record["windows"]["linear"]["base"]):
            raise ArithmeticError("incorrect linear-group base")


def run_window(args, label, lower, upper, base, memory):
    command = [args.ecm, "-v", "-v", "-pm1", "-x0", str(base), "-maxmem",
               str(min(memory, args.maxmem or memory)), "1", f"{lower}-{upper}"]
    output = subprocess.run(command, input=f"{COFACTOR}\n", text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, env={**os.environ, "OMP_NUM_THREADS": "1"})
    if args.transcripts:
        (args.transcripts / f"{label}.log").write_text(output.stdout)
    output.check_returncode()
    record = window_record(output.stdout, base, lower, upper)
    print(f"{label}: {record['effective']}, P={record['wheel']}, {record['count']} unit products, "
          f"SHA-256 {record['sha256']}", flush=True)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ecm", default="ecm")
    parser.add_argument("--stage", choices=["all", *WINDOWS, "universal", "linear"], default="all")
    parser.add_argument("--maxmem", type=int, help="cap GMP-ECM memory in megabytes")
    parser.add_argument("--transcripts", type=Path, help="save the raw stage-two output")
    parser.add_argument("--independent-low", action="store_true",
                        help="also multiply all base^k-1 for 1 <= k <= B1 using FLINT")
    parser.add_argument("--independent-universal", action="store_true",
                        help="also recompute the all-prime base from GMP primorials")
    parser.add_argument("--check-archive", action="store_true", help="audit the stored bounds and gcds")
    parser.add_argument("--write-certificate", type=Path, help="save regenerated residues as JSON")
    args = parser.parse_args()
    if REMAINDER or not H**3 <= MAX_INDEX < (H+1)**3:
        raise ArithmeticError("incorrect cofactor or index bounds")
    if args.maxmem is not None and args.maxmem < 1:
        parser.error("--maxmem must be positive")
    if args.check_archive:
        check_archive(json.loads(ARCHIVE.read_text()), derived_bases=True)
        print("The stored intervals, product digests, gcds and three derived bases pass.")
        return
    if args.write_certificate and (args.stage != "all" or not args.independent_low):
        parser.error("--write-certificate requires all stages and --independent-low")
    if args.transcripts:
        args.transcripts.mkdir(parents=True, exist_ok=True)
    record = {"cofactor": str(COFACTOR), "windows": {}, "geometric_bound": B1}
    if args.stage in ("all", "universal", "linear"):
        universal = universal_base()
        if gcd(universal-1, COFACTOR) != 1:
            raise ArithmeticError("universal prime-power exponent has nonunit gcd")
        if args.independent_universal and universal_base_by_layers() != universal:
            raise ArithmeticError("independent universal prime-power exponent differs")
        print(f"Every prime p | C has a prime divisor of (p-1)/{STEP} above "
              f"{UNIVERSAL_LIMIT}. Modular residue {universal}.", flush=True)
        if args.stage != "linear":
            record["windows"]["universal"] = run_window(
                args, "universal", UNIVERSAL_LIMIT, UNIVERSAL_LIMIT**2, universal, 1500)
            print(f"For every prime p | C, the product with multiplicity of the primes above "
                  f"{UNIVERSAL_LIMIT} in (p-1)/{STEP} exceeds {UNIVERSAL_LIMIT**2}.", flush=True)
        if args.stage != "universal":
            linear = linear_base(universal)
            record["windows"]["linear"] = run_window(
                args, "linear", UNIVERSAL_LIMIT, UNIVERSAL_LIMIT**2, linear, 1500)
            print(f"The bound on the order holds after removing every prime divisor of "
                  f"|GL({STEP//2},2)|.", flush=True)
    for label, (lower, upper, memory) in WINDOWS.items():
        if args.stage not in (label, "all"):
            continue
        base = first_base() if label == "low" else later_base(lower)
        if label == "low" and args.independent_low:
            width = 10**6
            assert B1 % width == 0
            residue = geometric_product(COFACTOR, base, width, B1 // width)
            if gcd(residue, COFACTOR) != 1:
                raise ArithmeticError("independent low product has nonunit gcd")
            record["geometric_product"] = str(residue)
            print(f"Exact geometric product through {B1}: {residue}", flush=True)
        record["windows"][label] = run_window(args, label, lower, upper, base, memory)
    if args.stage == "all":
        limit = WINDOWS["high"][1]
        print(f"Every prime p | C up to 2^73 has p=1+{STEP}*t*q with q prime > {limit} "
              f"and t <= {MAX_INDEX // (limit + 1)}.")
    if args.write_certificate:
        check_archive(record)
        args.write_certificate.write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    main()
