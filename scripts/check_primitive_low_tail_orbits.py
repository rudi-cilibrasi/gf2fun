"""Verify three primitive pentanomials, their projective orbits, and the affine-space bound."""
import argparse
from binascii import hexlify
from contextlib import nullcontext
import gzip
import hashlib
import json
from math import comb, prod
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import urllib.request

from flint import fmpz

from check_primo_certificate import GP_CHECK, primo_steps
from check_130439 import SQUARE_DIGITS

DATA = Path(__file__).resolve().parents[1] / "data/primitive-low-tail-projective-orbits.json"


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def affine_bound(n, factors, parameters):
    k = 1 << (parameters["dimension"]-1)
    m = parameters["cutoff"]
    denominator = parameters["odds_bound_denominator"]
    phi = prod(p-1 for p in factors)
    group = (1 << n)-1
    require((group-phi)*denominator < phi, "odds bound failed")
    b = (k+denominator-1)//denominator
    require(0 < b < m and comb(k, b)*denominator**(m-b+1) > k*comb(k-1, m),
            "nonpositive sieve minorant")
    mass = (1 << len(factors))-1
    upper = (1+k*mass)**m
    error = ((2*m)*(1 << ((n+1)//2)) + k)*(1+k*mass)*upper**2
    require((1 << n) > error + k*upper**2, "affine sieve error too large")


def packed_pair(n, taps, exponent):
    # Each nibble expands to one byte in a square over F_2.
    low = (1 << n)-1
    tail = 1 + sum(1 << i for i in taps)

    def square(value):
        raw = hexlify(value.to_bytes((value.bit_length()+7)//8, "big"))
        value = int.from_bytes(raw.translate(SQUARE_DIGITS), "big")
        while high := value >> n:
            value = (value & low) ^ high
            for i in taps:
                value ^= high << i
        return value

    def times_x(value):
        value <<= 1
        return (value & low) ^ tail if value >> n else value

    x = x1 = 1
    for digit in bin(exponent)[2:]:
        x, x1 = square(x), square(x1)
        if digit == "1":
            x, x1 = times_x(x), x1 ^ times_x(x1)
    return x, x1


def archive_path(identifier, cache):
    archive = cache / f"{identifier}.cert.gz"
    if archive.exists():
        return archive
    cache.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=cache) as tmp:
        download = Path(tmp) / archive.name
        with urllib.request.urlopen(f"https://factordb.com/cert/{identifier}", timeout=90) as source:
            with gzip.open(download, "wb") as output:
                shutil.copyfileobj(source, output)
        download.replace(archive)
    return archive


def check_certificate(p, row, cache, gp, mode):
    archive = archive_path(row["certificate_id"], cache)
    with gzip.open(archive, "rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    require(digest == row["certificate_sha256"], "unexpected integer certificate")
    steps = primo_steps(archive, p)
    require(len(steps) == row["certificate_steps"] and steps[-1][1] == row["terminal_prime"],
            "certificate length or terminal prime disagrees")
    suffix = row["locally_replayed_suffix"]
    require(0 < suffix <= len(steps), "invalid suffix length")
    first = 0 if mode == "full" else len(steps)-suffix
    for pos in range(first, len(steps), 16):
        batch = json.dumps(steps[pos:pos+16], separators=(",", ":"))
        command = GP_CHECK + f"print(vecmin(parapply(checkstep,{batch})));\n"
        replay = subprocess.run([gp, "-qf", "-s", "192M"], input=command, text=True,
                                capture_output=True, check=True)
        require(not replay.stderr.strip() and replay.stdout.strip() == "1",
                f"integer certificate arithmetic failed at step {pos+1}")
    return len(steps)-first


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path, help="compiled check_primitive_low_tail_orbits.cpp")
    parser.add_argument("--packed", action="store_true", help="also compare independent packed-polynomial projections")
    parser.add_argument("--degree", type=int, choices=(82939, 86371, 87691))
    parser.add_argument("--prime-proof", choices=("suffix", "full"),
                        help="check all integer-certificate links and the chosen arithmetic steps")
    parser.add_argument("--cache", type=Path, help="cache downloaded integer certificates")
    parser.add_argument("--gp", default="gp", help="PARI/GP executable for --prime-proof")
    args = parser.parse_args()
    sys.set_int_max_str_digits(0)
    data = json.loads(DATA.read_text())
    require(set(data) == {"82939", "86371", "87691"}, "incorrect degree list")
    cache_context = nullcontext(args.cache) if args.cache else tempfile.TemporaryDirectory()
    with cache_context as cache:
        for key, row in data.items():
            n = int(key)
            if args.degree is not None and n != args.degree:
                continue
            G = (1 << n)-1
            small = row["small_prime_factors"]
            p, rem = divmod(G, prod(small))
            factors = [*small, p]
            require(not rem and len(set(factors)) == len(factors)
                    and len(str(p)) == row["cofactor_decimal_digits"]
                    and all(fmpz(t).is_prime() for t in [n, *small]),
                    "incorrect group factorization")
            affine_bound(n, factors, row["primitive_affine_space"])
            require(n % 8 == 3 and n % 3 == 1, "Swan or quadratic-factor condition failed")
            request = " ".join(map(str, [n, *row["taps"], len(factors), *factors])) + "\n"
            native = subprocess.run([args.backend.resolve()], input=request, text=True,
                                    capture_output=True, check=True)
            expected = [[n, t.bit_length(), *w, *u] for t, w, u in
                        zip(factors, row["projection_weights"], row["affine_span_weights"], strict=True)]
            require([list(map(int, line.split())) for line in native.stdout.splitlines()] == expected,
                    "field projection weights disagree")
            if args.packed:
                require(packed_pair(n, row["taps"], G) == (1, 1), "packed full powers disagree")
                width = (n+7)//8
                for prime, digest in zip(factors, row["projection_sha256"], strict=True):
                    pair = packed_pair(n, row["taps"], G//prime)
                    raw = b"".join(t.to_bytes(width, "little") for t in pair)
                    require(hashlib.sha256(raw).hexdigest() == digest, "packed field projections disagree")
            dimension = row["primitive_affine_space"]["dimension"]
            print(f"{n}: minimum weight five. All six projective images have order 2^{n}-1 "
                  f"and lie in a primitive affine space of dimension {dimension}.", flush=True)
            if args.prime_proof:
                checked = check_certificate(p, row, Path(cache), args.gp, args.prime_proof)
                print(f"Verified {checked} arithmetic steps, all links, and the terminal prime "
                      f"of the {row['certificate_steps']}-step certificate.", flush=True)


if __name__ == "__main__":
    main()
