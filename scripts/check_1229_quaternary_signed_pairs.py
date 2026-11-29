"""Verify distinct signed pair products of the full quaternary norm catalogue.

Supply the NTL executable built from check_1229_quaternary_fibre_logs.cpp,
or use a cached list of 154-byte little-endian full logarithms in ascending
polynomial mask order. The signed-sum comparison uses CUDA (CuPy).
"""
import argparse
import hashlib
import json
from bisect import bisect_left
from pathlib import Path
from random import Random

from check_1229_quartic_norm_logs import supplements
from check_1229_quaternary_fibre_logs import RECEIPT, catalogue
from check_degree_1229 import COFACTOR, GROUP, PRIMES
from check_factor_base import DATA
from check_low_tap_frobenius import cuda_packages


BITS = 64
WORD = (1 << BITS) - 1
PARTITION = PRIMES[0]
PROJECTIONS = {"prime": PRIMES[2], "fourth": PRIMES[3], "cofactor": COFACTOR}
SOURCE = Path(__file__).with_name("quaternary_signed_pairs.cu")
RECEIPT_PATH = DATA / "degree-1229-quaternary-signed-pairs.json"


def logarithms(args, receipt):
    if args.exponents:
        data = args.exponents.read_bytes()
    else:
        table, _ = catalogue(json.loads(RECEIPT.read_text()), args.backend.resolve(), args.jobs, supplements)
        data = b"".join(e.to_bytes(154, "little") for _, e in sorted(table.items()))
    if (len(data) != 154 * receipt["size"] or
            hashlib.sha256(data).hexdigest() != receipt["logarithms_sha256"]):
        raise ArithmeticError("incorrect full quaternary logarithms")
    return [int.from_bytes(data[i:i+154], "little") for i in range(0, len(data), 154)]


def compare(exponents, modulus, buckets=None):
    cp, np = cuda_packages()
    signed = [v for e in exponents for v in (e % modulus, -e % modulus)]
    if len(set(signed)) != len(signed) or 0 in signed:
        raise ArithmeticError("signed singletons coincide or include zero")
    labels = sorted(range(len(signed)), key=lambda t: signed[t] % PARTITION)
    values = [signed[t] for t in labels]
    size = len(values)
    fractions = [(v << BITS) // modulus for v in values]
    by_fraction = {}
    for fraction, v in zip(fractions, values):
        by_fraction.setdefault(fraction, []).append(v)
    for fraction, entries in by_fraction.items():
        if any(v+w != modulus for v in entries for w in by_fraction.get(WORD-fraction, ())):
            raise ArithmeticError("an additional pair is ambiguous in the 64-bit carry test")

    residues = np.array([v % PARTITION for v in values], dtype=np.uint32)
    offsets = np.zeros(PARTITION + 1, dtype=np.uint32)
    occupancy = np.bincount(residues, minlength=PARTITION)
    offsets[1:] = np.cumsum(occupancy)
    width = int(max(occupancy)).bit_length()
    if (size << (width + 1)) >= 1 << 32:
        raise ArithmeticError("pair records exceed their 32-bit representation")
    items = np.empty(size, dtype=[("low", "<u8"), ("fraction", "<u8"), ("residue", "<u4"), ("label", "<u4")])
    items["low"] = [v & WORD for v in values]
    items["fraction"], items["residue"], items["label"] = fractions, residues, labels
    source, starts = cp.asarray(items.view(np.uint8)), cp.asarray(offsets)
    batch_size = 8
    slots = 1 << (size * size // PARTITION + 4096).bit_length()
    # An exact upper bound for every class, before the wrap filter, avoids
    # filling a probe table even on inputs with unevenly distributed residues.
    packed = int.from_bytes(b"".join(int(v).to_bytes(5, "little") for v in occupancy), "little")
    if size**2 >= 1 << 40:
        raise ArithmeticError("invalid coefficient width for the occupancy convolution")
    square = (packed * packed).to_bytes(10 * PARTITION, "little")
    def upper(bucket):
        cyclic = sum(int.from_bytes(square[5*r:5*r+5], "little") for r in (bucket, bucket+PARTITION))
        return (cyclic + int(occupancy[bucket * ((PARTITION+1)//2) % PARTITION]))//2
    upper_counts = [upper(b) for b in range(PARTITION)]
    if any(n + upper_counts[(b+modulus) % PARTITION] >= slots for b, n in enumerate(upper_counts)):
        raise ArithmeticError("a residue class could overflow its hash table")
    p = modulus % PARTITION
    while any(upper_counts[b]+upper_counts[(b+p) % PARTITION] >= slots for b in range(PARTITION)):
        slots *= 2
    tables = cp.empty((batch_size, slots), dtype=cp.uint64)
    counts = cp.empty(batch_size, dtype=cp.uint64)
    capacity = 200000
    pending = cp.empty((capacity, 3), dtype=cp.uint32)
    length = cp.empty(1, dtype=cp.uint32)
    kernel = cp.RawKernel(SOURCE.read_text(), "compare_sums", options=("-std=c++14",))
    def reflected(bucket):
        return (p - bucket) % PARTITION
    complete = buckets is None
    if complete:
        buckets = [b for b in range(PARTITION) if b <= reflected(b)]
    def decode(bucket, code):
        i = code >> (width + 1)
        wrap = (code >> width) & 1
        start = int(offsets[(bucket + wrap*p - int(residues[i])) % PARTITION])
        j = start + (code & ((1 << width) - 1))
        return tuple(sorted((labels[i], labels[j])))

    compared = fixed = 0
    equal = set()
    for i in range(0, len(buckets), batch_size):
        batch = buckets[i:i+batch_size]
        count = len(batch)
        tables[:count].fill(0)
        counts[:count].fill(0)
        length.fill(0)
        device_buckets = cp.asarray(batch, cp.uint32)
        kernel(((size+127)//128, count), (128,), (
            source, starts, np.uint32(size), np.uint32(PARTITION), np.uint32(width),
            np.uint32(slots-1), np.uint64(modulus & WORD), np.uint32(p), device_buckets,
            tables, counts, length, pending, np.uint32(capacity)))
        n = int(length.get()[0])
        if n > capacity:
            raise ArithmeticError("fingerprint match buffer overflow")
        for bucket, c1, c2 in pending[:n].get():
            lhs = decode(int(bucket), int(c1))
            rhs = decode(int(bucket), int(c2))
            if sum(signed[t] for t in lhs) % modulus == sum(signed[t] for t in rhs) % modulus:
                equal.add(tuple(sorted((lhs, rhs))))
        for b, n in zip(batch, counts[:count].get()):
            compared += int(n)
            if b == reflected(b):
                fixed += int(n)
    if complete:
        if 2*compared-fixed != 2*len(exponents)**2:
            raise ArithmeticError("incomplete signed pair coverage")
        # Count the reflection-fixed class independently with ordinary integer
        # inequalities. The input residues in each source class are sorted here.
        fixed_bucket = modulus * ((PARTITION+1)//2) % PARTITION
        classes = [sorted(values[offsets[i]:offsets[i+1]]) for i in range(PARTITION)]
        cpu_fixed = 0
        for r, group in enumerate(classes):
            left = classes[(fixed_bucket-r) % PARTITION]
            right = classes[(fixed_bucket+modulus-r) % PARTITION]
            for x in group:
                cpu_fixed += max(0, bisect_left(left, modulus-x) - bisect_left(left, x))
                cpu_fixed += len(right) - bisect_left(right, max(x, modulus-x))
        if fixed_bucket == 0 or fixed != cpu_fixed:
            raise ArithmeticError("independent fixed-bucket count failed")
    return compared, fixed, equal


def control():
    modulus = PRIMES[2]
    rng = Random(123456789)
    e = [rng.randrange(GROUP) for _ in range(430)]
    e.extend((e[0]+e[1]-e[3], 2*e[5]-e[7], -e[8]-e[9]-e[10],
              -e[12]+e[13]-e[14], e[0]+e[1]-e[4]+modulus*PARTITION, e[0]+e[1]-e[6]))
    signed = [v for x in e for v in (x % modulus, -x % modulus)]
    chosen = {sum(signed[t] for t in (x,y)) % modulus for x,y in ((0,2),(10,10),(16,18),(24,28))}
    buckets = sorted({v % PARTITION for v in chosen} | {(-v % modulus) % PARTITION for v in chosen})
    classes = {}
    for i, left in enumerate(signed):
        for j in range(i, len(signed)):
            v = (left + signed[j]) % modulus
            if j != (i ^ 1) and v % PARTITION in buckets:
                classes.setdefault(v, []).append((i,j))
    expected = {tuple(sorted((a,b))) for group in classes.values()
                for j,a in enumerate(group) for b in group[:j]}
    count, _, actual = compare(e, modulus, buckets)
    if not expected or actual != expected or count != sum(map(len, classes.values())):
        raise ArithmeticError("planted and brute-force sum comparisons disagree")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--backend", type=Path)
    source.add_argument("--exponents", type=Path)
    source.add_argument("--control-only", action="store_true")
    parser.add_argument("--projection", choices=["all", *PROJECTIONS], default="all")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    control()
    if args.control_only:
        print("Verified the planted signed relations against exhaustive pair sums.")
        return
    receipt = json.loads(RECEIPT_PATH.read_text())
    e = logarithms(args, receipt)
    for name in PROJECTIONS if args.projection == "all" else [args.projection]:
        compared, fixed, equal = compare(e, PROJECTIONS[name])
        actual = {"tested": compared, "fixed_bucket": fixed,
                  "equalities": [[list(lhs), list(rhs)] for lhs, rhs in sorted(equal)]}
        if actual != receipt[name]:
            raise ArithmeticError(f"unexpected {name} collision census: {actual}")
        print(f"Verified {compared:,} signed sums directly in the {name} projection "
              f"and {2*compared-fixed:,} including reflections, with {len(equal)} collisions.", flush=True)


if __name__ == "__main__":
    main()
