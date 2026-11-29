"""Recover q=1024 factor-base logarithms at the known divisors of 2^1229-1.

Input is the binary matrix produced by gen_1229_circle_relations.cpp --from-circle-csv.
Requires NumPy, CuPy with CUDA, and python-flint 0.9.0. The output contains masks and
canonical fixed-width residues in increasing order. The number of rows follows the
four-byte tag. All integer fields use little-endian byte order.
"""
import argparse
import gzip
import hashlib
import os
import struct
import time
from math import gcd, prod
from pathlib import Path

import numpy as np

from check_degree_1229 import PRIMES
from phase2_minpoly import half_gcd_minpoly


COMPONENTS = {"known": (PRIMES, 12, 24, b"G2K1"),
              "prime183": (PRIMES[3:], 8, 23, b"G2P1"),
              "first-three": (PRIMES[:3], 4, 26, b"G2S1")}


def matrix(path):
    raw = np.memmap(path, dtype=np.uint8, mode="r")
    n, count = struct.unpack_from("<II", raw)
    if (n, count) != (52488, 92910):
        raise ValueError("expected the complete binary circle matrix")
    masks = np.frombuffer(raw, dtype="<u4", count=n, offset=8)
    if masks[0] != 2 or len(np.unique(masks)) != n:
        raise ValueError("invalid factor-base masks or generator anchor")
    offset = 8 + 4*n
    starts, lengths = [], []
    for _ in range(count):
        length, = struct.unpack_from("<H", raw, offset)
        starts.append(offset+2)
        lengths.append(length)
        offset += 2+6*length
    if offset != raw.size:
        raise ValueError("incorrect matrix length")
    rng = np.random.default_rng(12291024)
    chosen = rng.permutation(count)[:n-1]
    ptr = np.concatenate(([0], np.cumsum([lengths[j] for j in chosen], dtype=np.uint32)))
    ptr = np.append(ptr, ptr[-1]+1).astype(np.uint32)
    cols = np.empty(ptr[-1], dtype=np.uint16)
    weights = np.empty(ptr[-1], dtype=np.int32)
    entry = np.dtype([("column", "<u2"), ("weight", "<i4")])
    for i, j in enumerate(chosen):
        terms = np.frombuffer(raw, dtype=entry, count=lengths[j], offset=starts[j])
        span = slice(ptr[i], ptr[i+1])
        cols[span] = terms["column"]
        weights[span] = terms["weight"]
    cols[-1], weights[-1] = 0, 1
    if np.any(cols >= n) or np.any(ptr[1:] <= ptr[:-1]):
        raise ValueError("invalid selected rows")
    diagonal, u = (rng.integers(1, 1024, n, dtype=np.uint32) for _ in range(2))
    return masks, ptr, cols, weights, diagonal, u


class Krylov:
    def __init__(self, arrays, modulus, width, bits):
        import cupy as cp

        self.cp = cp
        self.width, self.bits, self.modulus = width, bits, modulus
        masks, ptr, col, weight, diag, u = arrays
        self.n = len(masks)
        self.diagonal = int(diag[-1])
        digit_max = (1 << bits)-1
        max_l1 = int(np.max(np.add.reduceat(np.abs(weight.astype(np.int64)), ptr[:-1])))
        if (digit_max * max(max_l1 * int(max(diag)) + 1, self.n * int(max(u))) >= 1 << 60
                or modulus.bit_length() > width*bits or modulus <= 1 << ((width-1)*bits)
                or gcd(prod(map(int, diag)), modulus) != 1):
            raise ArithmeticError("invalid modulus, preconditioner or signed limb bound")
        self.arrays = tuple(cp.asarray(z) for z in (ptr, col, weight, diag))
        self.u = cp.asarray(u)
        self.warps = 4*((self.n+127)//128)
        self.partial = cp.empty((self.warps, width), dtype=cp.int64)
        source = Path(__file__).with_name("q1024_known_order.cu").read_text()
        source = source.replace("MODULUS_DIGITS", ",".join(map(str, self.split(modulus))))
        source = source.replace("INVERSE_TOP", float((1 << ((width-1)*bits))/modulus).hex())
        module = cp.RawModule(code=source, options=("--std=c++17", f"-DDIGITS={width}", f"-DRADIX_BITS={bits}"))
        self.multiply = module.get_function("multiply")
        self.dot_warps = module.get_function("dot_warps")
        self.finish_dot = module.get_function("finish_dot")

    def split(self, v):
        return [(int(v) >> (self.bits*j)) & ((1 << self.bits)-1) for j in range(self.width)]

    def integer(self, row):
        return sum(int(v) << (self.bits*j) for j, v in enumerate(row))

    def step(self, old, new, additions, k=-1):
        self.multiply(((self.n+3)//4,), (128,),
                      (*self.arrays, old, new, np.int32(self.n), additions, np.int32(k)))

    def project(self, vector, seq, index):
        self.dot_warps((self.warps//4,), (128,), (vector, self.u, self.partial, np.int32(self.n)))
        self.finish_dot((1,), (32,), (self.partial, seq, np.int32(self.warps), np.int32(index)))

    def selftest(self, arrays):
        _, ptr, col, weight, diag, u = arrays
        rng = np.random.default_rng(121228)
        modulus = self.modulus
        values = [int.from_bytes(rng.bytes((modulus.bit_length()+7)//8), "little") % modulus
                  for _ in range(self.n)]
        a = self.cp.asarray(np.array([self.split(v) for v in values], dtype=np.uint32))
        b = self.cp.empty_like(a)
        extra = modulus-3912726725
        additions = self.cp.asarray(np.array([self.split(extra)], dtype=np.uint32))
        self.step(a, b, additions, 0)
        self.project(a, additions, 0)
        if self.integer(additions.get()[0]) != sum(int(k)*v for k, v in zip(u, values)) % modulus:
            raise ArithmeticError("incorrect GPU projection")
        out = b.get()
        for i in (0, 1, self.n-1, *rng.integers(self.n, size=300)):
            span = slice(ptr[i], ptr[i+1])
            expected = int(diag[i])*sum(int(w)*values[c] for c, w in zip(col[span], weight[span]))
            if i == self.n-1:
                expected += extra
            if self.integer(out[i]) != expected % modulus:
                raise ArithmeticError(f"GPU product failed at row {i}")

    def generate(self, folder, coeffs=None):
        cp, n = self.cp, self.n
        moments = coeffs is None
        phase = "moments" if moments else "recover"
        steps = 2*n if moments else n
        a = cp.zeros((n, self.width), dtype=cp.uint32)
        b = cp.empty_like(a)
        result = cp.empty((steps if moments else 0, self.width), dtype=cp.uint32)
        if moments:
            a[-1].set(np.array(self.split(self.diagonal), dtype=np.uint32))
            additions = a
        else:
            additions = cp.asarray(np.array([self.split(c) for c in coeffs], dtype=np.uint32))
        checkpoint = folder / f"{phase}.npz"
        start = 0
        if checkpoint.exists():
            with np.load(checkpoint) as saved:
                start = int(saved["done"])
                if not 0 <= start <= steps:
                    raise ValueError("invalid checkpoint step")
                a.set(saved["state"])
                if moments:
                    result[:start].set(saved["seq"])
        tick = time.monotonic()
        for j in range(start, steps):
            if moments:
                self.project(a, result, j)
            self.step(a, b, additions, -1 if moments else n-j)
            a, b = b, a
            if (j+1) % 10000 == 0:
                state = a.get()
                tmp = checkpoint.with_suffix(".tmp")
                with tmp.open("wb") as fp:
                    np.savez(fp, done=j+1, state=state, seq=result[:j+1].get() if moments else [])
                os.replace(tmp, checkpoint)
                print(f"{phase} {j+1}/{steps}, {(time.monotonic()-tick)/(j+1-start):.4f} seconds/step", flush=True)
        if moments:
            return [self.integer(row) for row in result.get()]
        factor = -self.diagonal*pow(coeffs[0], -1, self.modulus)
        return [factor*self.integer(row) % self.modulus for row in a.get()]


def recover_coefficients(sequence, primes):
    modulus = prod(primes)
    weights = [(modulus//p)*pow(modulus//p, -1, p) for p in primes]
    recurrences = [half_gcd_minpoly([x % p for x in sequence], p, certify_rank=True) for p in primes]
    return [sum(w*c for w, c in zip(weights, row)) % modulus for row in zip(*recurrences, strict=True)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--component", choices=COMPONENTS, default="known")
    args = parser.parse_args()
    primes, width, bits, magic = COMPONENTS[args.component]
    modulus = prod(primes)
    with args.matrix.open("rb") as handle:
        stamp = hashlib.file_digest(handle, "sha256").hexdigest()
    folder = args.work / (args.component + "-" + stamp)
    folder.mkdir(parents=True, exist_ok=True)
    arrays = matrix(args.matrix)
    engine = Krylov(arrays, modulus, width, bits)
    engine.selftest(arrays)
    print("Verified signed matrix products and scalar projection against Python integers.", flush=True)
    coefficients = folder / "coefficients.npy"
    if coefficients.exists():
        cs = [engine.integer(row) for row in np.load(coefficients)]
    else:
        cs = recover_coefficients(engine.generate(folder), primes)
        with coefficients.with_suffix(".tmp").open("wb") as fp:
            np.save(fp, np.array([engine.split(c) for c in cs], dtype=np.uint32))
        os.replace(coefficients.with_suffix(".tmp"), coefficients)
    if len(cs) != engine.n+1 or cs[-1] != 1 or gcd(cs[0], modulus) != 1:
        raise ArithmeticError("incorrect recovered polynomial")
    logs = engine.generate(folder, cs)
    if logs[0] != 1:
        raise ArithmeticError("the recovered vector has the wrong generator anchor")
    tmp = args.output.with_suffix(".tmp")
    with tmp.open("wb") as fp, gzip.GzipFile(filename="", fileobj=fp, mode="wb", mtime=0) as out:
        out.write(magic + struct.pack("<I", len(logs)))
        for mask, log in sorted(zip(arrays[0], logs)):
            out.write(struct.pack("<I", mask) + log.to_bytes((modulus.bit_length()+7)//8, "little"))
    os.replace(tmp, args.output)
    print(f"Wrote {len(logs)} residues to {args.output}.", flush=True)


if __name__ == "__main__":
    main()
