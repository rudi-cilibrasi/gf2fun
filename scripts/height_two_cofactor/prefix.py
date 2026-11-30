"""Prepare or resume a chronological Padé reduction of the scalar Krylov sequence.

The checkpoint holds the two denominator polynomials at a verified prefix.
The first bytes bind it to the exact input moments.  A completed sequence
can use it to skip those Euclidean divisions, with a fresh full certificate.
"""
import argparse
from hashlib import sha256
from math import gcd
import os
from pathlib import Path
from struct import pack, unpack
import sys
import tempfile

from flint import fmpz_mod_poly_ctx


class ProperFactor(ArithmeticError):
    """A modular pivot with a gcd strictly between one and the modulus."""
    def __init__(self, modulus, pivot, stage):
        self.modulus = int(modulus)
        self.pivot = int(pivot) % self.modulus
        self.factor = gcd(self.pivot, self.modulus)
        self.stage = stage
        if not 1 < self.factor < self.modulus:
            raise ValueError("the pivot does not exhibit a proper factor")
        super().__init__(f"{stage}: gcd({self.pivot}, {self.modulus}) = {self.factor}")


def is_unit(value, modulus, stage):
    divisor = gcd(int(value), int(modulus))
    if 1 < divisor < modulus:
        raise ProperFactor(modulus, value, stage)
    return divisor == 1


def checked_divmod(a, b):
    try:
        return divmod(a, b)
    except ValueError:
        # FLINT rejects a noninvertible leading coefficient. Compute its gcd
        # on the exceptional path so successful long sequences incur no cost.
        if b:
            is_unit(b.leading_coefficient(), int(b.modulus()), "polynomial division")
        raise


def matrix_product(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def apply(matrix, a, b):
    u, v, s, t = matrix
    return u*a+v*b, s*a+t*b


def euclidean_step(matrix, quotient):
    u, v, s, t = matrix
    return s, t, u-quotient*s, v-quotient*t


def half_gcd(a, b, identity):
    middle = (a.degree()+1)//2
    if b.degree() < middle:
        return identity
    if a.degree() <= 60:
        matrix = identity
        while b.degree() >= middle:
            quotient, remainder = checked_divmod(a, b)
            matrix = euclidean_step(matrix, quotient)
            a, b = b, remainder
        return matrix
    matrix = half_gcd(a.right_shift(middle), b.right_shift(middle), identity)
    a, b = apply(matrix, a, b)
    if b.degree() < middle:
        return matrix
    quotient, remainder = checked_divmod(a, b)
    matrix = euclidean_step(matrix, quotient)
    if remainder.degree() < middle:
        return matrix
    shift = 2*middle-b.degree()
    right = half_gcd(b.right_shift(shift), remainder.right_shift(shift), identity)
    return matrix_product(right, matrix)


def pade_rows(seq, modulus, prior=None):
    """Return two denominator rows and prove the full-size Hankel minor is a unit."""
    size = len(seq)//2
    if size == 0 or len(seq) != 2*size:
        raise ValueError("the Padé input must have positive even length")
    ring = fmpz_mod_poly_ctx(modulus)
    one, zero = ring.one(), ring.zero()
    identity = (one, zero, zero, one)
    length = 2*size
    power = ring.gen()**length
    stream = ring(list(reversed(seq)))
    if prior is None:
        a, b = power, stream
        v, t = zero, one
    else:
        v, t = map(ring, prior)
        a, b = (stream*v).truncate(length), (stream*t).truncate(length)
        if a.degree() <= b.degree() or a.degree() < size:
            raise ArithmeticError("checkpoint does not give the required Euclidean rows")

    while b.degree() >= size:
        shift = max(0, 2*size-a.degree())
        matrix = half_gcd(a.right_shift(shift), b.right_shift(shift), identity)
        a, b = apply(matrix, a, b)
        v, t = apply(matrix, v, t)
        if b.degree() >= size:
            quotient, remainder = checked_divmod(a, b)
            a, b = b, remainder
            v, t = t, v-quotient*t

    certify_rows(stream, power, a, b, v, t, size, modulus)
    return v, t


def certify_rows(stream, power, a, b, v, t, size, modulus):
    length = 2*size
    constant_unit = is_unit(t[0], modulus, "chronological recurrence constant")
    leading_unit = is_unit(t.leading_coefficient(), modulus, "chronological recurrence normalization")
    if (v.degree() >= size or t.degree() != size or not constant_unit
            or not leading_unit or b.degree() >= size):
        raise ArithmeticError("the selected prefix has no full invertible recurrence")
    determinant = t*a-v*b
    if (determinant.degree() != length
            or not is_unit(determinant.leading_coefficient(), modulus, "chronological Pade determinant")
            or determinant != power*determinant.leading_coefficient()
            or (stream*v).truncate(length) != a or (stream*t).truncate(length) != b):
        raise ArithmeticError("Padé row certificate failed")


def digest_moments(src, width, dimension):
    with src.open("rb") as handle:
        header = handle.read(8)
        if len(header) != 8:
            raise ValueError("missing scalar sequence header")
        n, total = unpack("<II", header)
        if not 0 < dimension <= n or total != 2*n:
            raise ValueError("invalid scalar dimensions")
        raw = handle.read(2*width*dimension)
        if dimension == n and handle.read(1):
            raise ValueError("trailing bytes after the full scalar stream")
    if len(raw) != 2*width*dimension:
        raise ValueError("prefix is not available yet")
    return raw, sha256(raw).digest()


def read_checkpoint(path, raw, width, modulus, n, expected_size=None):
    """The file format uses fixed-width canonical residues in little-endian order."""
    with path.open("rb") as handle:
        digest, size_bytes = handle.read(32), handle.read(4)
        if len(size_bytes) != 4:
            raise ValueError("truncated Padé checkpoint")
        size, = unpack("<I", size_bytes)
        if expected_size is not None and size != expected_size:
            raise ValueError("incorrect checkpoint dimension")
        if (not 0 < size < n or len(raw) < 2*size*width
                or sha256(memoryview(raw)[:2*size*width]).digest() != digest):
            raise ValueError("checkpoint does not match the scalar prefix")
        rows = []
        for i in range(2):
            count_bytes = handle.read(4)
            if len(count_bytes) != 4:
                raise ValueError("truncated Padé row")
            count, = unpack("<I", count_bytes)
            if not 0 < count <= size+i or i == 1 and count != size+1:
                raise ValueError("invalid Padé row length")
            buf = handle.read(width*count)
            if len(buf) != width*count:
                raise ValueError("incomplete Padé row")
            entries = [int.from_bytes(buf[j:j+width], "little") for j in range(0, len(buf), width)]
            if entries[-1] == 0 or any(x >= modulus for x in entries):
                raise ValueError("noncanonical Padé coefficient")
            rows.append(entries)
        if handle.read(1):
            raise ValueError("trailing data in Padé checkpoint")
    return rows


def resume(seq, raw, path, width, modulus):
    rows = read_checkpoint(path, memoryview(raw)[8:], width, modulus, len(seq)//2)
    _, polynomial = pade_rows(seq, modulus, rows)
    inv = pow(int(polynomial.leading_coefficient()), -1, modulus)
    return [int(c)*inv % modulus for c in polynomial]


def prepare(src, path, size, modulus, width=120, check=False, prior=None):
    if src.resolve() == path.resolve():
        raise ValueError("the checkpoint and scalar stream must have separate paths")
    raw, digest = digest_moments(src, width, size)
    seq = [int.from_bytes(raw[i:i+width], "little") for i in range(0, len(raw), width)]
    if any(v >= modulus for v in seq):
        raise ValueError("noncanonical scalar moment")
    if check:
        ring = fmpz_mod_poly_ctx(modulus)
        v, t = map(ring, read_checkpoint(path, raw, width, modulus, size+1, size))
        stream = ring(list(reversed(seq)))
        length = 2*size
        a, b = (stream*v).truncate(length), (stream*t).truncate(length)
        certify_rows(stream, ring.gen()**length, a, b, v, t, size, modulus)
    else:
        previous = read_checkpoint(prior, raw, width, modulus, size) if prior else None
        write_checkpoint(path, size, digest, pade_rows(seq, modulus, previous), width)
    print(f"Verified offset-zero and offset-one Hankel minors of dimension {size} modulo {modulus}.")
    print(f"Moment prefix SHA-256 {digest.hex()}")


def write_checkpoint(path, size, digest, rows, width):
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=path.name+".", delete=False) as output:
        tmp = Path(output.name)
        try:
            output.write(digest+pack("<I", size))
            for row in rows:
                output.write(pack("<I", row.degree()+1))
                output.write(b"".join(int(c).to_bytes(width, "little") for c in row))
            output.flush()
            os.fsync(output.fileno())
            output.close()
            os.replace(tmp, path)
        finally:
            tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seq", type=Path)
    parser.add_argument("--dimension", type=int, required=True)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--threads", type=int, default=1)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--from-checkpoint", type=Path, help="extend verified rows from a smaller prefix")
    mode.add_argument("--check", action="store_true", help="verify the saved rows by polynomial identities")
    args = parser.parse_args()
    from flint import ctx
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from phase2_minpoly import COFACTOR
    ctx.threads = args.threads
    prepare(args.seq, args.out or args.seq.with_suffix(args.seq.suffix+".pade-prefix"),
            args.dimension, COFACTOR, check=args.check, prior=args.from_checkpoint)


if __name__ == "__main__":
    main()
