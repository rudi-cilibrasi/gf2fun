"""Certify an N-dimensional recurrence from 3N/2 pairs of Krylov moments.

The input is consecutive pairs, ordinary projection first, 120 little-endian
bytes per scalar. The certificate records two short Hermite-Padé syzygies
and a third determinant witness. --build constructs it using ordinary FLINT
polynomial arithmetic. With an existing certificate the checker only needs
a constant number of polynomial products. --forward and --inverse export
canonical little-endian coefficients for the original Wiedemann calculation.
"""

import argparse
import hashlib
import json
import struct
from math import gcd
from pathlib import Path

from flint import ctx, fmpz_mod_poly_ctx

from check_degree_1229 import COFACTOR
from height_two_cofactor.prefix import is_unit


WIDTH = 120
RECEIPT = Path(__file__).resolve().parents[1] / "data/degree-1229-seroussi-dual-pade.json"


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def dot(left, right, ring):
    return sum((x*y for x, y in zip(left, right, strict=True) if x and y), ring.zero())


def pm_basis(values, length, shift, ring):
    """Shifted approximant basis of three rows for one scalar constraint."""
    if length == 1:
        matrix = [[ring(int(i == j)) for j in range(3)] for i in range(3)]
        residues = [int(f[0]) for f in values]
        available = [i for i in range(3) if residues[i]]
        if not available:
            return matrix, shift
        pivot = min(available, key=lambda i: (shift[i], i))
        c = residues[pivot]
        is_unit(c, COFACTOR, "simultaneous Pade pivot")
        inverse = pow(c, -1, COFACTOR)
        for i in available:
            if i != pivot:
                matrix[i][pivot] = ring(-residues[i]*inverse % COFACTOR)
        matrix[pivot][pivot] = ring.gen()
        new_shift = list(shift)
        new_shift[pivot] += 1
        return matrix, new_shift
    first = length//2
    left, middle_shift = pm_basis([f.truncate(first) for f in values], first, shift, ring)
    remaining = length-first
    residual = [dot(row, values, ring).right_shift(first).truncate(remaining) for row in left]
    right, new_shift = pm_basis(residual, remaining, middle_shift, ring)
    columns = list(zip(*left))
    product = [[dot(row, col, ring) for col in columns] for row in right]
    return product, new_shift


def certificate_sizes(n):
    m = n//2
    return [[m, m+1, m+1], [m, m+1, m+1], [m+1, m+2, m+2]]


def load_prefix(path, n, ring):
    length = 3*n//2
    with path.open("rb") as source:
        raw = source.read(2*length*WIDTH)
    require(len(raw) == 2*length*WIDTH, "incomplete moment prefix")
    streams = []
    for start in (0, WIDTH):
        values = [int.from_bytes(raw[j:j+WIDTH], "little") for j in range(start, len(raw), 2*WIDTH)]
        require(max(values) < COFACTOR, "noncanonical scalar")
        streams.append(ring(values))
    digest = hashlib.sha256(raw).hexdigest()
    print("moment prefix SHA-256", digest, flush=True)
    return [ring.one(), *streams], digest


def read_certificate(path, n, ring):
    with path.open("rb") as file:
        require(file.read(8) == struct.pack("<4sI", b"DSP1", n), "wrong syzygy header")
        rows = []
        for sizes in certificate_sizes(n):
            row = []
            for size in sizes:
                raw = file.read(WIDTH*size)
                require(len(raw) == WIDTH*size, "truncated syzygy")
                values = [int.from_bytes(raw[j:j+WIDTH], "little") for j in range(0, len(raw), WIDTH)]
                require(max(values) < COFACTOR, "noncanonical syzygy coefficient")
                row.append(ring(values))
            rows.append(row)
        require(not file.read(1), "trailing syzygy data")
    return rows


def write_certificate(path, n, rows):
    with path.open("xb") as file:
        file.write(struct.pack("<4sI", b"DSP1", n))
        for row, sizes in zip(rows, certificate_sizes(n), strict=True):
            for p, size in zip(row, sizes, strict=True):
                require(p.degree() < size, "unexpected syzygy degree")
                for i in range(size):
                    file.write(int(p[i]).to_bytes(WIDTH, "little"))


def verify(n, stream, rows, ring):
    u, v, h = rows
    for row, sizes in zip(rows, certificate_sizes(n), strict=True):
        require(all(p.degree() < size for p, size in zip(row, sizes)), "syzygy degree exceeded")
        require(not dot(row, stream, ring).truncate(3*n//2), "false moment syzygy")
    denominator = u[1]*v[2] - u[2]*v[1]
    first = u[2]*v[0] - u[0]*v[2]
    second = u[0]*v[1] - u[1]*v[0]
    require(denominator.degree() == n and max(first.degree(), second.degree()) < n,
            "wrong simultaneous approximant degrees")
    require(gcd(int(denominator[0])*int(denominator[n]), COFACTOR) == 1,
            "the recurrence endpoints must be units")
    length = 3*n//2
    det = dot(h, [denominator, first, second], ring)
    require(det.degree() == length and gcd(int(det[length]), COFACTOR) == 1
            and det == det[length] * ring.gen()**length, "nonunit syzygy determinant")
    require(all(not (denominator*s-p).truncate(length) for s, p in zip(stream[1:], (first, second))),
            "the recurrence does not fit both projections")
    denominator *= pow(int(denominator[0]), -1, COFACTOR)
    return [int(denominator[n-i]) for i in range(n+1)]


def coefficients(path, values):
    payload = struct.pack("<I", len(values)) + b"".join(v.to_bytes(WIDTH, "little") for v in values)
    digest = hashlib.sha256(payload).hexdigest()
    print(path if path else "coefficients", "SHA-256", digest, flush=True)
    if path:
        if path.exists():
            require(path.read_bytes() == payload, "existing coefficient file differs")
        else:
            with path.open("xb") as file:
                file.write(payload)
    return digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stream", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--published", action="store_true", help="compare all four digests to the published receipt")
    parser.add_argument("--build", action="store_true", help="build and verify a fresh DSP1 certificate")
    parser.add_argument("--size", type=int, default=262144)
    parser.add_argument("--threads", type=int, default=1)
    parser.add_argument("--forward", type=Path, help="N+1 coefficients, constant first")
    parser.add_argument("--inverse", type=Path, help="N phase-three contraction coefficients")
    args = parser.parse_args()
    if args.size <= 0 or args.size % 2 or args.threads < 1:
        parser.error("the dimension must be positive and even, and the thread count positive")
    ctx.threads = args.threads
    n = args.size
    ring = fmpz_mod_poly_ctx(COFACTOR)
    stream, stream_hash = load_prefix(args.stream, n, ring)
    receipt = json.loads(RECEIPT.read_text()) if args.published else None
    if receipt:
        require(receipt["dimension"] == n and receipt["moment_prefix_sha256"] == stream_hash,
                "different matrix size or moments from the published receipt")
    if args.build:
        if args.certificate.exists():
            parser.error("a certificate already exists; omit --build to verify it")
        rows, degrees = pm_basis(stream, 3*n//2, [0, -1, -1], ring)
        require(sorted(degrees) == [n//2-1, n//2-1, n//2], "the projections did not give the required rank")
        rows = [row for _, row in sorted(zip(degrees, rows), key=lambda pair: pair[0])]
        write_certificate(args.certificate, n, rows)
    rows = read_certificate(args.certificate, n, ring)
    forward = verify(n, stream, rows, ring)
    forward_hash = coefficients(args.forward, forward)
    scale = -pow(forward[0], -1, COFACTOR)
    inverse_hash = coefficients(args.inverse, [scale*p % COFACTOR for p in forward[1:]])
    if receipt:
        with args.certificate.open("rb") as file:
            actual = hashlib.file_digest(file, "sha256").hexdigest()
        require((actual, forward_hash, inverse_hash) ==
                (receipt["certificate_sha256"], receipt["forward_sha256"], receipt["inverse_sha256"]),
                "certificate or exported recurrence differs from the published receipt")
    print(f"Verified the unique degree-{n} recurrence modulo the full cofactor from {3*n//2} moment pairs.")


if __name__ == "__main__":
    main()
