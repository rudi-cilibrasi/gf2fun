"""Export or verify the 183-bit prime component of the binary q=1024 logarithms."""

import argparse
import gzip
import hashlib
import json
import mmap
import struct
import subprocess
from math import gcd
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / "data"
TABLE = DATA / "degree-1229-q1024-prime183-logs.bin.gz"
PRIME = 9536289355314392579996071515160583098298616686033085857
N = 52488
ROW_COUNT = 92910
MATRIX_DIGEST = "a51a23dc7816fea730b67bb0c356e8812f8d5aa72f66fb3796994e237da9fef2"
ENTRY = struct.Struct("<Hi")


def check_equations(matrix_path, solution_path):
    raw = solution_path.read_bytes()
    if len(raw) != 4 + 24*N or struct.unpack_from("<I", raw)[0] != N:
        raise ValueError("unexpected 183-bit solution dimensions")
    values = [int.from_bytes(raw[i:i+24], "little") for i in range(4, len(raw), 24)]
    if values[0] != 1 or max(values) >= PRIME:
        raise ValueError("incorrect normalization or residue outside the prime field")
    with matrix_path.open("rb") as source, mmap.mmap(source.fileno(), 0, access=mmap.ACCESS_READ) as matrix:
        if hashlib.sha256(matrix).hexdigest() != MATRIX_DIGEST:
            raise ValueError("matrix differs from the canonical binary circle system")
        if struct.unpack_from("<II", matrix) != (N, ROW_COUNT):
            raise ValueError("unexpected matrix dimensions")
        masks = struct.unpack_from(f"<{N}I", matrix, 8)
        if masks[0] != 2 or len(set(masks)) != N:
            raise ValueError("incorrect normalization label or repeated factor mask")
        offset = 8 + 4*N
        for row in range(ROW_COUNT):
            terms, = struct.unpack_from("<H", matrix, offset)
            offset += 2
            end = offset + ENTRY.size*terms
            total = sum(values[index]*coeff for index, coeff in ENTRY.iter_unpack(matrix[offset:end]))
            if total % PRIME:
                raise ArithmeticError(f"equation failure at canonical circle {row}")
            offset = end
        if offset != len(matrix):
            raise ValueError("extra data in circle matrix")
    return sorted(zip(masks, values))


def encode(rows):
    raw = bytearray(b"G2P1") + struct.pack("<I", len(rows))
    for mask, value in rows:
        raw.extend(struct.pack("<I", mask))
        raw.extend(value.to_bytes(23, "little"))
    return bytes(raw)


def compare_tables(raw, archive_path):
    other = gzip.decompress(archive_path.read_bytes())
    record = struct.Struct("<I23s")
    header = b"G2P1" + struct.pack("<I", N)
    for table in (raw, other):
        if table[:8] != header or len(table) != 8 + N*record.size:
            raise ValueError("incorrect factor-base table size or header")
    for i, (left, right) in enumerate(zip(record.iter_unpack(raw[8:]), record.iter_unpack(other[8:]))):
        mask, value = left
        other_mask, other_value = right
        if mask != other_mask or int.from_bytes(value, "little") != int.from_bytes(other_value, "little"):
            raise ValueError(f"table mismatch at record {i}, masks {mask:#x} and {other_mask:#x}")
    print(f"Compared all {N} mask and residue pairs against {archive_path}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--matrix", type=Path, help="canonical binary circle matrix")
    parser.add_argument("--solution", type=Path, help="three-limb Wiedemann solution for that matrix")
    parser.add_argument("--write", type=Path, help="write a gzip archive of the checked solution")
    parser.add_argument("--table", type=Path, default=TABLE)
    parser.add_argument("--compare-table", type=Path, help="independent archive for a recordwise comparison")
    parser.add_argument("--backend", type=Path, help="compiled verify_1229_q1024_prime183 executable")
    parser.add_argument("--seroussi-scalar", action="store_true",
                        help="also check the full multiplier logarithm using all three archives (requires python-flint)")
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    if bool(args.matrix) != bool(args.solution) or args.write and not args.solution:
        parser.error("--matrix and --solution are required together for reconstruction")
    if not args.solution and not args.backend and not args.compare_table:
        parser.error("supply --backend, --compare-table, or a matrix and solution")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.seroussi_scalar and not args.backend:
        parser.error("--seroussi-scalar requires the native --backend")
    if args.solution:
        rows = check_equations(args.matrix, args.solution)
        raw = encode(rows)
        if args.write:
            args.write.write_bytes(gzip.compress(raw, compresslevel=9, mtime=0))
        else:
            compare_tables(raw, args.table)
        print(f"Verified all {ROW_COUNT} signed equations and the normalization.", flush=True)
    else:
        raw = gzip.decompress(args.table.read_bytes())
    if args.compare_table:
        compare_tables(raw, args.compare_table)
    if args.backend:
        cert = json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())
        field_mask = int(cert["modulus_hex"], 16)
        subprocess.run([str(args.backend.resolve()), str(field_mask), str(args.jobs)], input=raw, check=True)
        if args.seroussi_scalar:
            from check_1229_complete_factor_base_logs import GROUP, full_logarithms
            full = full_logarithms()
            exponent = (-full[3] - full[7]) % GROUP
            if gcd(exponent, GROUP) != 1:
                raise ArithmeticError("Seroussi's multiplier has a proper subgroup order")
            subprocess.run([str(args.backend.resolve()), str(field_mask), "--scalar", str(exponent)], check=True)
    print(f"SHA-256 of decompressed residues {hashlib.sha256(raw).hexdigest()}")


if __name__ == "__main__":
    main()
