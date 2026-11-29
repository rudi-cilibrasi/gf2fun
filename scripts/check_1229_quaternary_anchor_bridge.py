"""Verify the log between two degree-1229 primitive generators modulo three primes.

With --fibres, reconstruct the full norm logarithms and compare every translated
record. The native backend is built from check_1229_quaternary_fibre_logs.cpp.
"""
import argparse
import gzip
import hashlib
import json
import struct
from math import prod
from pathlib import Path

from check_1229_complete_factor_base_logs import component
from check_1229_quartic_norm_logs import MODEL, power_basis, supplements
from check_1229_quaternary_fibre_logs import RECEIPT, catalogue
from check_1229_q256_quintic_models import model_field
from check_1229_quaternary_two_factor_search import CYCLOTOMIC, anchors
from check_1229_three_prime_logarithms import check_collision, require
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA, modulus, polynomial
from period_coordinate import CANDIDATES, mask_of


M = prod(PRIMES[:3])
CERTIFICATE = DATA / "degree-1229-quaternary-anchor-bridge.json"
ARCHIVE = DATA / "degree-1229-quaternary-norm-gauss-residues.bin.gz"
HEADER = struct.Struct("<4sIBB")


def read(name):
    return json.loads((DATA / name).read_text())


def sparse_roots(model):
    first = read("degree-1229-three-prime-logarithms.json")["roots"]
    for name, taps in CANDIDATES.items():
        yield taps, model["sparse_root_hex"][name], first[name]["logarithm_modulo_product"]
    for row in read("degree-1229-additional-three-prime-logarithms.json")["roots"]:
        yield tuple(row["taps"]), row["root_hex"], row["logarithm_modulo_product"]
    last = read("degree-1229-elliptic-short-quotients.json")
    yield tuple(last["taps"]), last["root"], last["three_prime_logarithm"]["logarithm_modulo_product"]


def check_fields(cert):
    model = next(row for row in read("degree-1229-frobenius-models.json") if row["q"] == 1024)
    binary = polynomial(int(model["modulus_hex"], 16))
    quartic, _ = model_field(*MODEL, q=512)
    w_period, g_period = anchors()
    view_in_g, min_g = power_basis(g_period, CYCLOTOMIC)
    view_in_w, min_w = power_basis(w_period, CYCLOTOMIC)
    x = polynomial(2)
    w_binary = polynomial(view_in_g(mask_of(w_period)))
    w_quartic = x.pow_mod((1 << N) + 1, quartic)
    g_quartic = polynomial(view_in_w(mask_of(g_period))).compose_mod(w_quartic, quartic)
    require(min_g == mask_of(binary) and polynomial(min_w).compose_mod(w_quartic, quartic) == 0
            and binary.compose_mod(g_quartic, quartic) == 0
            and w_binary.compose_mod(g_quartic, quartic) == w_quartic, "inconsistent field models")
    require(w_binary == polynomial(int(cert["w_in_g_hex"], 16))
            and g_quartic == polynomial(int(cert["g_in_quaternary_hex"], 16)), "anchor coordinate mismatch")
    log = cert["log_g_w"]
    require(cert["quaternary_model"] == 21149 and cert["binary_frobenius"] == 1024
            and cert["modulus"] == M and cert["primes"] == list(PRIMES[:3]) and 0 < log < M
            and cert["log_w_g"] == pow(log, -1, M)
            and cert["component_logs"] == [log % p for p in PRIMES[:3]], "invalid anchor residues")
    check_collision(cert["search_witness"], log % PRIMES[2], PRIMES[2])
    models = [(binary, x, w_binary), (quartic, g_quartic, w_quartic)]
    for field, gen, anchor in models:
        for p in (*PRIMES[:3], M):
            base = gen.pow_mod(GROUP // p, field)
            require(base != 1 and base.pow_mod(log % p, field) == anchor.pow_mod(GROUP // p, field),
                    "anchor power failed")
    rows = list(sparse_roots(model))
    require(len(rows) == len(cert["sparse"]) == 6, "incomplete sparse targets")
    for (taps, root_hex, old_log), row in zip(rows, cert["sparse"], strict=True):
        root = polynomial(int(root_hex, 16))
        new_log = old_log * cert["log_w_g"] % M
        require(row == {"taps": list(taps), "log_g": old_log, "log_w": new_log},
                "incorrect translated sparse logarithm")
        for field, gen, anchor in models:
            image = root.compose_mod(gen, field)
            projection = image.pow_mod(GROUP // M, field)
            require(modulus(N, taps).compose_mod(image, field) == 0
                    and projection == anchor.pow_mod(new_log * (GROUP // M), field)
                    and projection == gen.pow_mod(old_log * (GROUP // M), field),
                    f"sparse root fails direct powering for {taps}")
    print(f"Verified the anchor and all six sparse-root logarithms in both native fields modulo {M}.")


def check_archive(cert, backend, jobs):
    raw = gzip.decompress(ARCHIVE.read_bytes())
    require(hashlib.sha256(raw).hexdigest() == cert["norms"]["sha256_uncompressed"], "norm archive checksum")
    magic, count, key_width, log_width = HEADER.unpack_from(raw)
    require((magic, count, key_width, log_width) == (b"G4B1", 245974, 11, (M.bit_length() + 7) // 8)
            and cert["norms"]["count"] == count and cert["norms"]["key_width"] == key_width
            and cert["norms"]["exponent_width"] == log_width
            and len(raw) == HEADER.size + count * (key_width + log_width),
            "invalid norm residue header")
    p = PRIMES[2]
    require(pow(2, N, p) == 1 and (p - 1) % (2 * N) == 0, "invalid signed Frobenius subgroup")
    binary = component(DATA / "degree-1229-q1024-small-logs.bin.gz", b"G2S1", 13, M)
    binary_classes = {pow(e, 2 * N, p) for e in binary.values()}
    source = None
    if backend:
        source, _ = catalogue(json.loads(RECEIPT.read_text()), backend.resolve(), jobs, supplements)
        require(len(source) == count, "incomplete norm source")
    prev = -1
    for pos in range(HEADER.size, len(raw), key_width + log_width):
        key = int.from_bytes(raw[pos:pos + key_width], "little")
        value = int.from_bytes(raw[pos + key_width:pos + key_width + log_width], "little")
        require(key > prev and value < M, "invalid norm archive row")
        if prev < 0:
            require(key == 4 and value == cert["log_g_w"], "wrong norm normalization")
        if source is not None:
            require(source[key] * cert["log_g_w"] % M == value, f"norm residue mismatch at {key:x}")
        require(pow(value, 2 * N, p) not in binary_classes, f"cross-catalogue orbit at {key:x}")
        prev = key
    print(f"Verified {count:,} ordered norm residues" +
          (" against every regenerated full logarithm." if source is not None else " and the archive digest."))
    print(f"The signed Frobenius orbits of the norms miss all {len(binary):,} binary factor-base elements.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fibres", type=Path, help="regenerate every source norm with the fibre backend")
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    cert = json.loads(CERTIFICATE.read_text())
    check_fields(cert)
    check_archive(cert, args.fibres, args.jobs)


if __name__ == "__main__":
    main()
