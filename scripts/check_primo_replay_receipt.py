"""Audit the archived record receipts for a mixed PARI/GP and CUDA primality replay.

Use replay_primo_steps.py to repeat the underlying arithmetic in PARI/GP.
"""

import argparse
import gzip
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import sys
import tarfile

from check_primo_certificate import GP_CHECK, primo_steps


DATA = Path(__file__).resolve().parents[1] / "data"


def digest(data):
    return sha256(data).hexdigest()


def ranges_to_set(ranges, steps):
    result = set()
    for first, last in ranges:
        if not 1 <= first <= last <= steps:
            raise ValueError("record range exceeds the chain")
        interval = set(range(first, last + 1))
        if interval & result:
            raise ValueError("repeated record range")
        result.update(interval)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, default=DATA / "degree-57131-orders.json")
    parser.add_argument("--degree", type=int, default=57131)
    parser.add_argument("--index", type=int, default=4, help="zero-based factor index")
    parser.add_argument("--gp-binary", type=Path, help="also identify the exact PARI executable used")
    args = parser.parse_args()
    sys.set_int_max_str_digits(0)
    row = json.loads(args.table.read_text())[str(args.degree)]
    factors = row["order_factors"]
    if prod(factors) != 2**args.degree - 1 or not 0 <= args.index < len(factors):
        raise ValueError("invalid field-order table")
    identifier = row["primo_certificates"][str(args.index)]
    if not isinstance(identifier, str) or not identifier.isdecimal():
        raise ValueError("expected an archived PRIMO certificate identifier")
    directory = args.table.parent / "mers-project-primality"
    manifest = json.loads((directory / f"{identifier}.replay.json").read_text())
    certificate = directory / f"{identifier}.cert.gz"
    raw = certificate.read_bytes()
    if (manifest["degree"] != args.degree or manifest["order_factor_index_zero_based"] != args.index
            or manifest["certificate"] != certificate.name or manifest["primo_format"] != 3
            or digest(raw) != manifest["archive_sha256"]
            or digest(gzip.decompress(raw)) != manifest["uncompressed_sha256"]):
        raise ValueError("receipt names a different certificate")
    steps = primo_steps(certificate, factors[args.index])
    if len(steps) != manifest["records"] or str(steps[-1][1]) != manifest["terminal_prime"]:
        raise ValueError("chain length or terminal prime differs")
    kinds = {name: sum(len(step) == size for step in steps)
             for size, name in [(3, "elliptic"), (4, "Pocklington"), (5, "Lucas")]}
    if kinds != manifest["record_types"]:
        raise ValueError("record types differ")
    evidence = directory / f"{identifier}.replay-artifacts.tar.gz"
    if (evidence.name != manifest["receipt_bundle"]["file"]
            or digest(evidence.read_bytes()) != manifest["receipt_bundle"]["sha256"]):
        raise ValueError("evidence bundle digest differs")
    with tarfile.open(evidence, "r:gz") as archive:
        entries = {}
        for item in archive:
            if not item.isfile() or item.name in entries:
                raise ValueError("unexpected evidence bundle member")
            entries[item.name] = archive.extractfile(item).read()

    software = manifest["software"]
    kernel = b"\n".join(entries["gpu-source/" + name] for name in ("ntt.cu", "mont.cu", "curve.cu"))
    gpu_id = digest(raw + kernel + entries["gpu-source/replay.py"] + entries["gpu-source/montbench.py"])
    if gpu_id != software["cuda_receipt_set_sha256"]:
        raise ValueError("CUDA receipt set does not match the archived checker")
    for name, expected in software["cuda_file_sha256"].items():
        if digest(entries["gpu-source/" + name]) != expected:
            raise ValueError(f"CUDA source digest differs for {name}")
    gp_check = entries["audit/GP_CHECK.gp"]
    if gp_check != GP_CHECK.encode() or digest(gp_check) != software["gp_check_sha256"]:
        raise ValueError("PARI step program differs")
    if digest(entries["audit/check_primo_certificate.py"]) != software["primo_parser_file_sha256"]:
        raise ValueError("archived PRIMO parser digest differs")
    if args.gp_binary:
        binary = args.gp_binary.read_bytes()
        if (digest(binary) != software["pari_executable_sha256"]
                or digest(raw + binary + gp_check) != software["pari_receipt_set_sha256"]):
            raise ValueError("PARI executable differs from the recorded version")

    recorded = {name: ranges_to_set(ranges, len(steps))
                for name, ranges in manifest["all_receipts"].items()}
    pari, gpu = recorded["PARI/GP"], recorded["CUDA"]
    hashes = bytearray()
    expected_files = set()
    for i, step in enumerate(steps, 1):
        encoded = json.dumps(step, separators=(",", ":")).encode()
        code = gp_check + b"print(checkstep(" + encoded + b"));\n"
        step_hash = digest(code)
        hashes.extend(bytes.fromhex(step_hash))
        if i in pari:
            name = f"receipts/pari/{i:04}.ok"
            expected_files.add(name)
            if entries.get(name) != (step_hash + "\n").encode():
                raise ValueError(f"PARI receipt differs at record {i}")
        if i in gpu:
            name = f"receipts/cuda/{i:04}.ok"
            expected_files.add(name)
            if len(step) != 3 or entries.get(name) != f"{i} {gpu_id}\n".encode():
                raise ValueError(f"CUDA receipt differs at record {i}")
    if expected_files != {name for name in entries if name.startswith("receipts/")}:
        raise ValueError("extra record receipt in the evidence bundle")
    if digest(hashes) != manifest["portable_pari_replay"]["sha256_of_concatenated_32_byte_step_program_hashes"]:
        raise ValueError("normalized PARI program digest differs")
    counts = {"PARI/GP": len(pari), "CUDA": len(gpu), "by_both": len(pari & gpu), "distinct": len(pari | gpu)}
    if counts != manifest["records_checked"] or len(pari | gpu) != len(steps):
        raise ValueError("incomplete replay coverage")
    primary = {name: ranges_to_set(ranges, len(steps))
               for name, ranges in manifest["sufficient_disjoint_cover"].items()}
    if primary != {"PARI/GP": pari, "CUDA": gpu - pari}:
        raise ValueError("disjoint cover differs")
    controls = manifest["controls"]
    if ({controls["small_positive_record"]} - (pari & gpu)
            or ("independent_head_record" in controls and controls["independent_head_record"] not in (pari & gpu))
            or controls["wrong_scalar"] != "q-2" or controls["expected_endpoint"] != "-Q"
            or controls["wrong_scalar_endpoint"] != "rejected with gcd(Z,n)=1"):
        raise ValueError("arithmetic control records differ")
    negative = controls["wrong_scalar_record"]
    if entries["controls/negative-scalar.txt"] != (
            f"CONTROL expected rejection of q-2 with unit Z, record {negative}\n".encode()):
        raise ValueError("scalar control transcript differs")
    print(f"Validated {len(steps)} linked records and the terminal prime {steps[-1][1]}.")
    print(f"PARI/GP receipts {len(pari)}, CUDA receipts {len(gpu)}, shared {len(pari & gpu)}.")


if __name__ == "__main__":
    main()
