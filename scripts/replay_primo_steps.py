"""Replay an archived PRIMO chain with independently resumable PARI/GP steps."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import NamedTemporaryFile

from check_primo_certificate import GP_CHECK, primo_steps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", required=True, type=Path, help="repository order table")
    parser.add_argument("--degree", required=True, type=int)
    parser.add_argument("--index", required=True, type=int, help="zero-based factor index in the row")
    parser.add_argument("--jobs", type=int, default=1, help="simultaneous single-step GP processes")
    parser.add_argument("--reverse", action="store_true", help="check the deepest chain records first")
    parser.add_argument("--range", nargs=2, type=int, metavar=("FIRST", "LAST"),
                        help="check this inclusive range of one-based record numbers")
    parser.add_argument("--checkpoint", required=True, type=Path, help="local directory for successful steps")
    parser.add_argument("--gp", default="gp")
    args = parser.parse_args()
    executable = shutil.which(args.gp)
    if not executable or args.jobs < 1:
        parser.error("an executable PARI/GP and a positive job count are required")
    gp = Path(executable).resolve()
    sys.set_int_max_str_digits(0)
    row = json.loads(args.table.read_text())[str(args.degree)]
    factors = row["order_factors"]
    if prod(factors) != 2**args.degree-1 or not 0 <= args.index < len(factors):
        raise ValueError("the factor index or field order is invalid")
    identifier = row["primo_certificates"][str(args.index)]
    if not isinstance(identifier, str) or not identifier.isdecimal():
        raise ValueError("select a factor with a direct archived PRIMO certificate")
    cert = args.table.parent / "mers-project-primality" / (identifier+".cert.gz")
    steps = primo_steps(cert, factors[args.index])
    first, last = args.range or (1, len(steps))
    if not 1 <= first <= last <= len(steps):
        parser.error(f"record numbers must be between 1 and {len(steps)}")
    selected = last - first + 1
    receipt_id = sha256(cert.read_bytes()+gp.read_bytes()+GP_CHECK.encode()).hexdigest()
    folder = args.checkpoint / receipt_id
    folder.mkdir(parents=True, exist_ok=True)

    def check(i, step):
        program = GP_CHECK+"print(checkstep("+json.dumps(step, separators=(",", ":"))+"));\n"
        digest = sha256(program.encode()).hexdigest()
        receipt = folder / f"{i:04}.ok"
        if receipt.exists() and receipt.read_text().split()[:1] == [digest]:
            return
        # The leading 17152-digit certificate records in degree 57131 need
        # more than 32 MB for PARI's elliptic-curve scalar multiplication.
        result = subprocess.run([str(gp), "-qf", "-s", "128M"], input=program, text=True,
                                capture_output=True, check=True)
        if result.stdout.splitlines() != ["1"] or result.stderr.strip():
            raise ValueError(f"PARI rejected PRIMO step {i}. {result.stderr[:300]}")
        with NamedTemporaryFile("w", dir=folder, delete=False) as handle:
            handle.write(digest+"\n")
        Path(handle.name).replace(receipt)

    print(f"Validated {len(steps)} chain links and the terminal prime. Replaying in {folder}.", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        indices = range(last, first-1, -1) if args.reverse else range(first, last+1)
        futures = [pool.submit(check, i, steps[i-1]) for i in indices]
        for count, future in enumerate(as_completed(futures), 1):
            future.result()
            if count%8 == 0:
                print(f"{count}/{selected} steps verified", flush=True)
    covered = f"All {selected} steps" if selected == len(steps) else f"Steps {first} through {last}"
    print(f"{covered} passed for factor {args.index} of 2^{args.degree}-1.")


if __name__ == "__main__":
    main()
