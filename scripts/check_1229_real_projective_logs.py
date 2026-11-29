"""Recover the numerical logarithms from every nonsingular real linear Hermitian pencil."""

import argparse
from collections import Counter
import hashlib
import json
from math import gcd
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_1229_factor_base_orders import read_table
from check_1229_octic_norms import fixed_masks
from check_1229_sieved_quotients import require
from check_degree_1229 import COFACTOR, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


ARCHIVE = DATA / "degree-1229-real-projective-log-census.json"


def encode(values):
    return "".join(" ".join(map(str, (*key, e))) + "\n" for key, e in sorted(values.items()))


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def recover(backend, work):
    model, table = read_table()
    linear = work / "linear.txt"
    with linear.open("w") as stream:
        print(COFACTOR, file=stream)
        for mask, e in table.items():
            print(mask, e, file=stream)
    run = subprocess.run([str(backend.resolve()), "real-logs", str(linear)],
                         text=True, capture_output=True, check=True)
    rows = {}
    orbit_count = Counter()
    single, pairs = {}, {}
    seen = set()
    for line in run.stdout.splitlines():
        a, b, d, length, n, *rest = map(int, line.split())
        require((a, b, d) not in rows and 10 % length == 0 and len(rest) == 2*n+1
                and n in (0, 1, 2), "invalid projective orbit")
        rows[a, b, d] = line
        orbit_count[n] += length
        masks = tuple(rest[:-1:2])
        mult = rest[1:-1:2]
        e = rest[-1]
        require(0 <= e < COFACTOR and list(masks) == sorted(set(masks)) and not seen.intersection(masks),
                "norms recur in different orbits")
        seen.update(masks)
        if not n:
            require(e == 0, "a fully known row has a nonzero residual")
            continue
        require(len(set(mult)) == 1 and min(mult) > 0, "unexpected norm multiplicities")
        log = e * pow(mult[0], -1, COFACTOR) % COFACTOR
        require(gcd(log, COFACTOR) == 1, "a cofactor logarithm is not a unit")
        (single if n == 1 else pairs)[masks] = log
    require(sum(orbit_count.values()) == 1024**2, "the census misses a nonsingular real form")
    text = "".join(rows[key] + "\n" for key in sorted(rows))
    return model, single, pairs, len(rows), digest(text)


def verify_orders(backend, model, values, pair, expected):
    masks = []
    rows = [" ".join(map(str, (model, *PRIMES)))]
    for factors, e in sorted(values.items()):
        mask = mask_of(polynomial(factors[0])*polynomial(factors[1])) if pair else factors[0]
        masks.append(mask)
        rows.append(f"{mask} {e}")
    run = subprocess.run([str(backend.resolve()), "--residues" if pair else "--extended"],
                         input="\n".join(rows)+"\n", text=True, capture_output=True, check=True)
    census = {}
    for m, line in zip(masks, run.stdout.splitlines(), strict=True):
        p, weight, failures = map(int, line.split())
        require(p == m and 0 < weight <= 1230, "wrong field element in order replay")
        if failures:
            census[hex(p)] = failures
    require(census == expected, "known-prime failures differ")
    print(f"Confirmed {len(masks)-len(census):,} full orders among {len(masks):,} field values.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path, help="compiled scripts/degree_1229_terminal_census.cpp")
    parser.add_argument("--orders", type=Path, help="also run compiled scripts/census_1229_factor_base.cpp")
    parser.add_argument("--export", type=Path, help="directory for the individual and pair logarithms")
    args = parser.parse_args()
    cert = json.loads(ARCHIVE.read_text())
    with TemporaryDirectory() as tmp:
        model, single, pairs, count, check = recover(args.backend, Path(tmp))
    one, two = encode(single), encode(pairs)
    require(count == cert["coefficient_orbits"] and check == cert["census_sha256"]
            and digest(one) == cert["single_logs_sha256"] and digest(two) == cert["pair_logs_sha256"],
            "census or derived logarithms differ")
    fixed = fixed_masks()
    degrees = Counter(m.bit_length()-1 for m, in single)
    new = Counter(m.bit_length()-1 for m, in single if m not in fixed)
    require(degrees == {int(k): v for k, v in cert["single_by_binary_degree"].items()}
            and new == {int(k): v for k, v in cert["new_by_binary_degree"].items()},
            "catalogue comparison differs")
    print(f"Verified {count:,} projective orbits, {len(single):,} individual and {len(pairs):,} pair logarithms.")
    print("Additional individual logarithms by binary degree:", dict(sorted(new.items())), flush=True)
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        (args.export / "individual-logs.txt").write_text(one)
        (args.export / "pair-logs.txt").write_text(two)
    if args.orders:
        verify_orders(args.orders, model, single, False, cert["single_failures"])
        verify_orders(args.orders, model, pairs, True, cert["pair_failures"])


if __name__ == "__main__":
    main()
