"""Check signed-power exclusions and exact four-digit integer thresholds.

Build the two neighboring C++ sources with g++ -O3 -std=c++17 -fopenmp.
Link check_1229_signed_logarithm_interval.cpp with -lntl -lgmp.
Run with python-flint==0.9.0 and pass one or both executables, for example

  python scripts/check_1229_signed_logarithm_relations.py \
      --interval-backend /tmp/interval --class-backend /tmp/classes --work /tmp/signed-shards

The class scan uses about 18 GB of temporary disk and 24 GB of RAM.
OMP_NUM_THREADS controls the parallel scans and sort.
"""
import argparse
import json
import subprocess
import tempfile
from math import comb, gcd, prod
from pathlib import Path

from check_1229_three_prime_logarithms import main as verify_logarithms
from check_degree_1229 import GROUP, N, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of

BASES = ("g", "product", "seroussi")


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def signed_word(digits):
    return sum((1 if d > 0 else -1) << (abs(d)-1) for d in digits if d)


def orbit_tag(z, primes):
    for small in primes[:2]:
        if z % small:
            _, k, sign = min((s*z*pow(2, k, small) % small, k, s)
                             for k in range(N) for s in (-1, 1))
            v = sign*z*pow(2, k, primes[-1]) % primes[-1]
            break
    else:
        v = pow(z, 2*N, primes[-1])
    return ((v & (2**64-1)) ^ ((v >> 64)*0x9e3779b97f4a7c15)) % 2**64


def run(command, contents=None):
    result = subprocess.run(list(map(str, command)), input=contents, text=True,
                            stdout=subprocess.PIPE, check=True)
    return result.stdout.splitlines()


def check_classes(backend, directory, logs, record):
    directory.mkdir(parents=True, exist_ok=True)
    primes = PRIMES[:3]
    rows = "".join(" ".join(str(log % p) for p in primes)+"\n" for log in logs)
    command = [backend, "control", directory, 0, 0, 0]
    require(run(command, rows) == ["signed rotations and planted mixed relation verified"],
            "failed signed-orbit control")
    total = sum(record["projected_words_by_weight"])
    args = [directory, 500000, 0, N//4]
    scan = run([backend, "scan", *args], rows)
    require(scan == ["mixed rows 7545039"]*6 +
            ["mixed distinct tags 43678680", f"scanned 0 307 rows {total} mixed prehits 0"],
            f"unexpected mixed scan: {scan}")
    one, two, three, _ = record["projected_words_by_weight"]
    extra = (127//2)*(one+two+three) + ((65535-127)//2)*(one+two)
    scaled = run([backend, "scaled", directory, 0, 0, 0], rows)
    require(scaled == [f"scaled {j} {extra}" for j in range(3)], "incorrect scaled catalogues")
    total += extra
    joined = run([backend, "join", directory, 0, 0, N//4+1], rows)
    key = record["hash_collision"]["key"]
    require(joined == [f"sorted 0 {total}", f"sorted 1 {total}", "joined 1 0 prehits 0",
                       f"sorted 2 {total}", f"direct prehit 2 0 {key} 1 1",
                       "joined 2 0 prehits 1", "joined 2 1 prehits 0"],
            f"unexpected four-word join: {joined}")
    exponents = [signed_word(record["hash_collision"][name])*logs[BASES.index(name)]
                 for name in ("g", "seroussi")]
    require(all(orbit_tag(e, primes) == key for e in exponents), "incorrect prehit words")
    left, right = exponents
    for p in primes:
        require(all((s*pow(2, k, p)*left-right) % p for k in range(N) for s in (-1, 1)),
                f"unexpected signed Frobenius identification modulo {p}")
    print(f"Verified {total:,} possibly scaled signed orbit representatives and resolved the sole hash collision.")


def model_text(field_mask, roots, logs, m):
    ratios = [a*pow(b, -1, m) % m for a in logs for b in logs]
    return "\n".join(map(str, [field_mask, *roots, *ratios]))+"\n"


def check_intervals(backend, logs, m, record):
    models = json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
    model = next(row for row in models if row["q"] == 1024)
    f = int(model["modulus_hex"], 16)
    roots = [2]+[int(model["sparse_root_hex"][name], 16) for name in BASES[1:]]
    limit = record["interval_limit"]
    require(limit == 2**83 and {(p["sparse_base"], p["integer_base"]) for p in record["ordered_pairs"]}
            == {(a, b) for a in BASES for b in BASES if a != b} and len(record["ordered_pairs"]) == 6,
            "incorrect interval coverage")
    count = 0
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "model.in"
        path.write_text(model_text(f, roots, logs, m))
        for pair in record["ordered_pairs"]:
            u = BASES.index(pair["sparse_base"])
            v = BASES.index(pair["integer_base"])
            result = run([backend, path, u, v, limit])
            minimum = pair["projected_minimum"]
            lo = record["two_term_entries"]
            distinct = record["distinct_two_term_residues"]
            checked = pair["field_checks"]
            require(result == [f"minimum {u} {v} {lo} {distinct} {minimum}",
                               f"summary {u} {v} {limit} {pair['interval_pairs']} {checked} 0"],
                    f"unexpected interval results for {(u,v)}: {result}")
            exponent = signed_word(pair["signed_one_based_positions"])
            require((exponent*logs[u]-minimum*logs[v]) % m == 0, "incorrect minimum witness")
            count += checked

        # A real field element planted at the first projected minimum must produce
        # an equality through the same circular-gap and canonical-split code.
        pair = record["ordered_pairs"][0]
        u, v = (BASES.index(pair[k]) for k in ("sparse_base", "integer_base"))
        minimum = pair["projected_minimum"]
        exponent = signed_word(pair["signed_one_based_positions"])
        require(gcd(minimum, GROUP) == 1, "invalid control exponent")
        planted = polynomial(roots[u]).pow_mod(exponent*pow(minimum, -1, GROUP) % GROUP, polynomial(f))
        changed = roots.copy()
        changed[v] = mask_of(planted)
        path.write_text(model_text(f, changed, logs, m))
        control = run([backend, path, u, v, minimum])
        positive = [line.split() for line in control if line.startswith("MATCH ")]
        require(any(int(line[3]) == minimum and signed_word(map(int, line[4:])) == exponent
                    for line in positive), "failed planted full-field minimum")
    require(count == 4847478, "unexpected total number of field checks")
    print(f"Verified all six minimum gaps and {count:,} original-field witnesses through 2^83.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interval-backend", type=Path)
    parser.add_argument("--class-backend", type=Path)
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    if not (args.interval_backend or args.class_backend) or (args.class_backend and not args.work):
        parser.error("give a backend and, for the class scan, a scratch directory with --work")
    verify_logarithms()
    receipt = json.loads((DATA / "degree-1229-three-prime-logarithms.json").read_text())
    record = json.loads((DATA / "degree-1229-signed-logarithm-relations.json").read_text())
    logs = [1]+[receipt["roots"][k]["logarithm_modulo_product"] for k in BASES[1:]]
    m = prod(PRIMES[:3])
    require(receipt["modulus"] == m and all(gcd(a, m) == 1 for a in logs), "incorrect logarithms")
    require(record["projected_words_by_weight"] ==
            [2**(k-1)*comb(N-1, k-1)//k for k in range(1, 5)], "incorrect signed orbit counts")
    if args.interval_backend:
        check_intervals(args.interval_backend.resolve(), logs, m, record)
    if args.class_backend:
        check_classes(args.class_backend.resolve(), args.work, logs, record)


if __name__ == "__main__":
    main()
