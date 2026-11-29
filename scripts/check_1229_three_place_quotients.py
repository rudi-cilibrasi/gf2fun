"""Replay three-place quotients in the certified q=1024 model.

Use --dyadic PATH with the compiled scripts/degree_1229_dyadic.cpp to expand
the selected parents and check every signed field product.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from collections import Counter
import json
from math import gcd
from pathlib import Path
import subprocess

from check_1229_norm_height import sparse_root
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES, check_known_order
from check_factor_base import DATA, irreducible, modulus, polynomial
from period_coordinate import coordinate, mask_of


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def primitive(value, logarithm, field):
    return (gcd(logarithm, COFACTOR) == 1 and
            all(value.pow_mod(GROUP // p, field) != 1 for p in PRIMES))


def field_product(terms, field):
    """Group equal exponents to keep the large frontier replay inexpensive."""
    groups = {}
    for mask, exp in terms.items():
        if exp:
            groups[exp] = groups.get(exp, polynomial(1)) * polynomial(mask) % field
    out = polynomial(1)
    for exp, value in groups.items():
        if exp < 0:
            value = value.xgcd(field)[1] % field
        out = out * value.pow_mod(abs(exp), field) % field
    return out


def second_wave(row, frontier, field, backend, workers):
    # Each subprocess verifies the complete unprojected field identity for its
    # own parents before reporting their binary factors.
    parents = sorted(p for p, e in frontier.items() if e)
    steps = row["second_lines"]
    require(len(parents) == len(steps) == 1031 and
            all(p.bit_length() == 321 for p in parents), "wrong second-round parents")
    jobs = list(zip(parents, steps, strict=True))
    def chunk(batch):
        request = "\n".join([str(mask_of(field)), *(f"{p} {j}" for p, j in batch)])+"\n"
        output = subprocess.run([backend.resolve(), "expand-lines"], input=request,
                                text=True, capture_output=True, check=True).stdout
        rows = {p: {} for p, _ in batch}
        for line in output.splitlines():
            p, h, a, b = map(int, line.split())
            require(p in rows and h not in rows[p] and h.bit_length() == 161 and
                    a >= 0 and b >= 0 and a+b > 0, "unexpected second-round factor")
            rows[p][h] = a, b
        answer = Counter()
        for p, children in rows.items():
            require(sum(a for a, b in children.values()) == 1025 and
                    sum(b for a, b in children.values()) == 4, "incomplete second-round source")
            for h, (a, b) in children.items():
                answer[h] += frontier[p]*(a-1024*b)
        return answer
    next_wave = Counter()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for partial in pool.map(chunk, [jobs[i:i+10] for i in range(0, len(jobs), 10)]):
            next_wave.update(partial)
    degrees = Counter(p.bit_length()-1 for p, e in next_wave.items() if e)
    weights = Counter(e for e in next_wave.values() if e)
    require(degrees == {160: 1_060_899} and
            weights == {-1: 1_050_625, 1024: 10_250, -1048576: 24},
            "second-round signed support differs")
    print("  Second round has 1,060,899 distinct binary degree-160 places.")


def verify(row, field, root, backend, second, workers):
    q = 1024
    j, s = row["j"], row["gshift"]
    require(0 <= j < 1229 and s >= 0, "invalid Frobenius or generator shift")
    nominal = Counter({2: -s})
    lines = {}
    for side, sign in (("numerator", 1), ("denominator", -1)):
        polys = set()
        for piece in row[side]:
            p = int(piece["mask"], 16)
            e = piece["e"]
            require(p not in polys and isinstance(e, int) and e > 0 and
                    p.bit_length() - 1 == piece["degree"] and irreducible(polynomial(p)),
                    "invalid irreducible factor")
            polys.add(p)
            nominal[p] += sign * e
            if "line" in piece:
                require(p not in lines and piece["line"] > 0, "invalid halving")
                lines[p] = piece["line"]
    logs = {int(p, 16): int(v) for p, v in row["known_logs"].items()}
    require(all(0 <= v < COFACTOR and polynomial(p).pow_mod(KNOWN, field) ==
                polynomial(2).pow_mod(KNOWN*v, field) for p, v in logs.items()),
            "a supplied logarithm is wrong")
    small = Counter({p: nominal[p] for p in logs})
    large = Counter({p: v for p, v in nominal.items() if v and p not in logs})
    require(len(large) == 3 and lines.keys() <= large.keys(), "wrong initial support")
    offset = field_product(small, field)
    log = sum(v*logs[p] for p, v in small.items()) % COFACTOR
    rest = field_product(large, field)
    left = root.pow_mod(1 << j, field)
    require(offset*rest % field == left, "whole-root equation failed")
    require(primitive(offset, log, field) == row["known_multiplier_primitive"],
            "incorrect order classification of the known factor")
    print(f'{row["name"]} shift {j}, three relative degrees '
          f'{sorted((p.bit_length()-1)//gcd(p.bit_length()-1, 20) for p in large)}.')
    if backend is not None:
        request = "\n".join([str(mask_of(field)), *(f"{p} {l}" for p, l in lines.items())])+"\n"
        proc = subprocess.run([backend.resolve(), "expand-lines"], input=request, text=True,
                              capture_output=True, check=True)
        multiplicities = {p: {} for p in lines}
        for line in proc.stdout.splitlines():
            p, h, a, b = map(int, line.split())
            require(p in lines and h >= 2 and h not in multiplicities[p] and
                    a >= 0 and b >= 0 and a+b > 0, "unexpected expansion row")
            multiplicities[p][h] = a, b
        frontier = Counter({p: q*v for p, v in large.items() if p not in lines})
        denom = 0
        for p, children in multiplicities.items():
            half = (p.bit_length()-1)//2
            require(sum((h.bit_length()-1)*a for h, (a, b) in children.items()) == 1025*half
                    and sum((h.bit_length()-1)*b for h, (a, b) in children.items()) == 4*half
                    and all(half % (h.bit_length()-1) == 0 for h in children),
                    "incomplete split source or quartic cofactor")
            denom += half*large[p]
            for h, (a, b) in children.items():
                frontier[h] += large[p]*(a-q*b)
        degrees = Counter(h.bit_length()-1 for h, v in frontier.items() if v)
        weights = Counter(v for v in frontier.values() if v)
        require(dict(degrees) == {int(k): v for k, v in row["child_degrees"].items()} and
                dict(weights) == {int(k): v for k, v in row["child_exponents"].items()},
                "incorrect whole-root frontier")
        complete = frontier.copy()
        complete[0xa] += denom*q  # H1 = T^3+T
        require(field_product(complete, field)*offset.pow_mod(q, field) % field ==
                left.pow_mod(q, field), "composed whole-root field equality failed")
        print(f'  Complete signed field product, binary degrees {dict(sorted(degrees.items()))}.')
        if second and "second_lines" in row:
            second_wave(row, frontier, field, backend, workers)
    return j, offset, log, rest, set(large)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path)
    parser.add_argument("--second", action="store_true",
                        help="also expand all five complete second rounds, 5,304,495 leaves")
    parser.add_argument("--workers", type=int, default=4, help="parallel second-round batches")
    args = parser.parse_args()
    if args.workers < 1 or (args.second and not args.dyadic):
        parser.error("--second requires --dyadic, and --workers must be positive")
    field_mask = int(json.loads((DATA/"degree-1229-q1024-certificate.json").read_text())["modulus_hex"], 16)
    field = polynomial(field_mask)
    rows = json.loads((DATA/"degree-1229-three-place-quotients.json").read_text())
    values = {}
    for r in rows:
        key = r["name"], r["j"]
        require(key not in values, "repeated quotient")
        if "root_hex" in r:
            import csv
            import gzip
            from itertools import islice
            from check_1229_sparse_frobenius import SUPPORTS

            root = polynomial(int(r["root_hex"], 16))
            with gzip.open(SUPPORTS, "rt") as f:
                archived = next(islice(csv.DictReader(f), r["common_row_rep"], None))
            taps = [int(archived[k]) for k in ("a", "b", "c")]
            sparse = modulus(1229, taps)
            require(taps == r["taps"] == [77, 646, 861] and irreducible(sparse) and
                    root.degree() < 1229 and sparse.compose_mod(root, field) == 0,
                    "incorrect additional pentanomial root")
            check_known_order(sparse)
            reference = next(x for x in json.loads((DATA/"degree-1229-frobenius-models.json").read_text())
                             if x["q"] == 1024)
            require(coordinate(sparse).compose_mod(root, field) ==
                    polynomial(int(reference["period_hex"], 16)),
                    "the additional root has the wrong Gauss-period embedding")
            direct = {int(mask, 16): e for mask, e in r["direct_factors"]}
            require(sorted(p.bit_length()-1 for p in direct) == [1, 8, 16, 480, 720]
                    and all(e == (2 if p == 3 else 1) and irreducible(polynomial(p))
                            for p, e in direct.items()), "invalid direct polynomial factors")
            del direct[3]
            direct_value = polynomial(1)
            for p in direct:
                direct_value *= polynomial(p)
            require(direct_value*polynomial(3)**2 == root, "incorrect direct factorization")
        else:
            root = sparse_root(r["name"], field)
        values[key] = verify(r, field, root, args.dyadic, args.second, args.workers)
        if "root_hex" in r:
            j, _, _, places_value, places = values[key]
            require(not places.intersection(direct), "overlap in the seven-place product")
            glog = int(r["log_g_plus_one"])
            g = polynomial(2)
            require(0 <= glog < COFACTOR and (g+1).pow_mod(KNOWN, field) ==
                    g.pow_mod(KNOWN*glog, field), "wrong small factor logarithm")
            power = 1 << j
            seven = places_value * direct_value.pow_mod(power, field).xgcd(field)[1] % field
            require(seven == g*(g+1).pow_mod(2*power, field) % field and
                    primitive(seven, 1+2*power*glog, field), "incorrect seven-place order")
            print("The comparison with the direct four-place product is primitive.")
    exponents = {"product": [52, 55], "seroussi": [14, 130, 187, 594], "77-646-861": [120]}
    require(set(values) == {(name, j) for name, indices in exponents.items() for j in indices},
            "incomplete list of whole-root quotients")
    all_places = set()
    for v in values.values():
        require(not all_places.intersection(v[4]), "a place was reused")
        all_places.update(v[4])
    g = polynomial(2)
    for name, indices in exponents.items():
        for j, k in combinations(indices, 2):
            _, u, lu, a, _ = values[name, j]
            _, v, lv, b, _ = values[name, k]
            power = 1 << (k-j)
            six = a.pow_mod(power, field) * b.xgcd(field)[1] % field
            known = v * u.pow_mod(power, field).xgcd(field)[1] % field
            require(six == known and primitive(six, lv-power*lu, field),
                    f"six-place order proof failed for {name}, {j}, {k}")
            if (name, j, k) in {("product", 52, 55), ("seroussi", 14, 130)}:
                require(six == g.pow_mod(power, field), "wrong exact generator power")
    print("All seven six-place quotients are primitive, including the exact "
          "generator powers g^8 and g^(2^116).")


if __name__ == "__main__":
    main()
