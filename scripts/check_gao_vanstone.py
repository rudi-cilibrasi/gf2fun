"""Check the orders of type-II Gauss periods in Sophie Germain prime degrees."""

import argparse
import hashlib
import json
import re
import sys
from collections import defaultdict
from math import gcd, isqrt, prod
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / "data"
GAP_FACTORS = (36871, 46703, 10543179280661916121033,
               9536289355314392579996071515160583098298616686033085857)
PRIME_ORDERS = (9689, 21701, 859433, 43112609)
LARGE_CERTIFICATE = "1100000000013752311"
PRP_ONLY = {270059: (540119, 6481417, 7124976157756725967), 406583: (813167,)}
LOW_M_DIGEST = "07420150ce5e017c0afaf1559dcaea950a0641b89d82dae0f5288d044e392ae9"


def small_prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def eligible(n):
    return small_prime(n) and small_prime(2*n + 1)


def period_power(n, exponent):
    """Represent the positive power in F2[Z]/(Z^(2n+1)-1)."""
    if exponent <= 0:
        raise ValueError("positive exponent required")
    p = 2*n + 1
    mask = (1 << p) - 1
    residue = step = 1
    for bit in reversed(bin(exponent)[2:]):
        if bit == "1":
            other = p - step
            left = (residue << step) | (residue >> other)
            right = (residue << other) | (residue >> step)
            residue = (left ^ right) & mask
        step = 2*step % p
    return residue


def complete_rows():
    table = json.loads((DATA / "gao-vanstone-factorizations.json").read_text())
    rows = {}
    for key, listed in table.items():
        n = int(key)
        if not eligible(n) or any(type(p) is not int or p < 2 for p in listed):
            raise ValueError(f"invalid factor list in degree {n}")
        q, rem = divmod((1 << n) - 1, prod(listed))
        if rem or q < 2 or (listed and q < max(listed)):
            raise ValueError(f"invalid complementary factor in degree {n}")
        rows[n] = [*listed, q]
    if len(rows) != 60 or {n for n in rows if n < 1229} != {
            n for n in range(2, 1229) if eligible(n)}:
        raise ValueError("incomplete degree census")
    return rows


def check_powers(n, factors):
    m = (1 << n) - 1
    one = (1 << (2*n + 1)) - 2
    if not eligible(n) or prod(factors) != m or period_power(n, m) != one:
        raise ValueError(f"invalid full-order test in degree {n}")
    weights = []
    for divisor in sorted(set(factors)):
        residue = period_power(n, m // divisor)
        if residue == one:
            raise ValueError(f"proper order in degree {n}, index divisible by {divisor}")
        weights.append(residue.bit_count())
    return weights


def independent_powers(n, factors):
    """Use the ordinary minimal polynomial and polynomial modular powers in FLINT."""
    from flint import fmpz_mod_poly_ctx
    from check_product_range import prime_index_powers

    ring = fmpz_mod_poly_ctx(2)
    coeffs = [0] * (n + 1)
    # U_n + U_(n-1), where U_0=1, U_1=X, U_(j+2)=X U_(j+1)+U_j.
    for j in (n, n-1):
        for i in range(j//2 + 1):
            if (i & (j-2*i)) == 0:
                coeffs[j-2*i] = 1
    f = ring(coeffs)
    x = ring.gen()
    m = (1 << n) - 1
    if f.degree() != n or not f.is_irreducible() or not x.pow_mod(m, f).is_one():
        raise ValueError(f"ordinary polynomial check failed in degree {n}")
    for p, value in prime_index_powers(x, m, sorted(set(factors)), f):
        if value.is_one():
            raise ValueError(f"ordinary polynomial found index divisible by {p} in degree {n}")


def prove_factors(rows, gp, cache):
    from flint import fmpz
    from check_mers_project_orders import prove_with_certificate
    from check_product_range import certified_primes

    pending = {p for factors in rows.values() for p in factors}
    for name in ("gao-vanstone-prime-certificates.json.gz",
                 "mersenne-3201-3456-prime-certificates.json.gz",
                 "mersenne-prime-degrees-ecpp.json.gz"):
        pending -= certified_primes(DATA / name, pending, gp)
    for name in ("mers-project-sparse-orders.json", "mers-project-large-orders.json"):
        archive = json.loads((DATA / name).read_text())
        for n, factors in rows.items():
            if str(n) not in archive:
                continue
            record = archive[str(n)]
            if sorted(factors) != record["order_factors"]:
                raise ValueError(f"factorizations disagree in degree {n}")
            for i, proof in record["primo_certificates"].items():
                p = record["order_factors"][int(i)]
                if p in pending:
                    prove_with_certificate(p, proof, gp, cache)
                    pending.remove(p)
    if 130439 in rows:
        p = rows[130439][-1]
        prove_with_certificate(p, LARGE_CERTIFICATE, gp, cache)
        pending.remove(p)
    if not all(fmpz(p).is_prime() for p in pending):
        raise ValueError("an order factor is composite")
    print(f"Integer primality verified for all {len(rows)} selected degrees.")


def partial_scan(path, complete):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != LOW_M_DIGEST:
        raise ValueError("expected the archived Mers Project lowM.txt version")
    ds = defaultdict(set)
    for n, d in re.findall(rb"^M\(\s*(\d+)\s*\)C: (\d+)\s*$", raw, re.M):
        n = int(n)
        if n <= 25000 and n not in complete and eligible(n):
            ds[n].add(int(d))
    count = 0
    for n, divisors in ds.items():
        m = (1 << n) - 1
        for d in divisors:
            if m % d or period_power(n, m//d) == (1 << (2*n+1)) - 2:
                raise ValueError(f"failed partial test in degree {n} at divisor {d}")
            count += 1
    if (len(ds), count) != (312, 877):
        raise ValueError("partial archive count mismatch")
    print(f"{count} supplied-divisor tests passed in {len(ds)} further degrees.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, action="append", help="select exact-order rows")
    parser.add_argument("--cross-check", action="store_true", help="also power modulo each minimal polynomial with FLINT")
    parser.add_argument("--prove-primes", action="store_true", help="replay all integer proofs for the selected factor tables")
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--fetch-to", type=Path, help="optional cache for the external 130439 prime certificate")
    parser.add_argument("--partial", type=Path, metavar="LOWM", help="test the additional archived Mers Project divisors")
    parser.add_argument("--large-prps", action="store_true", help="test the two larger probable-prime cofactors conditionally")
    args = parser.parse_args()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    all_rows = complete_rows()
    rows = all_rows if args.degree is None else {n: all_rows[n] for n in args.degree}
    checks = 0
    for n, factors in rows.items():
        weights = check_powers(n, factors)
        if args.cross_check:
            independent_powers(n, factors)
        if n == 130439 and weights != [130440, 8190]:
            raise ValueError("degree-130439 cyclic residues disagree")
        checks += len(weights)
    if args.prove_primes:
        prove_factors(rows, args.gp, args.fetch_to)
    print(f"{len(rows)} field orders verified against the factor tables, {checks} distinct prime-index powers.")

    if args.degree is None:
        n = 1229
        m = (1 << n) - 1
        k = prod(GAP_FACTORS)
        cofactor = m // k
        weights = check_powers(n, [*GAP_FACTORS, cofactor])
        floor = 306572802022126287145
        if (gcd(k, cofactor) != 1 or k*floor <= 2**354
                or weights != [1246, 1242, 1288, 1186, 1252]):
            raise ValueError("degree-1229 components disagree")
        if not all(eligible(n) for n in PRIME_ORDERS):
            raise ValueError("prime-group Sophie Germain degree list is malformed")
        print("1229 passes all four known prime indices; its cofactor projection is nonidentity.")
    if args.partial:
        partial_scan(args.partial, all_rows)
    if args.large_prps:
        for n, primes in PRP_ONLY.items():
            q = ((1 << n) - 1) // prod(primes)
            weights = check_powers(n, [*primes, q])
            print(f"{n}: residue weights {weights}; full order is conditional on primality of the complementary factor.")


if __name__ == "__main__":
    main()
