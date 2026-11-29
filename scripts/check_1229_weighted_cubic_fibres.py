"""Exhaust the weighted cubic lifts W=rU over the elliptic abscissa census.

Compile the adjacent C++17 source with -O3 -lntl -lgmp and pass --backend
to replay the six minima and the known order components. Without a backend
the six winning polynomials are independently rebuilt in the U basis, and
the universal trisection is checked on all 1,955 irreducible specializations.
"""
import argparse
from collections import Counter
import csv
import gzip
from hashlib import sha256
import io
import json
from math import gcd, prod
from pathlib import Path
import subprocess

from flint import fmpz

from check_1229_elliptic_cubic_fibres import substitution
from check_1229_elliptic_norm_divisibility import ARCHIVE, DIGEST
from check_1229_sparse_frobenius import SUPPORTS, SUPPORT_DIGEST
from check_1229_three_prime_logarithms import require
from check_degree_1229 import GROUP, KNOWN, N, PRIMES
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of


def krylov_minpoly(c, taps):
    """Berlekamp--Massey on the constant coordinates of W^j in the U basis."""
    num, den = substitution(1-c, 0)
    modulus = sum((num**e * den**(N-e) for e in (0, *taps, N)), polynomial(0))
    d = 3*N
    require(modulus.degree() == d and irreducible(modulus), "incorrect U field")
    f = mask_of(modulus)

    def times_w(z):
        y = z ^ (z << 3) ^ ((z << 1) if c else 0)
        while y.bit_length() > d:
            y ^= f << (y.bit_length()-1-d)
        return y

    value = relation = previous = gap = 1
    history = length = 0
    for k in range(2*d):
        history = (history << 1) | (value & 1)
        if (history & relation).bit_count() & 1:
            saved = relation
            relation ^= previous << gap
            if 2*length <= k:
                length, previous, gap = k+1-length, saved, 0
        gap += 1
        value = times_w(value)
    require(length == d, "weighted cubic lift has unexpected degree")
    mask = int(bin(relation)[2:][::-1],2)
    z = 0
    for j in range(d,-1,-1):
        z = times_w(z) ^ ((mask >> j) & 1)
    require(z == 0, "reconstructed polynomial does not annihilate W")
    return mask


def trisection_mask(taps, powers):
    """Evaluate the minimal polynomial of beta^3 at Z^3+Z, with beta=1/r.

    If f(beta)=A(v)+beta B(v)+beta^2 C(v), v=beta^3, the determinant
    over F2(v) is A^3 + v B^3 + v^2 C^3 + v A B C.
    """
    parts = [[], [], []]
    for e in (0, *(N-i for i in reversed(taps)), N):
        power, residue = divmod(e, 3)
        parts[residue].append(power)
    result = 0
    for residue, exponents in enumerate(parts):
        for i in exponents:
            for j in exponents:
                result ^= powers[residue+2*i+j]
    for a in parts[0]:
        for b in parts[1]:
            for c in parts[2]:
                result ^= powers[1+a+b+c]
    return result


def trisection_census(records):
    supports = gzip.decompress(SUPPORTS.read_bytes())
    classes = gzip.decompress(ARCHIVE.read_bytes())
    require(sha256(supports).hexdigest() == SUPPORT_DIGEST and sha256(classes).hexdigest() == DIGEST,
            "incorrect signed norm classes or sparse supports")
    powers = [1]
    for _ in range(N):
        powers.append((powers[-1] << 3) ^ (powers[-1] << 1))
    # The keys are actual r supports; the reciprocal beta support enters trisection_mask.
    record, = [r for r in records if r["c"] == 0 and r["mode"] == 2]
    winner = tuple(record["taps"])
    examples = {}
    counts = Counter()
    weights = {}
    selected = []
    for i, row in enumerate(csv.DictReader(io.StringIO(supports.decode("ascii")))):
        direct = tuple(int(row[k]) for k in "abc")
        for j, taps in enumerate((direct,tuple(N-e for e in reversed(direct)))):
            flag = classes[2*i+j]
            require(flag in (0,1,2,4,5,6), "unknown signed-trace class")
            translated = bool(flag & 4)
            nonsplit = bool(flag & 3)
            if nonsplit:
                selected.append((int(not translated), *taps))
            if not translated:
                degrees = (N, 2*N)
            elif nonsplit:
                degrees = (3*N,)
                mask = trisection_mask(taps,powers)
                require(mask.bit_length() == 3*N+1 and mask&1, "invalid trisection")
                weights[taps] = mask.bit_count()
            else:
                degrees = (N, N, N)
            counts[degrees] += 1
            if degrees not in examples or taps == winner:
                examples[degrees] = taps
    require(counts == {(N,2*N):636254,(N,N,N):957,(3*N,):1955},
            "incorrect universal cubic splitting census")
    require(Counter(t[0] for t in selected) == {0:1955,1:424320} and len(weights) == 1955,
            "incomplete nonsplit census")
    # Digest of little-endian uint16 mode-2 weights from the original NTL
    # search in the native catalogue order. The backend also compares each row.
    digest = sha256(b"".join(w.to_bytes(2,"little") for w in weights.values())).hexdigest()
    require(digest == "3f09ababc6709be0c77a46a17c12673f73132562b7f6e2d2cc88a101883bbd0b",
            "trisection differs from the independent weighted cubic norm scan")
    require(min(weights.values()) == 99 and [t for t,w in weights.items() if w == 99] == [winner]
            and trisection_mask(winner,powers) == int(record["mask"],16), "weight-99 record differs")
    for degrees,taps in examples.items():
        poly = polynomial(trisection_mask(taps,powers))
        unit, factors = poly.factor()
        require(int(unit) == 1 and sorted(f.degree() for f,e in factors) == list(degrees)
                and all(e == 1 for f,e in factors) and prod((f for f,e in factors),start=polynomial(1)) == poly,
                "incorrect independent absolute factorization")
        print(f"Trisection at oriented r taps {taps} factors in binary degrees {degrees}.")
    print("All 1,955 irreducible Z^3+Z=beta^3 weights agree with the weighted norm; the unique minimum is 99.")
    return selected,weights


def weighted_minima(backend, records, digest, selected, trisection_weights):
    payload = "".join("%d %d %d %d\n" % row for row in selected).encode("ascii")
    scan = subprocess.run([backend],input=payload,stdout=subprocess.PIPE,check=True)
    require(sha256(scan.stdout).hexdigest() == digest, "full weight receipt differs")
    best = {}
    for (c,*taps), line in zip(selected,scan.stdout.splitlines(),strict=True):
        ws = list(map(int,line.split()))
        require(len(ws) == 3, "incomplete transformation orbit")
        if c == 0:
            require(ws[2] == trisection_weights[tuple(taps)], "independent trisection weight differs")
        for mode, weight in enumerate(ws):
            key = c,mode
            if key not in best or weight < best[key][0]:
                best[key] = (weight,[taps])
            elif weight == best[key][0]:
                best[key][1].append(taps)
    expect = {(r["c"],r["mode"]):(r["weight"],[r["taps"]]) for r in records}
    require(best == expect, "unexpected minimizing support, count, or weight")
    print("All 426,275 nonsplit fibres and their six binary projective images verified.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path,help="compiled adjacent NTL source")
    parser.add_argument("--relative-sieve",action="store_true",help="also replay the relative cofactor's progression product")
    args = parser.parse_args()
    data = json.loads((DATA/"degree-1229-weighted-cubic-fibres.json").read_text())
    records = data["records"]
    require(len(records) == 6 and {(r["c"],r["mode"]) for r in records} ==
            {(c,m) for c in (0,1) for m in (0,1,2)}, "missing minima")
    cache = {}
    for r in records:
        c, mode, taps = r["c"], r["mode"], tuple(r["taps"])
        if (c,taps) not in cache:
            cache[c,taps] = krylov_minpoly(c,taps)
        mask = cache[c,taps]
        if mode == 2:
            mask = int(bin(mask)[2:][::-1],2)
        if mode:
            mask = mask_of(polynomial(mask).compose(polynomial(3)))
        require(mask == int(r["mask"],16) and mask.bit_length() == 3*N+1 and
                mask.bit_count() == r["weight"], "wrong record polynomial")
    print("Six exact winning polynomials reconstructed from scalar field sequences.")
    q = GROUP+1
    relative = q*q+q+1
    ps = data["relative_primes"]
    L = prod(ps)
    R, remainder = divmod(relative,L)
    require(remainder == 0 and gcd(GROUP,relative) == gcd(R,L) == 1 and len(set(ps)) == len(ps) == 7
            and all(fmpz(p).is_prime() for p in (*ps,*PRIMES)), "incorrect small primes")
    selected, weights = trisection_census(records)
    if args.backend:
        backend = args.backend.resolve()
        weighted_minima(backend,records,data["weight_output_sha256"],selected,weights)
        actual = sorted((c,*taps) for c,taps in cache)
        rows = [" ".join(map(str,row)) for row in actual]
        source = [" ".join(map(str,(len(p),*p))) for p in (PRIMES,ps)]
        run = subprocess.run([backend,"components"],input="\n".join(source+rows)+"\n",
                             text=True,stdout=subprocess.PIPE,check=True)
        require(run.stdout.splitlines() == rows, "incomplete field-order audit")
        print("All four underlying sparse roots and norm-one elements pass 11 prime-index tests and both cofactor tests.")
    sieve = data["relative_progression"]
    k = sieve["log_block"]
    require(0 <= sieve["product"] < R and gcd(R,sieve["product"]) == 1, "incorrect progression receipt")
    if args.relative_sieve:
        from batch_degree_1229 import block_product
        require(block_product(R,6*N,k,method="lagrange") == sieve["product"], "relative progression product differs")
        print(f"Every prime of the relative residual exceeds {1+6*N*2**(2*k):,}.")
    floor = int(json.loads((DATA/"degree-1229-small-factor-floor.json").read_text())["floors"]["9"])
    require((KNOWN*floor*L*(1+6*N*2**(2*k))).bit_length()-1 == data["order_lower_bound_bits"],
            "incorrect order lower bound")


if __name__ == "__main__":
    main()
