"""Replay balanced whole-root fractions for X^1229+X^768+X^9+X^3+1.

The default independently factors the selected witnesses and checks their
norm multipliers in the fixed binary generator. --all recomputes the full
1,229-row degree catalogue using direct factorization over F1024.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from math import gcd

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import CERTIFICATE, binary_polynomial, bits, scalar
from check_factor_base import DATA, polynomial

N = 1229
Q = 1024
HEIGHT = 615
PRIME = 36871
RECEIPT = DATA / "degree-1229-weight99-fractions.json.gz"


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def model():
    with gzip.open(CERTIFICATE, "rt") as stream:
        entries = json.load(stream)
    row, = [r for r in entries["models"] if (r["u"], r["v"]) == (6, 246)]
    base = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var="z")
    ring = fq_default_poly_ctx(base)
    constants = [scalar(i, base) for i in range(Q)]
    packed = int(row["relative_modulus_packed_hex"], 16)
    modulus = ring([constants[(packed >> (10*i)) & 1023] for i in range(N+1)])
    generator = binary_polynomial(int(row["certified_generator_hex"], 16), ring) % modulus
    binary_mod = int(json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())["modulus_hex"], 16)
    binary_root = int(json.loads((DATA / "degree-1229-weight99-circle.json").read_text())["beta_hex"], 16)
    require(binary_polynomial(binary_mod, ring).compose_mod(generator, modulus).is_zero(),
            "incorrect embedding of the certified generator")
    root = binary_polynomial(binary_root, ring).compose_mod(generator, modulus)
    require(sum((root.pow_mod(e, modulus) for e in (3, 9, 768, N)), ring.one()).is_zero(),
            "incorrect embedding of the sparse root")
    return ring, modulus, generator, root, binary_mod


def fraction(modulus, root, ring):
    a, b = modulus, root
    c, d = ring.zero(), ring.one()
    while b.degree() > HEIGHT:
        quotient, remainder = divmod(a, b)
        a, b = b, remainder
        c, d = d, c + quotient*d
    require(b and d and (root*d) % modulus == b and b.gcd(d).is_one(),
            "incorrect reduced fraction")
    return b, d


def factorizations(modulus, root, ring):
    result = []
    for value in fraction(modulus, root, ring):
        unit, factors = value.factor()
        product = ring([unit])
        for factor, multiplicity in factors:
            product *= factor**multiplicity
        require(product == value, "the factors do not reconstruct their polynomial")
        result.append(factors)
    return result


def profile(both):
    return [sorted(poly.degree() for poly, mult in factors for _ in range(mult))
            for factors in both]


def statistics(rows):
    def odd(d):
        return d // (d & -d)

    metrics = [
        ("largest_degree_10", max),
        ("largest_degree_20", lambda ds: max(d // gcd(2, d) for d in ds)),
        ("largest_odd_part", lambda ds: max(map(odd, ds))),
        ("second_largest_odd_part", lambda ds: sorted(map(odd, ds))[-2]),
        ("factor_count_10", len),
        ("factor_count_20", lambda ds: sum(gcd(2, d) for d in ds)),
        ("nonlinear_10", lambda ds: sum(d > 1 for d in ds)),
        ("nonlinear_after_20_grouping", lambda ds: sum(d > 2 for d in ds)),
        ("nonlinear_20", lambda ds: sum(gcd(2, d) for d in ds if d > 2)),
        ("nondyadic_10", lambda ds: sum(odd(d) > 1 for d in ds)),
        ("nondyadic_20", lambda ds: sum(gcd(2, d) for d in ds if odd(d) > 1)),
    ]
    output = {}
    for name, function in metrics:
        values = [function(numerator + denominator) for numerator, denominator in rows]
        minimum = min(values)
        output[name] = [minimum, [j for j, value in enumerate(values) if value == minimum]]
    return output


def norm_map(ring, modulus):
    # sigma^k acts both on the coefficients and on the relative indeterminate.
    # Use 1+q+...+q^9 with q=2^1229 via a 2,4,8,10 addition chain.
    images = {1: ring.gen().pow_mod(1 << N, modulus)}

    def sigma(value, k):
        twist = ring([c**(1 << ((N*k) % 10)) for c in value])
        return twist.compose_mod(images[k], modulus)

    for k in (1, 2, 4):
        images[2*k] = sigma(images[k], k)

    def norm(value):
        if value.is_one():
            return value
        pair = value*sigma(value, 1) % modulus
        four = pair*sigma(pair, 2) % modulus
        eight = four*sigma(four, 4) % modulus
        return eight*sigma(pair, 8) % modulus

    return norm


def component(both, kind, ring, modulus):
    products = []
    for factors in both:
        product = ring.one()
        for factor, multiplicity in factors:
            degree = factor.degree()
            chosen = degree <= 2 if kind == "split" else degree & (degree-1) == 0
            if chosen:
                product *= factor**multiplicity
        products.append(product)
    return products[0]*products[1].inverse_mod(modulus) % modulus


def verify_records(data):
    ring, modulus, generator, root, binary_mod = model()
    norm = norm_map(ring, modulus)
    group = (1 << N) - 1
    binary_field = polynomial(binary_mod)
    base_projection = polynomial(2).pow_mod(group//PRIME, binary_field)
    require(not base_projection.is_one(), "trivial generator projection")
    current, previous = root, 0
    for record in data["witnesses"]:
        j = record["j"]
        current = current.pow_mod(1 << (j-previous), modulus)
        previous = j
        both = factorizations(modulus, current, ring)
        require(profile(both) == data["profiles"][j], f"factor degrees differ at {j}")
        for kind, witness in record["components"].items():
            actual = component(both, kind, ring, modulus)
            projected_norm = norm(actual)
            mask = int(witness["generator_coordinates"], 16)
            lifted = binary_polynomial(mask, ring).compose_mod(generator, modulus)
            require(lifted == projected_norm, f"incorrect {kind} norm at {j}")
            require(polynomial(mask).pow_mod(group//PRIME, binary_field) ==
                    base_projection.pow_mod(witness["log_mod_36871"], binary_field),
                    f"incorrect projected logarithm at {j}")
            # The monic-factor leading units belong to F1024 and have norm 1.
            # Check the complementary norm independently, retaining the actual
            # leading scalar in this quotient.
            complement = current*actual.inverse_mod(modulus) % modulus
            require(norm(complement)*projected_norm % modulus == current.pow_mod(10, modulus),
                    f"incorrect signed complementary norm at {j}")
        print(f"Verified conjugate {j}, profile {data['profiles'][j]}.", flush=True)


def check_block(args):
    start, rows = args
    ring, modulus, _, root, _ = model()
    current = root.pow_mod(1 << start, modulus)
    for offset, expected in enumerate(rows):
        require(profile(factorizations(modulus, current, ring)) == expected,
                f"factorization mismatch at {start+offset}")
        current = current*current % modulus
    return len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="factor all 1,229 fractions independently")
    parser.add_argument("--jobs", type=int, default=1, help="workers for --all")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with gzip.open(RECEIPT, "rt") as stream:
        data = json.load(stream)
    rows = data["profiles"]
    require(len(rows) == N and all(0 < sum(a) <= HEIGHT and 0 < sum(b) <= N-HEIGHT-1
            and all(d > 0 for d in a+b) for a, b in rows), "invalid profile dimensions")
    require(statistics(rows) == data["statistics"], "incorrect catalogue extrema")
    verify_records(data)
    if args.all:
        blocks = [(j, rows[j:j+32]) for j in range(0, N, 32)]
        with ProcessPoolExecutor(args.jobs) as pool:
            require(sum(pool.map(check_block, blocks)) == N, "incomplete independent census")
    print(f"Verified {len(rows)} archived profiles and {len(data['witnesses'])} exact fraction witnesses.")


if __name__ == "__main__":
    main()
