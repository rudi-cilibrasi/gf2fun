"""Verify the Seroussi complement, its cubic factor and their dyadic prime representatives.

Run from the repository root with Python and python-flint.  With --cofactor
supply the checked complete 524,800-entry cofactor vector to recover the
offset contributed by all three base factors. With --dyadic, pass the NTL
executable compiled from degree_1229_dyadic.cpp to expand the four binary
pencils and check the two signed products of 2,058 factors.
"""
import argparse
import gzip
import json
import struct
import subprocess
from collections import Counter, defaultdict
from pathlib import Path

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_height_two import CERTIFICATE, Q, binary_polynomial, bits, scalar
from check_1229_height_two_norm_pairs import labels, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_weight99_fractions import norm_map
from check_degree_1229 import COFACTOR, N
from check_factor_base import DATA


RECORD = DATA / "degree-1229-height-two-seroussi-complement.json"


def check_small_logs(factors, data, cofactor):
    first, second, quadratic = factors[:3]
    packed = [bits(f[0]**2) for f in (first, second)]
    packed.append(Q * bits(quadratic[1]) + bits(quadratic[0]))
    bank = [v for v, in struct.iter_unpack("<I", labels())]
    positions = [bank.index(v) for v in packed]
    require(positions == data["small_label_indices"], "incorrect small norm labels")

    def total(vector, modulus):
        a, b, c = (vector[i] for i in positions)
        return ((a + b) * pow(2, -1, modulus) + c) % modulus

    raw = gzip.decompress((DATA / "degree-1229-height-two-radon-36871.bin.gz").read_bytes())
    vector = [v for v, in struct.iter_unpack("<H", raw)]
    require(len(vector) == len(bank) and total(vector, 36871) == data["small_log_36871"],
            "incorrect projected small-factor offset")
    print("The three base factors have combined logarithm 15381 modulo 36871.")
    if cofactor is not None:
        print("Combined cofactor logarithm:", total(cofactor_exponents(cofactor), COFACTOR))


def frobenius(value, exponent, ring, modulus):
    """Use relative modular compositions for large absolute Frobenius indices."""
    blocks, residual = divmod(exponent, N)
    value = value.pow_mod(1 << residual, modulus)
    if not blocks:
        return value
    image, width = ring.gen().pow_mod(1 << N, modulus), 1
    while blocks:
        def twist(poly):
            e = 1 << ((N*width) % 10)
            return ring([c**e for c in poly]).compose_mod(image, modulus)
        if blocks & 1:
            value = twist(value)
        blocks //= 2
        if blocks:
            image = twist(image)
            width *= 2
    return value


def check_cubic(cubic, modulus, u, v, x):
    h = x*x + x + v
    d = cubic[2] + 1
    a = (cubic[1] + v + d) / u
    b = (cubic[0] + d*v) / u
    require([bits(z) for z in (b, d, a)] == [16, 178, 760] and a*d != b,
            "incorrect cubic projectivity")
    source = a*x**(Q+1) + x**Q + b*x + d
    require((a*x+b)*u + (x+d)*h == cubic and
            source*h.pow_mod(Q, modulus) % modulus == cubic.pow_mod(Q, modulus),
            "incorrect compact cubic identity")
    linears = source.gcd(x.pow_mod(Q, source) + x)
    require(linears.degree() == 2 and source.gcd(source.derivative()).is_one(),
            "incorrect rational eigenpoints or repeated source roots")
    one, zero = a**0, a-a
    matrix = (b, d, a, one)

    def multiply(left, right):
        e, f, g, h = left
        i, j, k, l = right
        return (e*i+f*k, e*j+f*l, g*i+h*k, g*j+h*l)

    def scalar_power(n):
        value, step = (one, zero, zero, one), matrix
        while n:
            if n & 1:
                value = multiply(value, step)
            step = multiply(step, step)
            n //= 2
        return value[0] == value[3] and value[1] == value[2] == zero

    # Its two rational eigenlines diagonalize the projectivity. Every other
    # projective point has orbit length the exact order of the eigenvalue ratio.
    require(scalar_power(1023) and all(not scalar_power(1023//p) for p in (3,11,31)),
            "incorrect projective order")
    print("The cubic's unique ordinary source factors over F1024 in degrees 1, 1, 1023.")


def check_binary_bridge(data, model, norm_values, ring, modulus, backend=None):
    binary = fmpz_mod_poly_ctx(2)
    f_mask = int(json.loads((DATA / "degree-1229-q1024-certificate.json").read_text())["modulus_hex"], 16)
    f = binary_polynomial(f_mask, binary)
    g = binary_polynomial(int(model["certified_generator_hex"], 16), ring) % modulus
    require(binary_polynomial(f_mask, ring).compose_mod(g, modulus).is_zero(), "incorrect generator")
    replay = [str(f_mask)]
    pairs = []
    for name, target in norm_values.items():
        rec = data["binary_bridge"][name]
        coordinate = int(rec["coordinate"], 16)
        require(binary_polynomial(coordinate, ring).compose_mod(g, modulus) == target,
                "incorrect binary norm coordinate")
        value = binary_polynomial(coordinate, binary)
        lift = value + f*(binary.gen()**51 + binary_polynomial(rec["binary_lift_mask"], binary))
        require(lift.degree() == 1280 and lift.is_irreducible(), "incorrect binary one-prime lift")
        parents = [int(s, 16) for s in rec["binary_fraction"]]
        numerator, denominator = [binary_polynomial(mask, binary) for mask in parents]
        require(all(h.degree() == 640 and h.is_irreducible() for h in (numerator, denominator))
                and value*denominator % f == numerator, "incorrect binary two-prime quotient")
        replay.extend(f"{mask} {index}" for mask, index in zip(parents, rec["line_indices"], strict=True))
        pairs.append((name, parents, value))
        print(f"{name} norm: one binary degree-1280 prime or two degree-640 primes in the g model.")
    if backend is None:
        return

    run = subprocess.run([str(backend.resolve()), "expand-lines"], input="\n".join(replay)+"\n",
                         text=True, capture_output=True, check=True)
    terms = defaultdict(dict)
    for line in run.stdout.splitlines():
        parent, child, source, residual = map(int, line.split())
        require(child not in terms[parent] and child.bit_length()-1 == 320, "incorrect binary child")
        terms[parent][child] = source - 1024*residual
    require(set(terms) == {p for _, parents, _ in pairs for p in parents}, "incorrect parent set")
    for name, (num, den), value in pairs:
        exponents = Counter(terms[num])
        exponents.subtract(terms[den])
        require(Counter(exponents.values()) == {1:1025, -1:1025, 1024:4, -1024:4},
                "incorrect signed frontier")
        positive, negative = binary.one(), binary.one()
        for child, exp in exponents.items():
            power = binary_polynomial(child, binary).pow_mod(abs(exp), f)
            if exp > 0:
                positive = positive*power % f
            else:
                negative = negative*power % f
        require(value.pow_mod(1024, f)*negative % f == positive, "incorrect merged binary field identity")
        print(f"{name} norm: verified all 2,058 signed binary degree-320 factors in the original field.")


def check(cofactor=None, backend=None):
    data = json.loads(RECORD.read_text())
    archive = json.loads(gzip.decompress(CERTIFICATE.read_bytes()))
    row, = [m for m in archive["models"] if [m["u"], m["v"]] == data["model"] == [6,246]]
    require(data["root"] == "seroussi" and data["conjugate"] == 643 and
            data["base_modulus"] == "0x409" and data["coefficient_bits"] == 10,
            "incorrect embedding parameters")
    pencils = json.loads((DATA / "degree-1229-height-two-sparse-pencils.json").read_text())
    rec, = [p for p in pencils if (p["u"],p["v"],p["root"],p["j"]) == (6,246,"seroussi",643)]
    base = fq_default_ctx(modulus=binary_polynomial(0x409, fmpz_mod_poly_ctx(2)), var="z")
    ring = fq_default_poly_ctx(base)
    constants = [scalar(i, base) for i in range(Q)]
    x = ring.gen()

    def unpack(s):
        value = int(s, 16)
        return ring([constants[(value >> (10*i)) & (Q-1)] for i in range((value.bit_length()+9)//10)])

    modulus = unpack(row["relative_modulus_packed_hex"])
    root = binary_polynomial(int(row["sparse_root_hex"]["seroussi"], 16), ring) % modulus
    require(1 + sum((root.pow_mod(i, modulus) for i in (2,6,15,N)), ring.zero()) == 0 and
            (x*(x**(2*Q)+x**Q+constants[246])+constants[6]) % modulus == 0,
            "incorrect sparse root or field relation")
    quartic = ring([constants[v] for v in rec["p"]])
    complement, remainder = divmod(root.pow_mod(1 << 643, modulus), quartic)
    require(remainder.is_zero() and complement.degree() == 1224 and quartic.is_irreducible()
            and not (complement % quartic).is_zero(), "incorrect quartic complement")
    product = ring([constants[data["unit"]]])
    factors = []
    for degree, mult, mask in data["factors"]:
        f = unpack(mask)
        require(f.is_monic() and f.degree() == degree and mult == 1 and f.is_irreducible()
                and f not in factors, "incorrect irreducible record")
        factors.append(f)
        product *= f
    require(product == complement and [f.degree() for f in factors] == [1,1,2,3,44,430,743],
            "incorrect complete factorization")
    print("Verified all seven distinct literal factors and their product in F1024[T].")
    check_small_logs(factors, data, cofactor)
    check_cubic(factors[3], modulus, constants[6], constants[246], x)

    norm = norm_map(ring, modulus)
    y = norm(complement)
    require(norm(quartic)*y % modulus == root.pow_mod(10 << 643, modulus),
            "incorrect original norm equation")
    for rec in data["complement_fractions"]:
        value = frobenius(complement,rec["j"],ring,modulus)
        a, b, c, d = modulus, value, ring.zero(), ring.one()
        while b.degree() > rec["height"]:
            quotient, remainder = divmod(a,b)
            a,b,c,d = b,remainder,d,c+quotient*d
        require(value*d % modulus == b and b.gcd(d).is_one(), "incorrect fraction")
        for side, profile in [(b, rec["numerator"]), (d, rec["denominator"])]:
            unit, parts = side.factor()
            total = ring([unit])
            received = []
            for prime, count in parts:
                require(prime.is_irreducible(), "incorrect fraction prime")
                total *= prime**count
                received.extend([prime.degree()]*count)
            require(total == side and sorted(received) == profile, "incorrect fraction profile")
        require(norm(d)*y.pow_mod(1 << (rec["j"] % N), modulus) % modulus == norm(b),
                "incorrect full-field norm fraction")
        print(f"j={rec['j']}: numerator {rec['numerator']}, denominator {rec['denominator']}.")

    rec = data["cubic_fraction"]
    value = factors[3].pow_mod(1 << rec["j"], modulus)
    a, b, c, d = modulus, value, ring.zero(), ring.one()
    high = None
    while b.degree() > 972:
        if b.degree() == 1024:
            high = (b, d)
        quotient, remainder = divmod(a, b)
        a, b, c, d = b, remainder, d, c + quotient*d
    require(high is not None, "missing degree-1024 approximant")
    coefficient = constants[rec["coefficient"]]
    numerator, denominator = b + coefficient*high[0], d + coefficient*high[1]
    require([numerator.degree(), denominator.degree()] == rec["degrees"] == [1024,256]
            and numerator.is_irreducible() and denominator.is_irreducible()
            and value*denominator % modulus == numerator,
            "incorrect two-prime cubic fraction")
    print(f"The cubic to power 2^{rec['j']} equals a ratio of primes of degrees 1024 and 256.")

    check_binary_bridge(data, row, {"cubic": norm(factors[3]), "complement": y},
                        ring, modulus, backend)

    targets = {"cubic": factors[3], "complement": complement, "root": root}
    require(set(data["dyadic_lifts"]) == set(targets), "missing dyadic lift")
    for name, (a,b) in data["dyadic_lifts"].items():
        target = targets[name]
        prime = target + modulus*(x**819 + constants[b]*x + constants[a])
        require(prime.degree() == 2048 and prime % modulus == target and prime.is_irreducible(),
                f"incorrect {name} dyadic lift")
        print(f"{name}: one irreducible degree-2048 lift with coefficients {a}, {b}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cofactor", type=Path)
    parser.add_argument("--dyadic", type=Path, help="backend compiled from degree_1229_dyadic.cpp")
    args = parser.parse_args()
    check(args.cofactor, args.dyadic)
