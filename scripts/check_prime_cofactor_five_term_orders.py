"""Check the short binary relations excluded at two proven Mersenne cofactors.

The replay uses only the Python standard library. Optional --enumerate
checks coset memberships again by generating every power of two modulo p.
"""
import argparse
from binascii import hexlify
import gzip
from hashlib import sha256
from math import isqrt
from pathlib import Path

from check_130439 import SQUARE_DIGITS


# degree, subgroup order p, generating coset, rows, columns
MINORS = (
    (136883, 536581361, 213845392,
     (20585848, 105872755, 228614022, 453209647, 877286, 213845392),
     (193259544, 524092121, 521812731, 270013587, 1, 0)),
    (221509, 292391881, 239417710,
     (127219277, 159966927, 41914841, 77927805, 291195912, 250136, 239417710),
     (112198433, 165847538, 124932721, 161489905, 36407083, 1, 0)),
)



# Interior taps, the proper trinomial divisor and the index-p residue hash.
# Residues have one fixed-width little-endian bit for each coefficient.
WITNESSES = {
    136883: ((197, 267, 464), 0x13, 68318, 40451,
             "8e4e82741e19e500856e6dffd1d88d30ecf393e06d6cafe2c5f4daea86023e3a"),
    221509: ((13, 21, 74), 0x7, 111040, 246,
             "5ce19d30b356621ec9b50f9cce69ed6b47451dffc1f15664a6044a170c2f1458"),
}

def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def prime_divisors(value):
    factors = []
    prime = 2
    while prime*prime <= value:
        if value % prime == 0:
            factors.append(prime)
            while value % prime == 0:
                value //= prime
        prime += 1 if prime == 2 else 2
    if value > 1:
        factors.append(value)
    return factors


def verify_minor(n, p, multiplier, rows, columns, enumerate_cosets=False):
    require(prime_divisors(p) == [p] and prime_divisors(n) == [n], "incorrect prime")
    index, rem = divmod(p-1, n)
    require(rem == 0 and pow(2, n, p) == 1 and 2 % p != 1, "wrong order of two")
    cls = pow(multiplier, n, p)
    require(pow(cls, index, p) == 1 and
            all(pow(cls, index//l, p) != 1 for l in prime_divisors(index)),
            "diagonal coset does not generate the quotient")
    require(len(rows) == len(columns) and len(rows) in (6, 7), "wrong matrix size")
    if enumerate_cosets:
        subgroup = set()
        a = 1
        for _ in range(n):
            subgroup.add(a)
            a = (2*a) % p
        require(len(subgroup) == n and a == 1, "wrong subgroup enumeration")
        diagonal = {multiplier*a % p for a in subgroup}
    for i, u in enumerate(rows):
        for j in range(i, len(columns)):
            value = (u+columns[j]) % p
            require(pow(value, n, p) == (cls if j == i else 1), "incorrect triangular minor")
            if enumerate_cosets:
                require(value in (diagonal if i == j else subgroup), "enumerated coset differs")
    require(divmod((1 << n)-1, p)[1] == 0, "small prime does not divide the group")
    print(f"Degree {n}, prime {p}: index {index} in the exponent group, "
          f"binary cyclic-code distance at least {len(rows)}.")


def trinomial_divisor(n, divisor):
    value = 1
    top = 1 << (divisor.bit_length()-1)
    for _ in range(n):
        value <<= 1
        if value & top:
            value ^= divisor
    value ^= 5
    while value >= top:
        value ^= divisor << (value.bit_length()-divisor.bit_length())
    return value == 0


def x_power(n, taps, exponent):
    modulus_mask = (1 << n)-1
    value = 1
    for bit in bin(exponent)[2:]:
        digits = hexlify(value.to_bytes((value.bit_length()+7)//8, "big"))
        value = int.from_bytes(digits.translate(SQUARE_DIGITS), "big") << (bit == "1")
        while high := value >> n:
            value = (value & modulus_mask) ^ high
            for tap in taps:
                value ^= high << tap
    return value


def verify_witness(n, p):
    taps, divisor, expected_large, expected_small, digest = WITNESSES[n]
    require(n % 8 in (3, 5) and trinomial_divisor(n, divisor), "Swan exception survived")
    require(tuple(sorted(set(taps))) == taps and 0 < taps[0] < taps[-1] < n, "bad taps")
    order = (1 << n)-1
    cofactor, rem = divmod(order, p)
    require(rem == 0 and cofactor > p, "incorrect group decomposition")
    require(x_power(n, taps, order+1) == 2, "full Frobenius power failed")
    large = x_power(n, taps, cofactor)
    small = x_power(n, taps, p)
    require(large != 1 and small != 1, "proper root order")
    require((large.bit_count(), small.bit_count()) == (expected_large, expected_small),
            "prime-index residue weight mismatch")
    require(sha256(large.to_bytes((n+7)//8, "little")).hexdigest() == digest,
            "prime-index residue checksum mismatch")
    print(f"Degree {n}, taps {taps}: primitive, index-power weights "
          f"{expected_large} and {expected_small}; proper divisor of the only "
          f"remaining trinomial is {divisor:#x}.")



# SHA-256 is over the original uncompressed certificate. Both chains consist of
# elliptic steps only; this audit does not repeat the published curve multiplications.
CHAINS = {
    136883: (2066, 36436780189900859,
             "92ca078bd99bc9e3577ea23933421537afee4088fcaa78d332a284092ba77ddb"),
    221509: (3541, 144162888478261693,
             "c1d0327caaa3a4a86d69d696eaaaef72b81ef7af5505f632a5869ef1570053b0"),
}


def read_records(stream, digest):
    name = None
    fields = {}
    for raw in stream:
        digest.update(raw)
        line = raw.decode("ascii").strip()
        if line.startswith("[") and line.endswith("]"):
            if name is not None:
                yield name, fields
            name, fields = line[1:-1], {}
        elif "=" in line:
            key, value = line.split("=", 1)
            fields[key] = value
    if name is not None:
        yield name, fields


def verify_chain(n, p, path):
    count, terminal, checksum = CHAINS[n]
    value = ((1 << n)-1)//p
    digest = sha256()
    checked = 0
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rb") as stream:
        for name, fields in read_records(stream, digest):
            if name == "PRIMO - Primality Certificate":
                require(int(fields["Format"]) == 4 and int(fields["TestCount"]) == count,
                        "unexpected PRIMO format or record count")
            elif name == "Candidate":
                require(int(fields["N"].replace("$", "0x"), 0) == value, "wrong ECPP candidate")
            elif name.isdecimal():
                checked += 1
                require(int(name) == checked, "disordered ECPP elliptic records")
                weight = int(fields["W"].replace("$", "0x"), 0)
                divisor = int(fields["S"].replace("$", "0x"), 0)
                require(divisor > 0, "invalid elliptic order cofactor")
                child, rem = divmod(value+1-weight, divisor)
                require(rem == 0 and 1 < child < value and (isqrt(child)-1)**4 > value,
                        "broken ECPP link or inadequate child size")
                value = child
    require(checked == count and value == terminal and digest.hexdigest() == checksum,
            "wrong ECPP receipt or terminal prime")
    # A residue of exact order value-1 proves primality of the terminal integer.
    factors = prime_divisors(value-1)
    require(any(pow(g, value-1, value) == 1 and
                all(pow(g, (value-1)//ell, value) != 1 for ell in factors)
                for g in range(2, 100)), "terminal integer primality check failed")
    print(f"Degree {n}: original certificate hash, all {count} elliptic chain links, "
          f"child-size bounds and terminal prime {terminal} verified.")



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--enumerate", action="store_true", help="check both cosets as explicit sets")
    parser.add_argument("--powers", action="store_true", help="replay every full-order field power")
    parser.add_argument("--degree", type=int, choices=sorted(WITNESSES), help="select one degree")
    parser.add_argument("--certificate", type=Path, help="audit a raw or gzipped original PRIMO chain")
    args = parser.parse_args()
    if args.certificate and args.degree is None:
        parser.error("--certificate requires --degree")
    for n, p, multiplier, rows, columns in MINORS:
        if args.degree is not None and n != args.degree:
            continue
        verify_minor(n, p, multiplier, rows, columns, args.enumerate)
        if args.powers:
            verify_witness(n, p)
        if args.certificate:
            verify_chain(n, p, args.certificate)


if __name__ == "__main__":
    main()
