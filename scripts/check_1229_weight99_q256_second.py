"""Regenerate both rounds of the descent for the root with taps 3, 9 and 768.

The default uses q=256 at both levels. --mixed uses q=512 or 1024 in round two.

Pass the NTL executable built from check_1229_q512_norm_root_descent.cpp.
--check-parents also verifies each second-round identity in the original field.
--export writes rows (degree, A, B, signed exponent) in decimal.
--finder takes the executable built from degree_1229_dyadic.cpp and verifies
further substitutions from the selected terminal.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
from hashlib import sha256
from math import gcd
from pathlib import Path
import subprocess

from check_1229_q512_norm_denominators import line
from check_1229_quaternary_fibre_logs import NORM, require
from check_1229_weight99_mixed_halving import expand_parent, original_field_check, replay_parent, signed_rows
from check_1229_weight99_mixed_places import load
from check_degree_1229 import GROUP
from check_factor_base import DATA, polynomial


def first_round(backend):
    first = load("weight99-q256-halving")
    prior = load("weight99-mixed-places")
    row, = [r for r in prior["equations"] if r["j"] == 23]
    terms = Counter()
    for side, d, sign in (("numerator", 640, 1), ("denominator", 576, -1)):
        large = int(row[side]["large"], 16)
        counts = replay_parent(backend, large, d, 256, first[side])
        for pole in ((2, 0), (3, 0)):
            del counts[pole]
        for label, exponent in counts.items():
            terms[label] += sign*exponent
    require(sha256(signed_rows(terms).encode()).hexdigest() == first["signed_terminal_sha256"],
            "incorrect first-round input")
    return sorted(terms.items()), int(first["known_log"]), int(prior["small_norm_logs"]["0x5"])


def read_matrices(parents, path, magic):
    # Each matrix has leading entry 1. The other three entries are elements
    # of the binary field of degree 2d, encoded in its public polynomial basis.
    with gzip.open(path, "rb") as stream:
        require(stream.read(8) == magic, "invalid matrix archive")
        for (a, b), exponent in parents:
            degree = max(a.bit_length(), b.bit_length())-1
            width = degree//4
            raw = stream.read(3*width)
            require(len(raw) == 3*width, "truncated matrix")
            values = [int.from_bytes(raw[i:i+width], "little") for i in range(0, len(raw), width)]
            yield degree, (a,b), exponent, [1, *values]
        require(not stream.read(1), "trailing matrix bytes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--finder", type=Path, help="reproduce further reductions on the selected terminal")
    parser.add_argument("--mixed", action="store_true", help="use the 512- and 1024-element second-round lines")
    parser.add_argument("--check-parents", action="store_true")
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    require(args.jobs > 0, "worker count must be positive")
    backend = args.backend.resolve()
    parents, first_offset, log_x1 = first_round(backend)
    family, magic = ("mixed", b"MIXDHAL2") if args.mixed else ("q256", b"Q256HAL2")
    matrices = list(read_matrices(parents, DATA / f"degree-1229-weight99-{family}-second.bin.gz", magic))
    require(len(matrices) == 528, "incorrect matrix count")
    model, = [m for m in load("quaternary-models") if m["id"] == 21149]
    field = polynomial(int(model["binary_modulus_hex"],16))
    omega = polynomial(int(model["constant_generator_hex"],16))
    anchor = polynomial(2).pow_mod(NORM, field)
    g = polynomial(int(load("quaternary-anchor-bridge")["g_in_quaternary_hex"],16))
    beta = polynomial(int(load("weight99-circle")["beta_hex"],16)).compose_mod(g,field)

    def expand(item):
        degree, (a,b), e, matrix = item
        q = {320:1024, 288:512}[degree] if args.mixed else 256
        counts = expand_parent(backend, (a,b), degree, q, matrix)
        if args.check_parents:
            parent = (polynomial(a)+omega*polynomial(b)) % field
            original_field_check(backend, field, omega, parent.pow_mod(q*NORM, field), counts)
        if q == 1024:
            require(all(x % 2 == 0 for x in counts.values()), "cannot divide numerator exponents")
            counts = {label:x//2 for label,x in counts.items()}
        return e, counts

    combined = Counter()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for exponent, counts in pool.map(expand, matrices):
            for label, weight in counts.items():
                combined[label] += exponent*weight
    pole = combined.pop((2,0))
    require(pole == combined.pop((3,0)) == -12574720, "incorrect aggregate pole exponent")
    degree_counts = Counter(max(a.bit_length(),b.bit_length())-1 for a,b in combined)
    expected = {144:136224, 160:271656} if args.mixed else {144:69696, 160:69696}
    require(degree_counts == expected and all(combined.values()),
            "incorrect number or degrees of distinct terminal norms")
    if not args.mixed:
        distribution = Counter((max(a.bit_length(),b.bit_length())-1, e)
                               for (a,b),e in combined.items())
        require(distribution == {(160,1):66049, (160,-256):3598, (160,65536):49,
                                 (144,-1):66049, (144,256):3598, (144,-65536):49},
                "incorrect signed multiplicities")
    for shift in (pole, -256*320*1535, 256*288*1535):
        require(gcd(shift*(1+log_x1), GROUP) == 1, "nonprimitive ratio of pencil products")
    q_common = 512 if args.mixed else 256
    offset = (q_common*first_offset + pole*(1+log_x1)) % GROUP
    power_bit = 32+q_common.bit_length()-1
    target = beta.pow_mod(1 << power_bit,field)*anchor.pow_mod(-offset % GROUP,field) % field
    original_field_check(backend, field, omega, target, combined)
    if args.finder:
        examples = ((144, 22310475170396366735378126733234433981236991,
                     10684985429886100268904472805663745613834968, 30927),
                    (160, 1462738739601727595192592226279501814896302736489,
                     957540072929032402907926789907595838869821967557, 32016))
        if args.mixed:
            examples = ((144, 22300765499022518675421917350327235097508341,
                         18715937504374131700978646316526155578151744, 9926),)
        for d, a, b, index in examples:
            weight = 512 if args.mixed else {144:-1, 160:1}[d]
            require(combined[a,b] == weight, "incorrect third-round parent or signed weight")
            out = subprocess.check_output([args.finder.resolve(), "find-quaternary-256", str(index-1), "1"],
                                          input=line((a,b)), text=True)
            ra, rb, recovered, *matrix = map(int, out.split())
            require((ra,rb,recovered) == (a,b,index) and len(matrix) == 4, "incorrect third-round matrix")
            children = expand_parent(backend, (a,b), d, 256, matrix)
            parent = (polynomial(a)+omega*polynomial(b)) % field
            original_field_check(backend, field, omega, parent.pow_mod(256*NORM, field), children)
            print(f"Verified the degree-{d} parent's 264 relative-degree-8 factors at index {index}.")
    if args.export:
        with args.export.open("w") as output:
            for (a,b),e in sorted(combined.items()):
                output.write(line((max(a.bit_length(),b.bit_length())-1,a,b,e)))
    print(f"Verified all {len(matrices)} projective lines and the original-field product for beta^(2^{power_bit}).")
    print(f"Verified {len(combined):,} distinct factors of relative degree 16 and pole exponent {pole:,}.")


if __name__ == "__main__":
    main()
