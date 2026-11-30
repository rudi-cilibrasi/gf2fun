"""Verify the minimal-polynomial weights in four height-two norm families.

    c++ -O3 -std=c++17 scripts/check_1229_height_two_signed_weights.cpp -lntl -o /tmp/signed-weights
    python scripts/check_1229_height_two_signed_weights.py /tmp/signed-weights

Each digest covers the 2,458 minimal polynomials in positive- then negative-sign
order, with increasing Frobenius shift and 154 little-endian bytes per mask.
"""
import argparse
import hashlib
import json
import subprocess
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path

from check_degree_1229 import COFACTOR, GROUP, N, PRIMES
from check_factor_base import DATA, polynomial


FAMILIES = (
    ("W0", "r", 553, 675, -1, 199, "c89c4b6c58772f35447885aad2ebe965661dfa69da8739062e76922fa1950187"),
    ("V", "r", 557, 673, 1, 1084, "b8cc79460baf48f25589be566c26e5e8922e9f1eb5b758ba22010f2847ff7bbe"),
    ("Y", "r", 551, 675, -1, 597, "ffa8fc4ac2db9759b46e46cc9b1afd7c47270232c09008f00651402ef0157268"),
    ("W0", "V", 543, 683, -1, 677, "588719216c555a82620e794c7c303b16326fbf5ed4e38a77bda3b3131135280b"),
)


def require(claim, message):
    if not claim:
        raise ArithmeticError(message)


def check_pullbacks(backend, inputs):
    run = subprocess.run([backend.resolve(), "--pullbacks"], input=" ".join(map(str, inputs[:3])),
                         text=True, stdout=subprocess.PIPE, check=True)
    records = [tuple(map(int, line.split())) for line in run.stdout.splitlines()]
    require([i for i, _ in records] == list(range(436)), "missing pullback index")
    masks = [mask for _, mask in records]
    require(masks[0] == sum(1 << i for i in (0, 2, 6, 15, N)) and len(set(masks)) == 436,
            "incorrect sparse root or repeated minimal polynomial")
    weights = [mask.bit_count() for mask in masks[1:]]
    digest = hashlib.sha256(b"".join(mask.to_bytes(154, "little") for mask in masks)).hexdigest()
    require((min(weights), max(weights)) == (571, 661) and
            digest == "f3f7f80640e86b80af3d6de4af59cb40b149e5d80a3a3bc54252c7c4b419974e",
            "wrong pullback weight census")
    print("Only phase zero gives a pentanomial. The 435 later polynomials have 571 to 661 terms.")


def check(backend, show_minima=False, pullbacks=False):
    models = json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
    model, = [entry for entry in models if entry["q"] == 1024]
    bridge = json.loads((DATA / "degree-1229-height-two-gauss-bridge.json").read_text())
    norms = {entry["name"]: int(entry["power_basis_hex"], 16) for entry in bridge["elements"]}
    inputs = (int(model["modulus_hex"], 16), int(model["sparse_root_hex"]["seroussi"], 16),
              norms["W0"], norms["quartic"])
    if pullbacks:
        return check_pullbacks(backend, inputs)
    field, root, anchor, quartic = map(polynomial, inputs)
    complement = root.pow_mod(10 << 643, field) * quartic.xgcd(field)[1] % field
    elements = {"r": root, "W0": anchor, "V": quartic, "Y": complement}
    run = subprocess.run([backend.resolve()], input=" ".join(map(str, inputs)),
                         text=True, stdout=subprocess.PIPE, check=True)
    all_masks = set()
    sparse_weights = Counter()
    total_weight = total_square = 0
    lines = iter(run.stdout.splitlines())
    for i, (label, source, minimum, maximum, best_sign, best_j, fingerprint) in enumerate(FAMILIES):
        digest = hashlib.sha256()
        winners = []
        high = 0
        for sign in (1, -1):
            for j in range(N):
                family, direction, shift, mask = map(int, next(lines).split())
                require((family, direction, shift) == (i, sign, j), "incorrect orbit order")
                w = mask.bit_count()
                high = max(high, w)
                require(mask.bit_length() == N + 1 and mask & 1 and w % 2 == 1 and w >= minimum,
                        "incorrect weight or endpoints")
                require(mask not in all_masks, "coincident binary minimal polynomials")
                all_masks.add(mask)
                digest.update(mask.to_bytes(154, "little"))
                total_weight += w
                total_square += w * w
                if i < 3:
                    sparse_weights[w] += 1
                    if w <= 563 and label in ("V", "Y") and sign == -1:
                        require(j not in (644, 646), "low-weight orbit is in an exceptional inverse pair")
                if w == minimum:
                    winners.append((sign, j))
                    member = elements[label] * elements[source].pow_mod((sign << j) % GROUP, field) % field
                    require(polynomial(mask).compose_mod(member, field) == 0, "FLINT substitution")
                    if (label, source) == ("W0", "V"):
                        receipt = json.loads((DATA / "degree-1229-height-two-quartic-cofactor.json").read_text())
                        e = int(receipt["cofactor_exponent_to_anchor"])
                        require(gcd(1 + (sign << j) * e, COFACTOR) == 1 and
                                all(member.pow_mod(GROUP // p, field) != 1 for p in PRIMES),
                                "the minimum has a proper subgroup order")
                    if show_minima:
                        print(f"  polynomial mask {mask:#x}")
        require(winners == [(best_sign, best_j)] and high == maximum and digest.hexdigest() == fingerprint,
                "incorrect extrema or polynomial stream")
        print(f"{label} times signed conjugates of {source} has unique minimum "
              f"{minimum} at sign {best_sign:+d}, j={best_j}.")
    require(next(lines, None) is None and len(all_masks) == 8 * N, "incomplete orbit census")
    require(sum(count for w, count in sparse_weights.items() if w <= 561) == 13 and
            sum(count for w, count in sparse_weights.items() if w <= 563) == 15, "low-weight tail")
    count = sum(sparse_weights.values())
    mean = Fraction(sum(w * c for w, c in sparse_weights.items()), count)
    variance = Fraction(sum(w * w * c for w, c in sparse_weights.items()), count) - mean**2
    require(total_weight == 6054190 and total_square == 3730997984, "aggregate weights")
    print(f"Verified {len(all_masks)} distinct polynomials. The first {count} have mean "
          f"{float(mean):.4f} and population variance {float(variance):.4f}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--show-minima", action="store_true")
    parser.add_argument("--pullbacks", action="store_true", help="verify the 436 Seroussi pullback phases")
    args = parser.parse_args()
    check(args.backend, args.show_minima, args.pullbacks)
