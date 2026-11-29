"""Compare all degree-at-most-three rational images of the degree-1229 sparse roots.

Each binary Frobenius orbit is tested by resultant evaluation at places of
degrees five, six and seven. Exact comparisons follow any
matching 62-bit evaluations. Pass --references for the fixed-width binary
minimal polynomials emitted by check_1229_rational_references.cpp. Build that
program with c++ -O3 -std=c++17 -fopenmp and link with -lntl. Pass
--build-references EXECUTABLE --references OUTPUT to create and check the
canonical catalogue before running the comparison.
"""

import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from functools import cache
from itertools import combinations
from pathlib import Path

import numpy as np
from check_1229_power_transfers import write_input
from check_1229_rational_transfers import REFERENCE_COUNT, REFERENCE_DIGEST, mapped_root
from check_1229_sparse_frobenius import CONTROL, support_table
from check_1229_subgroup_traces import minimal_polynomial
from check_degree_1229 import N
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of

MODULI = {
    5: 0x25,
    6: 0x43,
    10: 0x409,
    12: 0x1053,
    15: 0x8003,
    18: 0x40027,
    7: 0x83,
    14: 0x402B,
    21: 0x200005,
}


class BinaryField:
    def __init__(self, bits, modulus=None):
        modulus = MODULI[bits] if modulus is None else modulus
        self.bits = bits
        self.order = (1 << bits) - 1
        self.exp = np.empty(self.order, dtype=np.int32)
        x = 1
        for i in range(self.order):
            self.exp[i] = x
            x <<= 1
            if x > self.order:
                x ^= modulus
        if x != 1 or len(np.unique(self.exp)) != self.order:
            raise ArithmeticError("invalid auxiliary primitive polynomial")
        self.log = np.full(self.order + 1, -1, dtype=np.int32)
        self.log[self.exp] = np.arange(self.order)

    def evaluate(self, mask, points):
        result = np.zeros_like(points)
        for j in range(mask.bit_length() - 1, -1, -1):
            val = self.exp[(self.log[result] + self.log[points]) % self.order]
            result = np.where((result == 0) | (points == 0), 0, val) ^ ((mask >> j) & 1)
        return result

    def orbit(self, j):
        js = [int(j)]
        for _ in range(1, self.bits):
            js.append(2 * js[-1] % self.order)
        base = min(js)
        return base, (-js.index(base)) % self.bits


def translated(mask):
    """The coefficient vector of f(X+1), using the substitution on each bit."""
    result = 0
    while mask:
        bit = mask & -mask
        exponent = bit.bit_length() - 1
        term = 1
        while exponent:
            power = exponent & -exponent
            term ^= term << power
            exponent ^= power
        result ^= term
        mask ^= bit
    return result


def maps_and_catalogue():
    maps = [
        (a, b)
        for a in range(1, 16)
        for b in range(1, 16)
        if (a | b) & 0xAAA and polynomial(a).gcd(polynomial(b)) == 1
    ]
    if len(maps) != 120:
        raise ArithmeticError("incomplete rational map list")
    taps = support_table()
    base = int(json.loads(CONTROL.read_text())["modulus_hex"], 16)
    explicit = int(
        json.loads((DATA / "degree-1229-explicit-primitive.json").read_text())[
            "minimal_polynomial_hex"
        ],
        16,
    )
    controls = [
        translated(1 + (1 << N) + sum(1 << int(t) for t in taps[:, i]))
        for i in range(2)
    ]
    if any(v.bit_count() <= 5 for v in controls):
        raise ArithmeticError("a planted translate is sparse")
    return maps, taps, [base, explicit, *controls]


class Evaluations:
    def __init__(self, field, ground, e, ys, taps, dense):
        self.field, self.ground = field, ground
        self.taps, self.dense = (
            taps,
            [[i for i in range(N + 1) if f >> i & 1] for f in dense],
        )
        self.columns = {}
        step = field.order // ground.order
        # Map the binary generator of the ground field into the larger field.
        embeddings = field.evaluate(MODULI[ground.bits], field.exp[::step])
        t = int(np.flatnonzero(embeddings == 0)[0])
        self.inverse_t = pow(t, -1, ground.order)
        self.target = np.full(field.order, -1, dtype=np.int32)
        for i, y in enumerate(ys):
            self.target[(t * y % ground.order) * step] = i
        exponents = np.arange(field.order, dtype=np.int32)
        test = exponents.copy()
        keep = np.ones(field.order, dtype=bool)
        for _ in range(1, e):
            test = (test << ground.bits) % field.order
            keep &= exponents < test
        self.exponents = exponents[keep]
        points = field.exp[self.exponents]
        self.values = [field.evaluate(mask, points) for mask in range(16)]

    def fibers(self, a, b):
        f = self.field
        u, v = self.values[a], self.values[b]
        target = self.target[(f.log[u] - f.log[v]) % f.order]
        good = np.flatnonzero((target >= 0) & (u != 0) & (v != 0))
        for index in good:
            j, shift = f.orbit(self.exponents[index])
            yield int(target[index]), j, pow(2, shift, self.ground.order)

    def column(self, exponent):
        if exponent in self.columns:
            return self.columns[exponent]
        f = self.field
        power = f.exp[(exponent * np.arange(N + 1, dtype=np.int64)) % f.order]
        a, b, c = self.taps
        sparse = 1 ^ power[N] ^ power[a] ^ power[b] ^ power[c]
        values = np.append(
            sparse, [np.bitwise_xor.reduce(power[t]) for t in self.dense]
        )
        if np.any(values == 0):
            raise ArithmeticError("a catalogue polynomial vanishes in the small field")
        # The norm sends the extension generator to ground_generator^(1/t).
        self.columns[exponent] = (
            (f.log[values] % self.ground.order) * self.inverse_t % self.ground.order
        ).astype(np.uint8)
        return self.columns[exponent]


def probes(fields, taps, dense):
    result = []
    for k, count in [(7, 4), (6, 4), (5, 2)]:
        base = fields[k]
        all_y = [
            i
            for i in range(base.order)
            if base.orbit(i) == (i, 0)
            and len({(i << j) % base.order for j in range(k)}) == k
        ]
        if len(all_y) < count:
            raise ArithmeticError("missing full-degree evaluation places")
        ys = all_y[:count]
        aux = [Evaluations(fields[e * k], base, e, ys, taps, dense) for e in (1, 2, 3)]
        result.append((base, ys, aux))
    return result


def image_keys(a, b, plans, size):
    d = max(a, b).bit_length() - 1
    keys = np.zeros(size, dtype=np.uint64)
    for base, ys, aux in plans:
        yvalues = base.exp[ys]
        leading = (a >> d) ^ ((b >> d) * yvalues)
        weights = [[(N * int(base.log[lc])) % base.order, 0, []] for lc in leading]
        for e, ev in enumerate(aux, start=1):
            for i, j, w in ev.fibers(a, b):
                weights[i][1] += e
                weights[i][2].append((ev.column(j), w))
        for initial, degree, factors in weights:
            if degree != d:
                raise ArithmeticError(
                    f"incomplete fiber for {a}/{b}, degree {degree} of {d}"
                )
            log_value = np.full(size, initial, dtype=np.uint16)
            for col, multiplier in factors:
                log_value += col.astype(np.uint16) * multiplier
            keys <<= base.bits
            keys |= base.exp[log_value % base.order].astype(np.uint64)
    return keys


def reference_keys(path, plans):
    if path.stat().st_size != REFERENCE_COUNT * 154:
        raise ValueError("invalid reference catalogue size")
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != REFERENCE_DIGEST:
            raise ValueError(
                "reference minimal polynomials differ from the certified catalogue"
            )
    rows = np.memmap(path, dtype=np.uint8, mode="r", shape=(REFERENCE_COUNT, 154))
    evaluation = np.zeros(154 * 8, dtype=np.uint64)
    for base, ys, _ in plans:
        for y in ys:
            evaluation <<= base.bits
            evaluation |= base.exp[y * np.arange(len(evaluation)) % base.order].astype(
                np.uint64
            )
    return evaluate_reference_bytes(rows, evaluation), rows


def evaluate_reference_bytes(rows, evaluation):
    result = np.zeros(len(rows), dtype=np.uint64)
    for i in range(154):
        table = np.zeros(256, dtype=np.uint64)
        for bit in range(8):
            span = 1 << bit
            table[span : 2 * span] = table[:span] ^ evaluation[8 * i + bit]
        result ^= table[rows[:, i]]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--references", type=Path)
    parser.add_argument(
        "--build-references",
        type=Path,
        help="build --references using this NTL executable and the checked input catalogues",
    )
    args = parser.parse_args()
    if args.build_references:
        if not args.references:
            parser.error("--build-references requires an output path in --references")
        with (
            tempfile.TemporaryFile(mode="w+") as source,
            args.references.open("wb") as target,
        ):
            write_input(source)
            source.seek(0)
            subprocess.run(
                [args.build_references.resolve()],
                stdin=source,
                stdout=target,
                check=True,
            )
    maps, taps, dense = maps_and_catalogue()
    ns = taps.shape[1]
    size = ns + len(dense)
    plans = probes({i: BinaryField(i) for i in MODULI}, taps, dense)
    boundary = len(maps) * size
    keys = np.empty(
        boundary + (REFERENCE_COUNT if args.references else 0), dtype=np.uint64
    )
    for j, (a, b) in enumerate(maps):
        keys[j * size : (j + 1) * size] = image_keys(a, b, plans, size)
    reference_rows = None
    if args.references:
        keys[boundary:], reference_rows = reference_keys(args.references, plans)
    ids = np.argsort(keys)
    ordered = keys[ids]
    repeated = np.flatnonzero(ordered[1:] == ordered[:-1])
    maps_index = {r: i for i, r in enumerate(maps)}

    def unpack(index):
        if index >= boundary:
            return 2, 1, ns + len(dense) + index - boundary
        j, i = divmod(index, size)
        return (*maps[j], i)

    def modulus(i):
        if i < ns:
            return 1 + (1 << N) + sum(1 << int(t) for t in taps[:, i])
        k = i - ns
        if k < len(dense):
            return dense[k]
        return int.from_bytes(reference_rows[k - len(dense)].tobytes(), "little")

    @cache
    def exact_minpoly(a, b, i):
        f = modulus(i)
        if (a, b) == (2, 1):
            return f
        return minimal_polynomial(mask_of(mapped_root(a, b, polynomial(f))), f)

    planted = set()
    for k in range(2):
        for j, (a, b) in enumerate(maps):
            other = maps_index[translated(a), translated(b)]
            planted.add(tuple(sorted((j * size + k, other * size + ns + 2 + k))))
    print(
        f"{len(repeated)} repeated adjacent fingerprints before the exact checks.",
        file=sys.stderr,
        flush=True,
    )
    raw = 0
    real = []
    checked = set()
    groups = (
        np.split(repeated, np.flatnonzero(np.diff(repeated) != 1) + 1)
        if len(repeated)
        else []
    )
    for group in groups:
        members = sorted(int(i) for i in ids[group[0] : group[-1] + 2])
        for i, j in combinations(members, 2):
            if i >= boundary:
                continue
            raw += 1
            pair = (i, j)
            if pair in planted:
                checked.add(pair)
                continue
            left, right = unpack(i), unpack(j)
            if exact_minpoly(*left) == exact_minpoly(*right):
                real.append((left, right))
    if planted != checked:
        raise ArithmeticError(
            f"failed to reproduce {len(planted - checked)} planted algebraic identities"
        )
    expected_reference_pairs = set()
    if args.references:
        for i, mask in enumerate((2, 3, 7, 11)):
            expected_reference_pairs.add(((mask, 1, ns), (2, 1, ns + len(dense) + i)))
    if set(real) != expected_reference_pairs:
        raise ArithmeticError(
            f"unexpected exact pairs outside the planted controls: {real}"
        )
    print(
        f"{len(maps)} maps, {ns} sparse source classes, {len(planted)} positive controls, "
        f"{raw} candidate pairs involving an image, {len(real)} further exact pairs."
    )
    for pair in real:
        print("exact", *pair)
    if args.references:
        print(
            f"Compared with {REFERENCE_COUNT} known-order entries, SHA-256 {REFERENCE_DIGEST}."
        )


if __name__ == "__main__":
    main()
