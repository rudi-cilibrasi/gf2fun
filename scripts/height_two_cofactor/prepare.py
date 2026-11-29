"""Reconstruct the height-two cofactor operator, field inputs and target in WORKSPACE."""

import argparse
from collections import Counter
import gzip
import hashlib
from io import BytesIO
import json
from pathlib import Path
import sys
import tempfile

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_1229_height_two import (
    CERTIFICATE,
    binary_polynomial,
    bits,
    quadratic_constants,
    scalar,
)
from check_1229_height_two_translated_circles import Q, model, require, scalar_table
from check_factor_base import DATA

EXPECTED = {
    "model.npz": "512f40f1e65ec44c9094821cd35f0ae5ef4a5ddf17bbe2ed894e06f75c68b910",
    "direct.in": "3ab475ac7b8f0ff41de8a2a97b8763bbbd239166ca37148c56432981a8c05b8a",
    "cofactor/target.json": "58b9f894161c1c9bb1a757ece531f5556deb6234f98836d9e0f169cc91e7ff31",
    "logs36871.bin": "439c6ed46e1e928eed6b356ea9644eb705fa0b98c1591e39b7d4f63b90ad1160",
}


def install(workspace, name, raw):
    require(
        hashlib.sha256(raw).hexdigest() == EXPECTED[name],
        f"wrong reconstructed {name} digest",
    )
    destination = workspace / name
    destination.parent.mkdir(exist_ok=True, parents=True)
    if destination.exists():
        require(destination.read_bytes() == raw, f"existing {destination} differs")
    else:
        with tempfile.NamedTemporaryFile(
            dir=destination.parent, delete=False
        ) as stream:
            stream.write(raw)
            temporary = Path(stream.name)
        temporary.replace(destination)
    print(f"{EXPECTED[name]}  {name}")


def make_model():
    labels, index, children, pull, source, compact = model()
    size = len(labels)
    scalars, mul, _, _, _ = scalar_table()
    parity = np.array([int(i).bit_count() % 2 for i in scalars], dtype="<i4")
    dual = np.zeros((Q, Q), dtype="<i4")
    for i in range(10):
        dual |= parity[mul[:, 1 << i, None] & scalars[None, :]] << i
    rng = np.random.default_rng(660643)
    selected = rng.permutation(len(source))[: size - len(pull) - 1]
    diagonal = rng.integers(1, 36871, size, dtype=np.int32)
    data = dict(
        labels=labels,
        ix=index,
        source=source,
        compact=compact,
        selected=selected,
        dual=dual,
        pull=pull,
        children=children,
        poles=children[-1],
        diag=diagonal,
    )
    for key in data:
        data[key] = data[key].astype(
            "<i8" if key in {"selected", "pull"} else "<i4", copy=False
        )
    buffer = BytesIO()
    np.savez(buffer, **data)
    return index, buffer.getvalue()


def target_terms(archive, row, index):
    field, ring = quadratic_constants()
    theta = scalar(archive["constant_generator_in_quadratic_extension"], field)
    embed = [binary_polynomial(i, ring)(theta) for i in range(Q)]
    restrict = {bits(v): i for i, v in enumerate(embed)}

    def orbit(z):
        i = index[Q * restrict[bits(z + z**Q)] + restrict[bits(z ** (Q + 1))]]
        require(i >= 0, "invalid conjugate orbit")
        return int(i)

    a = embed[row["a"]]
    b, c = scalar(row["b"], field) / a, embed[row["c"]] / a
    unit = field.gen() ** (Q - 1)
    require(
        unit ** (Q + 1) == 1 and all(unit ** ((Q + 1) // p) != 1 for p in [5, 41]),
        "wrong generator",
    )
    radius = (b ** (Q + 1) + c) ** (Q // 2)
    require(radius != 0, "singular source")
    coeff = Counter()
    for _ in range(Q + 1):
        coeff[orbit(b**Q + radius)] += 2
        radius *= unit
    t = ring.gen()
    h = t * t + t + embed[246]
    compact = (t + b) * embed[6] + (b**Q * t + c) * h
    place = ring([embed[i] for i in row["p"]])
    common = compact.gcd(place)
    require(
        common.degree() == 2 and common * ring([x**Q for x in common]) == place,
        "invalid quartic",
    )
    residual = (compact // common).monic()
    require(residual.degree() == 1, "invalid residual")
    for z, m in h.roots():
        coeff[orbit(z)] += 2 * Q * m
    for z, m in residual.roots():
        coeff[orbit(z)] -= 2 * Q * m
    return sorted((i, e) for i, e in coeff.items() if e)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path)
    root = parser.parse_args().workspace.resolve()
    index, raw = make_model()
    install(root, "model.npz", raw)
    with gzip.open(CERTIFICATE, "rt") as stream:
        archive = json.load(stream)
    (field,) = [m for m in archive["models"] if (m["u"], m["v"]) == (6, 246)]
    with (DATA / "degree-1229-height-two-sparse-pencils.json").open() as stream:
        (row,) = [
            r
            for r in json.load(stream)
            if (r["u"], r["v"], r["root"], r["j"]) == (6, 246, "seroussi", 643)
        ]
    field_words = [
        int(field[k], 16)
        for k in (
            "binary_modulus_hex",
            "constant_generator_hex",
            "certified_generator_hex",
        )
    ]
    direct = (
        " ".join(map(str, [*field_words, 36871]))
        + "\n"
        + " ".join(map(str, [len(row["p"]), *row["p"]]))
        + "\n"
    )
    install(root, "direct.in", direct.encode("ascii"))
    with gzip.open(DATA / "degree-1229-height-two-radon-36871.bin.gz", "rb") as stream:
        logs = np.frombuffer(stream.read(), dtype="<u2").astype("<i4")
    install(root, "logs36871.bin", logs.tobytes())
    terms = target_terms(archive, row, index)
    require(
        sum(e * int(logs[i]) for i, e in terms) * pow(2 * Q, -1, 36871) % 36871
        == 27433,
        "Seroussi target failed first-prime calibration",
    )
    raw = (json.dumps(terms, separators=(",", ":")) + "\n").encode("ascii")
    install(root, "cofactor/target.json", raw)


if __name__ == "__main__":
    main()
