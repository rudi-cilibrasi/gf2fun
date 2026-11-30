"""Check the j=457 product directly on Seroussi's degree-1229 root in the (6,246) model.

Use CPython 3.11 with NumPy, SymPy and python-flint 0.9.0. Build
check_1229_seroussi_quartic_orders.cpp and check_1229_height_two_norm_bank.cpp
with C++17, -O3 -fopenmp -lntl -lgmp for --quartic-backend and --norm-backend.
Use --factor to independently factor all ten remaining irreducibles.
"""

import argparse
import gzip
import json
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from check_1229_height_two_norm_pairs import model_parameters, require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_hermitian_descent import K, bits
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import BASE_LOGS, native_checks
from check_1229_seroussi_eleven_compact_pencils import native, packed as raw
from check_1229_seroussi_fifteen_compact_pencils import slope_factors
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import (
    Q,
    read_model,
    unpack,
    packed,
    binary_polynomial,
)
from check_1229_seroussi_quartic_compacts import circle_basis
from check_1229_seroussi_sextic_primary_rows import Sources
from check_1229_seroussi_sextic_quartics import circle
from check_1229_weight99_fractions import norm_map
from check_degree_1229 import COFACTOR as C, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of
from recover_1229_seroussi_quartic_logs import decode_archive


def check(args):
    src = Sources()
    model, ext, sc, _, _ = read_model()
    ring = ext.context()
    x = ring.gen()
    r = binary_polynomial(int(model["sparse_root_hex"]["seroussi"], 16), ring) % ext
    Y = r.pow_mod(1 << 457, ext)
    mask = 0x7D61A532
    P = unpack(mask, ring, sc)
    require(P.is_irreducible() and (Y % P).is_zero(), "wrong sparse root factor")
    small = Y.gcd(x.pow_mod(Q * Q, Y) + x)
    factors = small.factor()[1]
    require(
        sorted(packed(z) for z, e in factors) == [0x4AF, 0x4F9, 0x6D9]
        and all(e == 1 and z.degree() == 1 for z, e in factors),
        "incorrect linear and quadratic factors",
    )
    selected = P * small
    rest, rem = divmod(Y, selected)
    require(
        rem.is_zero() and (rest % P) != 0 and rest.gcd(small).is_one(),
        "wrong signed polynomial identity",
    )

    parameters = divmod(73319, Q)
    b, c = [src.embed[j] for j in parameters]
    _, _, A, H, _, V = circle_basis(K, src.embed)
    J = A + b * H + c * V
    pk = K([src.embed[bits(t)] for t in P])
    tail, r0 = divmod(J, pk)
    roots = tail.roots()
    require(
        r0.is_zero() and sum(e for z, e in roots) == tail.degree(),
        "incorrect split compact remainder",
    )
    bank = np.frombuffer(
        gzip.decompress(
            (DATA / "degree-1229-seroussi-all-quartic-masks.bin.gz").read_bytes()
        ),
        dtype="<u8",
    )
    logarithms = decode_archive(
        DATA / "degree-1229-seroussi-all-quartic-cofactor-logs.bin.gz",
        b"SCFA",
        len(bank),
    )
    f1, f2, col = slope_factors(src.field, src.real, src.restrict, src.scalar, bank)
    pts = circle(src.field, src.real, 1, bits(b), bits(c))
    ids = np.concatenate((f1[pts], f2[pts]))
    ids = ids[ids >= 0]
    columns, weights = np.unique(col[pts][col[pts] >= 0], return_counts=True)
    require(np.all(weights == 2), "incorrect source quartic multiplicity")
    base_logs = cofactor_exponents(BASE_LOGS)
    e0 = (
        sum(base_logs[j] for j in ids)
        - 2
        - Q * sum(e * base_logs[src.scalar[bits(z)]] for z, e in roots)
    )
    e = (e0 + 2 * sum(logarithms[j] for j in columns)) * pow(2 * Q, -1, C) % C
    linear = (
        sum(base_logs[src.scalar[src.real[bits(t[0])]]] for t, n in factors)
        * pow(2, -1, C)
        % C
    )
    M = (e + linear) % C

    (common,) = [a for a in read_data("frobenius-models.json") if a["q"] == Q]
    binary, w0 = binary_field()
    # All four polynomials give monic quartic coordinates when padded by powers of X.
    group = [P, *[t for t, n in factors]]
    header = [*model_parameters(common, (6, 246)), mask_of(w0), *PRIMES]
    with TemporaryDirectory() as tmp:
        t = Path(tmp)
        (t / "masks").write_bytes(
            raw([packed(z) << (10 * (4 - z.degree())) for z in group], 8)
        )
        native(
            args.quartic_backend,
            ["--targets", t / "masks", t / "coords", t / "flags"],
            header,
        )
        cc = (t / "coords").read_bytes()
    wx = w0.pow_mod(pow(2, -1, GROUP), binary)
    zs = [
        polynomial(int.from_bytes(cc[i * 160 : (i + 1) * 160], "little"))
        * wx.pow_mod((z.degree() - 4) % GROUP, binary)
        % binary
        for i, z in enumerate(group)
    ]
    kz = zs[0]
    for z in zs[1:]:
        kz = kz * z % binary
    native_checks(
        args.norm_backend,
        model,
        {mask: (mask_of(zs[0]), e), packed(selected): (mask_of(kz), M)},
    )
    old = read_data("seroussi-large-places.json")
    olp = read_data("seroussi-cubic-fibre-cofactor-log.json")
    literal = read_data("seroussi-sextic-pencils.json")["cubic"]
    bz = (
        polynomial(int(old["solved_coordinate"], 16))
        * polynomial(int(literal["target_coordinate"], 16))
        % binary
    )
    be = (int(old["solved_log"]) + int(olp["cubic"])) % C
    qz = bz * kz.pow_mod((-(1 << 186)) % GROUP, binary) % binary
    qe = (be - (M << 186)) % C
    rz = polynomial(int(common["sparse_root_hex"]["seroussi"], 16))
    dz = rz.pow_mod(10 << 457, binary) * kz.xgcd(binary)[1] % binary
    parent = rz.pow_mod(10 << 643, binary) * bz.xgcd(binary)[1] % binary
    require(
        dz.pow_mod(1 << 186, binary) == parent * qz % binary,
        "incorrect large-place comparison",
    )
    norm = norm_map(ring, ext)
    g = binary_polynomial(int(model["certified_generator_hex"], 16), ring) % ext
    require(
        norm(rest) == binary_polynomial(mask_of(dz), ring).compose_mod(g, ext),
        "incorrect original-field norm of the complete complement",
    )

    def record(z, n):
        require(
            z.pow_mod(KNOWN, binary) == w0.pow_mod(KNOWN * n, binary),
            "wrong signed cofactor component",
        )
        idx = gcd(n, C) * prod(p for p in PRIMES if z.pow_mod(GROUP // p, binary) == 1)
        return {"coordinate": hex(mask_of(z)), "log": str(n), "index": str(idx)}

    out = {
        "cubic": record(zs[0], e),
        "multiplier": record(kz, M),
        "quotient": record(qz, qe),
        "residual_coordinate": hex(mask_of(dz)),
        "residual_known_failures": [
            str(p) for p in PRIMES if dz.pow_mod(GROUP // p, binary) == 1
        ],
        "columns": len(columns),
        "scalar_terms": len(ids),
        "multiplicity": 1,
    }
    if args.factor:
        outprofile = sorted((p.degree(), v) for p, v in rest.factor()[1])
        require(
            outprofile == [(d, 1) for d in (6, 9, 27, 34, 39, 62, 100, 205, 253, 487)],
            "incorrect complete remaining profile",
        )
        print("Complete remaining factor degrees and multiplicities", outprofile)
    print(
        "Shift 457 indices: cubic, full degree-six product and aligned quotient",
        out["cubic"]["index"],
        out["multiplier"]["index"],
        out["quotient"]["index"],
        "with remaining primary failures",
        out["residual_known_failures"],
    )
    if args.output:
        args.output.write_text(json.dumps(out, separators=(",", ":")) + "\n")
    else:
        require(
            out == read_data("seroussi-shift457.json"), "incorrect shift-457 receipt"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("quartic-backend", "norm-backend"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--factor", action="store_true")
    parser.add_argument("--output", type=Path)
    check(parser.parse_args())
