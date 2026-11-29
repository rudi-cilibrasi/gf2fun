"""Compute the scalar inverse functional from an arbitrary consecutive window."""

import argparse, hashlib, json, math, os, random, struct, subprocess, sys
from pathlib import Path
from flint import fmpz_mod_poly_ctx
from workspace import WORKSPACE, SCRIPTS

w = WORKSPACE / "cofactor"
sys.path.insert(0, str(SCRIPTS))
from check_degree_1229 import COFACTOR


def power_inverse_weights(inverse, modulus, offset):
    # inverse[i] = -P[i+1]/P[0]. Thus F = P/P[0] has constant one.
    ring = fmpz_mod_poly_ctx(modulus)
    F = ring([1] + [-v for v in inverse])
    L = offset + 1
    a = F.inverse_series_trunc(L)
    product = ring([1]) - a * F
    if product.truncate(L) or product.degree() >= L + len(inverse):
        raise ArithmeticError("invalid window inverse")
    s = product.right_shift(L)
    return [int(s[i]) for i in range(len(inverse))]


def selftest():
    p = 36871
    t = random.Random(1229)
    for N in (8, 73):
        cs = [t.randrange(1, p) for _ in range(N)] + [1]
        neg = -pow(cs[0], -1, p) % p
        inv = [neg * c % p for c in cs[1:]]
        base = [t.randrange(p) for _ in range(N)]
        m = base[:]
        for j in range(2 * N):
            m.append(-sum(x * y for x, y in zip(cs, m[j : j + N])) % p)
        target = sum(x * y for x, y in zip(inv, base)) % p
        for offset in (0, 1, 7, N, N + 1):
            weights = power_inverse_weights(inv, p, offset)
            assert (
                sum(x * y for x, y in zip(weights, m[offset : offset + N])) % p
                == target
            )
    print(
        "Shifted scalar inverse passed ten independent exact finite-sequence tests.",
        flush=True,
    )


if __name__ == "__main__":
    selftest()
    if len(sys.argv) == 1:
        sys.exit()
    n = 524800
    M = COFACTOR
    j0 = json.loads((w / "target-window.json").read_text())["start"]
    assert 0 <= j0 <= n
    width = 120
    raw = (w / "coefficients.bin").read_bytes()
    assert struct.unpack_from("<I", raw)[0] == n and len(raw) == 4 + n * width
    inverse = [
        int.from_bytes(raw[i : i + width], "little") for i in range(4, len(raw), width)
    ]
    assert all(c < M for c in inverse)
    raw = (w / "target-moments.bin").read_bytes()
    assert len(raw) == n * width
    s = power_inverse_weights(inverse, M, j0)
    numer = (
        sum(
            c * int.from_bytes(raw[i * width : (i + 1) * width], "little")
            for i, c in enumerate(s)
        )
        % M
    )
    e = numer * pow(2048, -1, M) % M
    field_backend = w.parent / "project"
    words = (w.parent / "direct.in").read_text().split()
    # Original direct.in contains binary modulus, constant inclusion, generator, prime and quartic.
    params = [words[0], words[1], str(M), str(e), *words[-5:]]
    subprocess.run([field_backend], input=" ".join(params), text=True, check=True)
    receipt = {
        "start": j0,
        "count": n,
        "modulus": str(M),
        "cofactor_exponent_to_anchor": str(e),
        "numerator": str(numer),
        "gcd": str(math.gcd(e, M)),
        "window_sha256": hashlib.sha256(raw).hexdigest(),
    }
    tmp = w / "early-quartic.tmp"
    tmp.write_text(json.dumps(receipt, indent=2) + "\n")
    os.replace(tmp, w / "early-quartic.json")
    print(receipt, flush=True)
