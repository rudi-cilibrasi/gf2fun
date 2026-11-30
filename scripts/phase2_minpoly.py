"""Compute and optionally certify a scalar Wiedemann recurrence using FLINT half-GCD."""
import argparse, gzip, struct, time
from pathlib import Path
from flint import fmpz, fmpz_mod_poly_ctx

from height_two_cofactor.prefix import ProperFactor, apply, checked_divmod, euclidean_step, half_gcd, is_unit, resume
from math import prod
PRIMES = (36871, 46703, 10543179280661916121033, 9536289355314392579996071515160583098298616686033085857)
COFACTOR = ((1 << 1229) - 1) // prod(PRIMES)
assert ((1 << 1229) - 1) % prod(PRIMES) == 0

def read_u960(buf, off):
    limbs = struct.unpack_from("<15Q", buf, off)
    val = 0
    for i in range(14, -1, -1):
        val = (val << 64) | limbs[i]
    return val

def write_u960(val):
    limbs = [(val >> (64 * i)) & ((1 << 64) - 1) for i in range(15)]
    return struct.pack("<15Q", *limbs)

def read_moments(raw, modulus=COFACTOR, width=120):
    if len(raw) < 8:
        raise ValueError("missing scalar sequence header")
    n, count = struct.unpack_from("<II", raw)
    if not n or count != 2*n or len(raw) != 8+width*count:
        raise ValueError("the sequence must supply exactly twice the matrix dimension in moments")
    seq = [int.from_bytes(raw[i:i+width], "little") for i in range(8, len(raw), width)]
    if any(v >= modulus for v in seq):
        raise ValueError("scalar moment outside the requested residue range")
    return n, seq

def half_gcd_minpoly(seq, C, certify_rank=False):
    """Recover the monic forward recurrence of a scalar sequence modulo C."""
    ctx = fmpz_mod_poly_ctx(fmpz(C))
    N = len(seq) // 2
    S = ctx([int(x) for x in seq])
    X2N = ctx.gen()**len(seq)
    identity = (ctx.one(), ctx.zero(), ctx.zero(), ctx.one())
    matrix = half_gcd(X2N, S, identity)
    a, b = apply(matrix, X2N, S)
    if b.degree() >= N:  # An odd-length input may leave a remainder of degree N.
        quotient, remainder = checked_divmod(a, b)
        a, b = b, remainder
        matrix = euclidean_step(matrix, quotient)
    u0, v0, u1, v1 = matrix
    # v1*S has degree below N modulo X^(2N), giving the reversed recurrence.
    L = v1.degree()
    # A nonzero nonunit can exhibit a proper factor of the modulus.
    v0_coeff = int(v1[0])
    if not is_unit(v0_coeff, C, "recurrence normalization"):
        raise ArithmeticError("recurrence normalization is zero modulo the whole modulus")
    inv0 = pow(v0_coeff, -1, C)
    # P(z) = sum_{j=0}^L p_j z^j where p_{L-j} = v1[j] * inv0 mod C, so p_L = 1!
    p = [(int(v1[L - j]) * inv0) % C for j in range(L + 1)]
    assert p[L] == 1
    if certify_rank:
        constant_unit = is_unit(p[0], C, "recurrence constant")
        if L != N or not constant_unit:
            raise ArithmeticError("the projected sequence does not certify an invertible square matrix")
        det = u0*v1-u1*v0
        if (det.degree() != 0 or not is_unit(det[0], C, "Pade determinant")
                or a != u0*X2N+v0*S or b != u1*X2N+v1*S
                or b.degree() >= N or v1*a-v0*b != det*X2N):
            raise ArithmeticError("the complete Pade recurrence or coprimality certificate failed")
        print(f"Verified the full length-{2*N} recurrence and its unit polynomial determinant.")
    return p

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--seq", type=Path, help="binary or gzip-compressed scalar moments from phase one")
    ap.add_argument("--out", type=Path, help="destination for the phase-three coefficients")
    ap.add_argument("--certify-rank", action="store_true", help="check a full-rank Krylov certificate for the selected modulus")
    ap.add_argument("--prime183", action="store_true", help="use the known 183-bit factor and 24-byte residues")
    args = ap.parse_args()
    modulus, width = (PRIMES[-1], 24) if args.prime183 else (COFACTOR, 120)

    if args.selftest:
        import random
        rng = random.Random(42)
        L_true = 300
        # monic poly of deg 300
        p_true = [rng.randrange(1, modulus) for _ in range(L_true)] + [1]
        seq = [rng.randrange(modulus) for _ in range(L_true)]
        for k in range(L_true, 2 * L_true):
            val = (-sum(p_true[j] * seq[k - L_true + j] for j in range(L_true))) % modulus
            seq.append(val)
        t0 = time.time()
        p_rec = half_gcd_minpoly(seq, modulus, args.certify_rank)
        print(f"Selftest L={L_true}: recovered deg={len(p_rec)-1} in {time.time()-t0:.3f}s, exact match={p_rec == p_true}")
        assert p_rec == p_true
        if args.certify_rank:
            # The two order-one sequences expose the same proper factor at
            # different operations: polynomial division and normalization.
            for sample, stage in [([1,3], "polynomial division"), ([3,1], "recurrence normalization")]:
                try:
                    half_gcd_minpoly(sample, 15, certify_rank=True)
                except ProperFactor as failure:
                    assert failure.factor == 3 and failure.stage == stage
                else:
                    raise AssertionError("a proper factor disappeared during Pade recovery")
            try:
                half_gcd_minpoly([1,1,1,1], 15, certify_rank=True)
            except ProperFactor:
                raise AssertionError("common rank deficiency does not give a proper factor")
            except ArithmeticError:
                pass
            else:
                raise AssertionError("a deficient common square was accepted")
            from tempfile import TemporaryDirectory
            from height_two_cofactor.prefix import prepare
            with TemporaryDirectory() as directory:
                source = Path(directory) / "moments.bin"
                path = source.with_suffix(".bin.pade-prefix")
                raw = struct.pack("<II", L_true, len(seq)) + b"".join(
                    v.to_bytes(width, "little") for v in seq)
                source.write_bytes(raw)
                prepare(source, path, L_true//2, modulus, width)
                prepare(source, path, L_true//2, modulus, width, check=True)
                prepare(source, path, 3*L_true//4, modulus, width, prior=path)
                assert resume(seq, raw, path, width, modulus) == p_true
                # A changed moment invalidates the saved prefix digest.
                changed = bytearray(raw)
                changed[8] ^= 1
                try:
                    resume(seq, changed, path, width, modulus)
                except ValueError:
                    pass
                else:
                    raise AssertionError("a different prefix was accepted")
        return

    if args.seq is None or args.out is None:
        ap.error("--seq and --out are required for a matrix computation")
    t0 = time.time()
    with (gzip.open(args.seq, "rb") if args.seq.suffix == ".gz" else args.seq.open("rb")) as stream:
        raw = stream.read()
    N, seq = read_moments(raw, modulus, width)
    seq_len = len(seq)
    print(f"Loaded sequence: N={N}, seq_len={seq_len}")
    print(f"Unpacked {len(seq)} {modulus.bit_length()}-bit integers in {time.time()-t0:.2f}s. Running FLINT Half-GCD...")
    t1 = time.time()
    checkpoint = args.seq.with_suffix(args.seq.suffix + ".pade-prefix")
    if args.certify_rank and checkpoint.exists():
        try:
            p = resume(seq, raw, checkpoint, width, modulus)
            print(f"Verified the full recurrence using {checkpoint}.")
        except ProperFactor:
            raise
        except (ArithmeticError, OSError, ValueError) as error:
            print(f"Could not use {checkpoint} ({error}). Recomputing from all moments.")
            p = half_gcd_minpoly(seq, modulus, True)
    else:
        p = half_gcd_minpoly(seq, modulus, args.certify_rank)
    L = len(p) - 1
    print(f"Half-GCD DONE in {time.time()-t1:.2f}s! Minimal polynomial degree L = {L} / {N}")

    # Verify recurrence on 20 random positions!
    import random
    for k in random.sample(range(seq_len - L), min(20, seq_len - L)):
        chk = sum(p[j] * seq[k + j] for j in range(L + 1)) % modulus
        assert chk == 0, f"Recurrence check failed at k={k}!"
    print(f"Verified the recurrence at {min(20, seq_len - L)} sampled shifts.")

    # Compute c[k] = (-p[0]^{-1} * p[k+1]) mod C for k = 0..L-1
    from math import gcd
    g = gcd(p[0], modulus)
    if g != 1:
        raise RuntimeError(f"WHOA!! p[0] SHARES A FACTOR WITH C: gcd = {g}!!")
    neg_inv_p0 = (-pow(p[0], -1, modulus)) % modulus
    with open(args.out, "wb") as out:
        out.write(struct.pack("<I", L))
        for k in range(L):
            ck = (neg_inv_p0 * p[k + 1]) % modulus
            out.write(ck.to_bytes(width, "little"))
    print(f"Saved Phase 3 coefficients (L={L}) to {args.out}")

if __name__ == "__main__":
    main()
