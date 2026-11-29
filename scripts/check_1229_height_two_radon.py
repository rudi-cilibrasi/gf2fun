"""Verify the 36,871 component of the height-two linear norms in model (6,246).

--backend also verifies the two original-field powers using NTL. --rank
rebuilds the scalar sequence on CUDA and certifies its minimal polynomial
with that backend. --moments reads an existing little-endian uint32 stream.
"""
import argparse
import gzip
import hashlib
import json
import subprocess
from pathlib import Path

import numpy as np

from check_1229_height_two import CERTIFICATE, binary_polynomial, bits, quadratic_constants, scalar
from check_1229_height_two_translated_circles import Q, model, require, scalar_table
from check_factor_base import DATA

P = 36871
STEM = DATA / "degree-1229-height-two-radon-36871"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def all_rows(labels, children, pull, source, compact, logs, mul):
    # The appended infinity label contributes the zero additive logarithm.
    values = np.append(logs.astype(np.int64), 0)
    poles = values[children[-1]].sum()
    difference = values[pull] + Q*(poles-values[children[pull]].sum(axis=1))
    require(np.all(difference % P == 0), "a pullback fails")
    trace, norm = labels//Q, labels%Q
    weights = values[:-1] * (1+(trace != 0))
    boundaries = np.searchsorted(source, np.arange(Q+1)*Q)
    for b in range(Q):
        # Each bin has at most 1025 weighted points, so all integer
        # additions in numpy's float64 bincount are exact (sum < 2^26).
        bins = np.bincount(norm ^ mul[b,trace], weights=weights, minlength=Q).astype(np.int64)
        subset = slice(boundaries[b], boundaries[b+1])
        difference = bins[source[subset] % Q] + Q*(poles-values[compact[subset]].sum(axis=1))
        require(np.all(difference % P == 0), f"a split circle fails at b={b}")
    print(f"Verified {len(pull):,} pullbacks and all {len(source):,} real split circles.")


def quartic_row(archive, index, logs, receipt):
    field, ring = quadratic_constants()
    theta = scalar(archive["constant_generator_in_quadratic_extension"], field)
    embed = [binary_polynomial(i,ring)(theta) for i in range(Q)]
    restrict = {bits(a): i for i,a in enumerate(embed)}
    require(len(restrict) == Q and theta**10+theta**3+1 == 0, "invalid constant embedding")

    def log(z):
        trace = restrict[bits(z+z**Q)]
        norm = restrict[bits(z**(Q+1))]
        i = index[Q*trace+norm]
        require(i >= 0, "invalid scalar orbit")
        return int(logs[i])

    archive_rows = json.loads((DATA / "degree-1229-height-two-sparse-pencils.json").read_text())
    row, = [r for r in archive_rows if (r["u"],r["v"],r["root"],r["j"]) == (6,246,"seroussi",643)]
    require(row["p"] == receipt["coefficients_low_to_high"], "different Seroussi quartic")
    a = embed[row["a"]]
    b, c = scalar(row["b"],field)/a, embed[row["c"]]/a
    radius = (b**(Q+1)+c)**(Q//2)
    unit = field.gen()**(Q-1)
    require(radius != 0 and unit**(Q+1) == 1 and
            all(unit**((Q+1)//p) != 1 for p in (5,41)), "degenerate source orbit")
    source_sum = 0
    for _ in range(Q+1):
        source_sum += log(b**Q+radius)
        radius *= unit
    t = ring.gen()
    h = t*t+t+embed[246]
    compact = (t+b)*embed[6]+(b**Q*t+c)*h
    place = ring([embed[i] for i in row["p"]])
    common = compact.gcd(place)
    conjugate = ring([a**Q for a in common])
    residual = (compact // common).monic()
    require(common*conjugate == place and common.degree() == 2 and residual.degree() == 1,
            "the compact numerator misses the quartic")
    hr, ur = h.roots(), residual.roots()
    require(sum(m for _,m in hr) == 2 and sum(m for _,m in ur) == 1, "unsplit poles or residual")
    poles = sum(m*log(z) for z,m in hr)
    twice_residual = 2*sum(m*log(z) for z,m in ur)
    result = (2*source_sum+2*Q*poles-Q*twice_residual)*pow(2*Q,-1,P) % P
    observed = [source_sum%P,poles%P,twice_residual%P,result]
    expected = [receipt[k] for k in ("source_sum","pole_sum","residual_twice","norm_to_anchor")]
    require(observed == expected, "incorrect quartic log or input sums")
    print(f"Seroussi j=643 gives quartic norm log {result:,} modulo {P:,} to W_0.")
    return row


def field_check(backend, archive, row, receipt):
    field, = [m for m in archive["models"] if (m["u"],m["v"]) == (6,246)]
    words = [int(field[key],16) for key in ("binary_modulus_hex","constant_generator_hex","certified_generator_hex")]
    anchor = receipt["anchor_to_original_generator"]
    norm = receipt["norm_to_original_generator"]
    require(norm*pow(anchor,-1,P) % P == receipt["norm_to_anchor"], "inconsistent original-field logs")
    payload = " ".join(map(str, [*words, *row["p"], anchor, norm]))
    subprocess.run([backend,"field"], input=payload, text=True, check=True)


def rank_moments(index, children, pull, source, compact, mul, count):
    from check_low_tap_frobenius import cuda_packages
    cp,_ = cuda_packages()
    size = len(children)-1
    kernel = cp.RawModule(code=Path(__file__).with_name("height_two_radon_prime.cu").read_text())
    first, transpose, second, lines, rows, dot, finish = [
        kernel.get_function(s) for s in ("first","transpose","second","lines","sparse","dotp","finishdot")]
    rng = np.random.default_rng(660643)
    selected = rng.permutation(len(source))[:size-len(pull)-1]
    diagonal = rng.integers(1,P,size,dtype=np.int32)
    # M_b is multiplication by b on the ten coordinate bits. The
    # spectral line associated to n+b*s=d uses (M_b^T lambda,lambda).
    parity = np.array([x.bit_count()%2 for x in range(Q)], dtype=np.int32)
    dual = np.zeros((Q,Q), dtype=np.int32)
    lambdas = np.arange(Q)
    for i in range(10):
        dual |= parity[mul[:,1<<i,None] & lambdas[None,:]] << i
    ix, du, sources, pairs, parents, roots, scale = [
        cp.asarray(a, dtype=cp.int32) for a in
        (index,dual,source[selected],children.ravel(),pull,compact[selected].ravel(),diagonal)]
    lo,hi = map(np.int32,children[-1])
    u = cp.asarray(np.random.default_rng(137).integers(0,P,size,dtype=np.int32))
    old = cp.zeros(size+1, dtype=cp.int32)
    old[size-1] = diagonal[-1]
    new = cp.zeros_like(old)
    a,b,c = [cp.empty(Q*Q, dtype=cp.int32) for _ in range(3)]
    sums = cp.empty(256, dtype=cp.int32)
    sequence = cp.empty(count, dtype=cp.int32)
    for j in range(count):
        dot((256,), (256,), (np.int32(size),old,u,sums))
        finish((1,), (256,), (sums,sequence,np.int32(j)))
        first((Q,), (Q,), (ix,old,a))
        transpose((32,32), (32,8), (a,b))
        second((Q,), (Q,), (b,))
        lines((Q,), (Q,), (b,du,c))
        rows(((size+511)//512,), (512,), (np.int32(size),np.int32(len(pull)),old,new,c,sources,
                                            pairs,parents,roots,scale,lo,hi))
        old,new = new,old
    return sequence.get().astype("<u4").tobytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, help="compiled check_1229_height_two_radon.cpp")
    rank = parser.add_mutually_exclusive_group()
    rank.add_argument("--rank", action="store_true", help="regenerate the complete CUDA rank certificate")
    rank.add_argument("--moments", type=Path, help="verify the recurrence of a previously generated stream")
    rank.add_argument("--rank-prefix", action="store_true", help="regenerate the first 128 CUDA moments")
    args = parser.parse_args()
    if (args.rank or args.moments) and not args.backend:
        parser.error("--rank and --moments require --backend")
    receipt = json.loads(STEM.with_suffix(".json").read_text())
    raw = gzip.decompress(STEM.with_suffix(".bin.gz").read_bytes())
    require(digest(raw) == receipt["logs_le16_sha256"], "bad log digest")
    logs = np.frombuffer(raw, dtype="<u2")
    labels,index,children,pull,source,compact = model()
    require(len(logs) == len(labels) == receipt["dimension"] and np.all(logs < P)
            and logs[0] == 1 and receipt["modulus"] == P, "bad normalized vector")
    _,mul,_,_,_ = scalar_table()
    all_rows(labels,children,pull,source,compact,logs,mul)
    with gzip.open(CERTIFICATE, "rt") as stream:
        archive = json.load(stream)
    row = quartic_row(archive,index,logs,receipt["quartic"])
    if args.backend:
        field_check(args.backend.resolve(),archive,row,receipt["quartic"])
    if args.rank_prefix:
        prefix = rank_moments(index,children,pull,source,compact,mul,128)
        require(digest(prefix) == receipt["first_128_moments_le32_sha256"], "incorrect 128-moment prefix")
        print("Reconstructed the first 128 rank moments from the square operator.")
    if args.rank or args.moments:
        raw = args.moments.read_bytes() if args.moments else rank_moments(
            index,children,pull,source,compact,mul,2*len(labels))
        require(len(raw) == 8*len(labels) and digest(raw) == receipt["moments_le32_sha256"],
                "incorrect moment stream")
        polynomial = subprocess.run([args.backend.resolve(),"rank"],input=raw,
                                    stdout=subprocess.PIPE,check=True).stdout
        require(digest(polynomial) == receipt["recurrence_le32_sha256"], "incorrect recurrence digest")
        print("Verified the full degree-524,800 scalar recurrence and its nonzero constant 16,553.")


if __name__ == "__main__":
    main()
