"""Test every conjugate of six degree-1229 sparse roots against three signed norms.

Requires CuPy, python-flint, and the public quaternary anchor-bridge archive.
"""
import argparse
import gzip
import json
from pathlib import Path
from random import Random

from check_1229_quaternary_anchor_bridge import ARCHIVE, CERTIFICATE, HEADER, M, check_archive, check_fields
from check_degree_1229 import N, PRIMES
from check_low_tap_frobenius import cuda_packages


SOURCE = Path(__file__).with_name("quaternary_sparse_triples.cu")
PARTITION, _, FILTER_PRIME = PRIMES[:3]
LOW = (1 << 64) - 1


def inputs():
    cert = json.loads(CERTIFICATE.read_text())
    check_fields(cert)
    check_archive(cert, None, 1)
    raw = gzip.decompress(ARCHIVE.read_bytes())
    _, count, key_width, log_width = HEADER.unpack_from(raw)
    width = key_width + log_width
    exponents = []
    for i in range(count):
        pos = HEADER.size + i*width + key_width
        exponent = int.from_bytes(raw[pos:pos+log_width], "little")
        exponents.append(exponent * cert["log_w_g"] % M)
    roots = [r["log_w"] for r in cert["sparse"]]
    if len(roots) != 6 or count != 245974 or exponents[0] != 1:
        raise ArithmeticError("unexpected bridge inputs")
    return exponents, roots


def search(exponents, roots, shifts):
    cp, np = cuda_packages()
    q, p = PARTITION, FILTER_PRIME
    signed = [v for e in exponents for v in (e % M, -e % M)]
    targets = [(i,j,sign,(e << j)*sign % M) for i,e in enumerate(roots)
               for j in shifts for sign in (1,-1)]
    singleton_residues = set(signed)
    target_residues = {t for _,_,_,t in targets}
    if len(target_residues) != len(targets) or len(singleton_residues) != len(signed):
        raise ArithmeticError("repeated target or signed norm")
    if {t % (q*p) for t in singleton_residues} & {t % (q*p) for t in target_residues}:
        raise ArithmeticError("a target is already a signed singleton")
    labels = sorted(range(len(signed)), key=lambda tag: signed[tag] % q)
    counts = np.bincount([signed[t] % q for t in labels], minlength=q)
    offsets = np.zeros(q+1, np.uint32)
    offsets[1:] = np.cumsum(counts)
    peak = int(max(counts))
    width = peak.bit_length()
    if (len(targets) << width) >= 1 << 32 or p >> 80 or q >= 1 << 16:
        raise ArithmeticError("packed search parameters exceed their widths")

    def pack(values, tags):
        data = np.empty(len(values), dtype=[("low","<u8"),("high_and_residue","<u4"),("label","<u4")])
        data["low"] = [(x % p) & LOW for x in values]
        data["high_and_residue"] = [((x % q) << 16) + ((x % p) >> 64) for x in values]
        data["label"] = tags
        return cp.asarray(data.view(np.uint8))

    norm_array = pack([signed[t] for t in labels], labels)
    target_array = pack([t for _,_,_,t in targets], range(len(targets)))
    starts = cp.asarray(offsets)
    slots = 1 << (2 * peak * len(targets)).bit_length()
    batch_size, capacity = 16, 50000
    tables = cp.empty((batch_size, slots), cp.uint64)
    tested = cp.empty(batch_size, cp.uint64)
    length = cp.empty(1, cp.uint32)
    output = cp.empty((capacity,4), cp.uint32)
    module = cp.RawModule(code=SOURCE.read_text(), options=("-std=c++14",))
    index_queries = module.get_function("index_queries")
    compare_pairs = module.get_function("compare_pairs")
    full_matches, filter_matches = set(), set()
    total = fixed = 0
    for base in range(0,(q+1)//2,batch_size):
        size = min(batch_size, (q+1)//2-base)
        tables[:size].fill(0)
        length.fill(0)
        tested[:size].fill(0)
        u = np.uint32
        index_queries(((len(targets)+127)//128,size),(128,),(
            norm_array,target_array,starts,u(len(targets)),u(q),u(base),u(width),
            u(slots-1),np.uint64(p & LOW),u(p>>64),tables))
        compare_pairs(((len(labels)+127)//128,size),(128,),(
            norm_array,starts,u(len(labels)),u(q),u(base),u(slots-1),np.uint64(p & LOW),
            u(p>>64),tables,tested,length,output,u(capacity)))
        pending = int(length.get()[0])
        if pending > capacity:
            raise ArithmeticError("candidate buffer overflow")
        values = tested[:size].get()
        total += int(values.sum())
        if base == 0:
            fixed = int(values[0])
        for raw in output[:pending].get():
            bucket, record, lhs, rhs = map(int, raw)
            i, shift, sign, t = targets[record >> width]
            start = int(offsets[(bucket-t) % q])
            third = labels[start + (record & ((1 << width)-1))] ^ 1
            delta = signed[lhs] + signed[rhs] + signed[third] - t
            tags = (lhs,rhs,third) if sign == 1 else (lhs^1,rhs^1,third^1)
            hit = (i,shift,tuple(sorted(tags)))
            if delta % (q*p) == 0:
                filter_matches.add(hit)
            if delta % M == 0:
                full_matches.add(hit)
    if 2*total-fixed != 2*len(exponents)**2:
        raise ArithmeticError("incomplete pair search")
    return total, fixed, full_matches, filter_matches


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control-only", action="store_true")
    args = parser.parse_args()
    rng = Random(12345)
    e = [rng.randrange(M) for _ in range(180)]
    test = [e[2]-e[3]+e[4], -2*e[5]+e[6], 3*e[8]]
    expected = {(0,0,(4,7,8)), (1,0,(11,11,12)), (2,0,(16,16,16))}
    if search(e,test,[0])[2:] != (expected, expected):
        raise ArithmeticError("a planted signed triple failed")
    if args.control_only:
        print("Verified the three planted signed triples, including repeated factors.")
        return
    e, roots = inputs()
    total, fixed, full, partial = search(e,roots,range(N))
    if (total, fixed) != (60504847958,3278564) or full or partial:
        raise ArithmeticError(f"unexpected projected triple census: {total} {fixed} {full} {partial}")
    print(f"Verified all {2*N*len(roots):,} signed target rotations against three factors from "
          f"{len(e):,} norms. No match modulo {PARTITION*FILTER_PRIME} or modulo {M}.")


if __name__ == "__main__":
    main()
