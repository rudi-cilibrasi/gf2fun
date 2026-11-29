"""Check Frobenius maps through degree five on Artin--Schreier lifts of sparse roots.

Build with c++ -O3 -march=native -fopenmp -std=c++17 -shared -fPIC scripts/check_1229_artin_schreier_relations.cpp -lntl -o /tmp/aslift.so.
Run with uv run --no-project --with numpy --with python-flint==0.9.0 python scripts/check_1229_artin_schreier_relations.py /tmp/aslift.so.
"""

import argparse
import ctypes
import hashlib
import json
from collections import Counter
from pathlib import Path

import numpy as np

from check_1229_sparse_frobenius import CONTROL, DEGREE, SplitFibers, polynomial, support_table
from check_1229_subgroup_traces import minimal_polynomial
from check_degree_1229 import check_known_order
from check_factor_base import modulus

ROW_BYTES = 160


class DenseFibers(SplitFibers):
    def __init__(self, rows, control, bits, modulus, backend):
        super().__init__(None, control, bits, modulus)
        self.rows = rows
        self.backend = backend

    def evaluations(self, point, indices=None):
        # Evaluate f(point) by looking up the contribution of each packed byte.
        nbytes = (DEGREE+8)//8
        powers = self.powers[int(self.logs[point])*np.arange(nbytes*8) % self.order]
        table = np.zeros((nbytes, 256), dtype=np.uint16)
        for j in range(8):
            width = 1 << j
            table[:,width:2*width] = table[:,:width] ^ powers[j::8,None]
        n = len(self.rows)
        chosen = None
        control = indices is None or indices[-1] == n
        if indices is not None:
            chosen = np.ascontiguousarray(indices[:len(indices)-control], dtype=np.int64)
            n = len(chosen)
        values = np.empty(n+control, dtype=np.uint16)
        self.backend.evaluate_lifts(self.rows.ctypes.data, None if chosen is None else chosen.ctypes.data,
                                    n, table.ctypes.data, values.ctypes.data)
        if control:
            values[-1] = np.bitwise_xor.reduce(powers[self.control_terms])
        if np.any(values == 0):
            raise ArithmeticError("a lift has a root in an auxiliary field")
        return self.logs[values]


def positive_control(backend):
    # If g is the certified q=1024 generator, then Tr(g)=0. Lift the dense
    # minimal polynomial of g^2+g through the same field algorithm as the sparse rows.
    model = int(json.loads(CONTROL.read_text())["modulus_hex"], 16)
    if model >> (DEGREE-1) & 1:
        raise ArithmeticError("the positive control has nonzero trace")
    parent = minimal_polynomial(6, model)
    source = np.frombuffer(parent.to_bytes(ROW_BYTES, "little"), dtype=np.uint8)
    lifted = np.empty(ROW_BYTES, dtype=np.uint8)
    if backend.lift_control(source.ctypes.data, lifted.ctypes.data) or int.from_bytes(lifted, "little") != model:
        raise ArithmeticError("the dense positive control failed the canonical lift")
    return model


def three_term_quotients(taps, rows):
    """Classify reduced height-614 quotients with three coefficient terms in total."""
    m = DEGREE//2
    supports = {tuple(map(int, t)) for t in taps}
    supports |= {tuple(DEGREE-i for i in reversed(t)) for t in supports}
    # The denominator is monic of degree m. The coprimality of U,V forces
    # a constant term whenever either polynomial is a positive monomial.
    pairs = [((0,), (a,m)) for a in range(m)]
    pairs += [((a,), (0,m)) for a in range(1,m+1)]
    pairs += [((0,a), (m,)) for a in range(1,m+1)]
    hits = set()
    for u,v in pairs:
        u2 = sum(1 << (2*i) for i in u)
        v2 = sum(1 << (2*i) for i in v)
        uv = 0
        for i in u:
            for j in v:
                uv ^= 1 << (i+j)
        for c in (0,1):
            f = u2 ^ uv ^ (v2 << 1) ^ (c*v2)
            if f.bit_length() != DEGREE+1 or f.bit_count() != 5 or not f & 1:
                continue
            support = tuple(i for i in range(1,DEGREE) if f >> i & 1)
            if support in supports and int(DEGREE-1 in support) == c:
                hits.add((support,u,v,c))
    expected = {((a,2*a+1,m), (0,), (a,m), 0) for a in (17,59,95)}
    expected |= {(tuple(sorted((2*a,m,m+a))), (0,a), (m,), 0) for a in (79,501,589)}
    if hits != expected:
        raise ArithmeticError(f"unexpected three-term quotients: {hits ^ expected}")

    for support, _, _, _ in hits:
        check_known_order(modulus(DEGREE, support))

    byte_weights = np.array([i.bit_count() for i in range(256)], dtype=np.uint8)
    weights = byte_weights[rows].sum(axis=1)
    index, = np.flatnonzero(weights == weights.min())
    if weights[index] != 37 or index % 2 or tuple(taps[index//2]) != (17,35,m):
        raise ArithmeticError("unexpected lightest canonical Artin--Schreier lift")
    # The first family gives g(W)=1+W*((W²+W)^a+(W²+W)^m).
    x = polynomial(2)
    y = x*x+x
    g = 1+x*(y**17+y**m)
    if g != polynomial(int.from_bytes(rows[index], "little")):
        raise ArithmeticError("the 37-term explicit polynomial differs")
    print("Six oriented pentanomials have a three-term quotient at optimal height 614.")
    print("The unique lightest canonical lift has 37 terms, at the sparse taps (17,35,614).")


def scan(rows, control, backend):
    first = DenseFibers(rows, control, 12, 0x1053, backend)
    second = DenseFibers(rows, control, 16, 0x1100b, backend)
    counts = Counter()
    survivors = []
    for a in range(1, 64):
        for b in range(1, 64):
            if (a,b) == (2,1) or not (a|b) & 0b101010 or polynomial(a).gcd(polynomial(b)) != 1:
                continue
            counts[max(a,b).bit_length()-1] += 1
            indices = first.survivors(a,b)
            if len(indices):
                for i in second.survivors(a,b,indices):
                    survivors.append((a,b,int(i)))
    if counts != {1:5, 2:18, 3:96, 4:360, 5:1536} or survivors != [(37,10,len(rows))]:
        raise ArithmeticError(f"unexpected maps or surviving pairs: {counts}, {survivors}")
    x, f = polynomial(2), polynomial(control)
    if x.pow_mod(1 << 1219, f)*polynomial(10) % f != polynomial(37):
        raise ArithmeticError("surviving control failed its Frobenius identity")
    print(f"Checked {sum(counts.values())} maps on {len(rows)} canonical lifts. The only survivor was the verified dense control.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--cache", type=Path, help="read or create the packed canonical minimal polynomial table")
    args = parser.parse_args()
    backend = ctypes.CDLL(str(args.backend.resolve()))
    ptr, integer = ctypes.c_void_p, ctypes.c_int
    backend.lift_pentanomials.argtypes = [ptr,integer,ptr]
    backend.lift_control.argtypes = [ptr,ptr]
    backend.verify_lifts.argtypes = [ptr,integer,ptr]
    backend.evaluate_lifts.argtypes = [ptr,ptr,integer,ptr,ptr]
    backend.evaluate_lifts.restype = None
    taps = np.ascontiguousarray(support_table().T, dtype=np.int32)
    control = positive_control(backend)
    shape = (2*len(taps), ROW_BYTES)
    if args.cache and args.cache.exists():
        if args.cache.stat().st_size != shape[0]*shape[1]:
            raise ValueError("wrong length of cached minimal polynomial table")
        rows = np.memmap(args.cache, mode="r", shape=shape, dtype=np.uint8)
    else:
        rows = np.empty(shape, dtype=np.uint8)
        if backend.lift_pentanomials(taps.ctypes.data, len(taps), rows.ctypes.data):
            raise ArithmeticError("an Artin--Schreier equation or minimal polynomial failed")
        if args.cache:
            rows.tofile(args.cache)
    if backend.verify_lifts(taps.ctypes.data, len(taps), rows.ctypes.data):
        raise ArithmeticError("a canonical lift failed its defining binary polynomial identity")
    digest = hashlib.sha256(rows).hexdigest()
    print(f"{len(rows)} minimal polynomials, SHA-256 {digest}", flush=True)
    three_term_quotients(taps, rows)
    scan(rows, control, backend)


if __name__ == "__main__":
    main()
