"""Encode/decode the normalized (6,246) scalar logarithms by pullbacks and paired circles.

Run without arguments for the archived 36871 round trip. The compact format is
headerless canonical little-endian residues. --encode reads the full vector in
the published trace/norm order; --decode writes it in the same order. Use
--modulus C --dense-width 120 for the cofactor solver's raw C-logs export.
"""
import argparse
import gzip
from hashlib import sha256
from pathlib import Path

import numpy as np

from check_1229_height_two_translated_circles import Q, model, require, scalar_table
from check_degree_1229 import COFACTOR, GROUP
from check_factor_base import DATA


P = 36871
SIZE = 524800
WORDS = 205070
PUBLISHED = '80896928840c8657424d54ee9f908aca7ab122aff904509d7e242caf69b11fb3'
CONTROL_COMPACT = '31f6a5295760a523c57aa91a4758b1660371a975c32681c8deb731fffe433224'


def signed_index(term):
    return abs(term)-1, (1 if term > 0 else -1)


def pack(values, width):
    return b''.join(v.to_bytes(width, 'little') for v in values)


def unpack(raw, width, count, modulus):
    require(len(raw) == count*width, 'incorrect byte count')
    values = [int.from_bytes(raw[i:i+width], 'little') for i in range(0, len(raw), width)]
    require(all(v < modulus for v in values), 'noncanonical residue')
    return values


class Codec:
    def __init__(self, modulus):
        require(modulus > 1 and GROUP % modulus == 0, 'modulus must divide the group order')
        self.modulus = modulus
        self.labels, _, children, parents, self.source, self.compact = model()
        self.children = children.tolist()
        self.mul = scalar_table()[1]
        self.pole = self.children[-1][0]
        self.leaves = np.flatnonzero(children[:,0] < 0)
        require(self.children[-1] == [self.pole]*2 and self.children[self.pole] == [-1]*2,
                'the normalized anchor must determine the single pole leaf')
        left,right = children[parents].T
        paired = (children[left,0] < 0) & (children[right,0] < 0) & (left != right)
        self.pairs = children[parents[paired]]
        self.pairs = self.pairs.tolist()
        term = np.zeros(SIZE+1, dtype=np.int32)
        for j,(a,b) in enumerate(self.pairs,1):
            term[a],term[b] = j,-j
        self.singles = [int(i) for i in self.leaves if i != self.pole and not term[i]]
        self.prepare_pullbacks()
        self.prepare_circles(term)
        require(len(self.singles)+len(self.pairs)+len(self.free) == WORDS, 'wrong stored dimension')

    def prepare_pullbacks(self):
        parent = [-1]*(SIZE+1)
        remaining = [0]*(SIZE+1)
        for p,(a,b) in enumerate(self.children):
            if a >= 0:
                parent[a] = parent[b] = p
                remaining[p] = 1+(a != b)
        require(min(parent) >= 0, 'the rational map must be defined everywhere')
        queue = self.leaves.tolist()
        for i in queue:
            p = parent[i]
            remaining[p] -= 1
            if remaining[p] == 0:
                queue.append(p)
        self.internal = queue[len(self.leaves):]
        self.cycles = []
        for p, count in enumerate(remaining):
            if count:
                steps = []
                t = p
                while remaining[t]:
                    remaining[t] = 0
                    nxt = parent[t]
                    a,b = self.children[nxt]
                    steps.append((nxt, b if a == t else a))
                    require(steps[-1][1] != t, 'unexpected critical point on a cycle')
                    t = nxt
                require(t == p, 'cycle did not close')
                self.cycles.append((p,steps))
        require(len(self.cycles) == 7, 'incorrect cycle count')

    def prepare_circles(self, term):
        # A degree-three compact with real coefficients has at most one nonreal
        # conjugate pair. Its two equal labels give a single signed term.
        slots = term[self.compact]
        nz = np.count_nonzero(slots,axis=1)
        require(np.all((nz == 0) | (nz == 2)) and
                np.all(np.sum(abs(slots),axis=1) == abs(np.sum(slots,axis=1))),
                'unexpected compact support')
        self.term = (np.sum(slots,axis=1)//2).tolist()
        lookup = np.full(Q*Q,-1,dtype=np.int32)
        lookup[self.source] = np.arange(len(self.source))
        self.opposite = lookup[self.source ^ (Q+1)]
        count = len(self.pairs)
        graph = [[] for _ in range(count)]
        fixed = [-1]*count
        for i in np.flatnonzero(self.opposite > np.arange(len(self.source))).tolist():
            a,b = self.term[i],self.term[self.opposite[i]]
            if not a and not b:
                continue
            if not a or not b or abs(a) == abs(b):
                if a+b:
                    fixed[abs(a or b)-1] = i
                continue
            x,s = signed_index(a)
            y,t = signed_index(b)
            graph[x].append((y,-s*t,t,i))
            graph[y].append((x,-s*t,s,i))
        self.components = []
        self.free = []
        self.rows = []
        self.sign = [0]*count
        for root in range(count):
            if self.sign[root]:
                continue
            self.sign[root] = 1
            nodes = [root]
            tree = []
            pin = None
            for c in nodes:
                if fixed[c] >= 0 and pin is None:
                    pin = fixed[c]
                for z,rel,s,i in graph[c]:
                    sign = rel*self.sign[c]
                    if not self.sign[z]:
                        self.sign[z] = sign
                        nodes.append(z)
                        tree.append((z,c,rel,s,i))
                        self.rows.append(i)
                    elif sign != self.sign[z] and pin is None:
                        pin = i
            if pin is None:
                self.free.append(root)
            else:
                self.rows.append(pin)
            self.components.append((nodes,tree,pin))
        require(len(self.pairs) == 65520 and len(self.free) == 8447 and
                len(self.rows) == len(set(self.rows)) == 57073, 'incorrect signed forest')

    def encode(self, w):
        return ([w[i] for i in self.singles]+
                [(w[a]+w[b]) % self.modulus for a,b in self.pairs]+
                [w[self.pairs[j][0]] for j in self.free])

    def pullbacks(self, w):
        m = self.modulus
        for p in self.internal:
            a,b = self.children[p]
            w[p] = (Q*(w[a]+w[b])+1) % m
        for start,steps in self.cycles:
            v = 0
            for _,sibling in steps:
                v = (Q*(v+w[sibling])+1) % m
            w[start] = v*pow(1-pow(Q,len(steps),m),-1,m) % m
            for nxt,sibling in steps:
                v = (Q*(w[start]+w[sibling])+1) % m
                w[nxt] = v
                start = nxt
        require(w[SIZE] == 0 and w[0] == 1, 'pole or anchor normalization failed')

    def circle_rhs(self, base):
        # Evaluate only the required translated pairs of lines. Integral sums
        # fit int64 in the small component; Python integers handle the cofactor.
        m = self.modulus
        dtype = np.int64 if m.bit_length() <= 49 else object
        grid = np.zeros(Q*Q,dtype=dtype)
        grid[self.labels] = np.asarray(base[:-1],dtype=dtype)*(1+(self.labels//Q != 0))
        rows = np.asarray(self.rows)
        chosen = np.sort(np.r_[rows,self.opposite[rows]])
        parameters = self.source[chosen]
        boundary = np.searchsorted(parameters, Q*np.arange(Q+1))
        sums = {}
        traces = np.arange(Q,dtype=np.int32)
        for b in range(Q):
            ids = slice(boundary[b],boundary[b+1])
            d = parameters[ids] % Q
            addresses = Q*traces + (d[:,None] ^ self.mul[b,traces])
            vals = grid[addresses].sum(axis=1) % m
            sums.update(zip(chosen[ids].tolist(), map(int,vals)))
        poles = sum(base[i] for i in self.children[-1])
        divisor = pow(2*Q,-1,m)
        rhs = {}
        for i in self.rows:
            j = int(self.opposite[i])
            delta = 2*poles-sum(base[t] for t in self.compact[i])-sum(base[t] for t in self.compact[j])
            rhs[i] = (sums[i]+sums[j]+Q*delta)*divisor % m
        return rhs

    def decode(self, words):
        m = self.modulus
        require(len(words) == WORDS, 'incorrect number of retained residues')
        w = [0]*(SIZE+1)
        w[self.pole] = -pow(2*Q,-1,m) % m
        for i,v in zip(self.singles,words):
            w[i] = v
        at = len(self.singles)
        for (_,b),v in zip(self.pairs,words[at:]):
            w[b] = v
        self.pullbacks(w)
        rhs = self.circle_rhs(w)
        tail = iter(words[at+len(self.pairs):])
        offset = [0]*len(self.pairs)
        for nodes,tree,pin in self.components:
            for z,c,rel,s,i in tree:
                offset[z] = (rel*offset[c]+s*rhs[i]) % m
            if pin is None:
                origin = next(tail)
            else:
                a,b = self.term[pin],self.term[self.opposite[pin]]
                total = rhs[pin]
                den = 0
                for term in (a,b):
                    if term:
                        c,s = signed_index(term)
                        total -= s*offset[c]
                        den += s*self.sign[c]
                require(abs(den) in (1,2), 'nonunit graph pin')
                origin = total*pow(den,-1,m) % m
            for j in nodes:
                a,b = self.pairs[j]
                v = (self.sign[j]*origin + offset[j]) % m
                w[a],w[b] = v,(w[b]-v) % m
        return w[:-1]


def decode_archive(path, modulus=COFACTOR):
    """Read a normalized (6,246) .h2log and return canonical integers in scalar-table order."""
    width = (modulus.bit_length()+7)//8
    words = unpack(Path(path).read_bytes(), width, WORDS, modulus)
    return Codec(modulus).decode(words)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument('--encode',type=Path,metavar='DENSE')
    action.add_argument('--decode',type=Path,metavar='COMPACT')
    parser.add_argument('--output',type=Path)
    parser.add_argument('--modulus',default=str(P),help='C, G, or a divisor of 2^1229-1')
    parser.add_argument('--dense-width',type=int,help='bytes per dense residue')
    args = parser.parse_args()
    if args.decode and not args.output:
        parser.error('--decode requires --output')
    modulus = {'C':COFACTOR,'G':GROUP}.get(args.modulus) or int(args.modulus)
    width = (modulus.bit_length()+7)//8
    dense_width = args.dense_width or width
    require(dense_width >= width, 'dense width too small')
    if args.decode:
        decoded = decode_archive(args.decode, modulus)
        output = pack(decoded,dense_width)
        print(f'Full vector: {len(output):,} bytes, sha256 {sha256(output).hexdigest()}')
    else:
        if args.encode:
            raw = args.encode.read_bytes()
        else:
            require(modulus == P and dense_width == 2,'specify an input for other moduli')
            raw = gzip.decompress((DATA/'degree-1229-height-two-radon-36871.bin.gz').read_bytes())
            require(sha256(raw).hexdigest() == PUBLISHED,'published component digest mismatch')
        codec = Codec(modulus)
        full = unpack(raw,dense_width,SIZE,modulus)
        words = codec.encode(full)
        require(codec.decode(words) == full,'compressed representation does not reproduce the input')
        output = pack(words,width)
        if not args.encode:
            require(sha256(output).hexdigest() == CONTROL_COMPACT, 'compact layout changed')
        print(f'Compact residues: {WORDS:,}, {len(output):,} bytes, sha256 {sha256(output).hexdigest()}')
        print(f'Full vector: {len(raw):,} bytes, sha256 {sha256(raw).hexdigest()}')
    if args.output:
        args.output.write_bytes(output)


if __name__ == '__main__':
    main()
