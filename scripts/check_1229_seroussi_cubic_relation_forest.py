"""Reconstruct the cubic log closure, its relation forest and the signed Seroussi equations.

Use --work-dir from check_1229_seroussi_real_compact_catalogue.py and --terms from
check_1229_seroussi_eleven_trace_lines.py --export-terms. Compile the two public
C++17 NTL backends check_1229_height_two_trace_line_orders.cpp (OpenMP) and
check_1229_height_two_norm_bank.cpp. Requires NumPy, python-flint 0.9.0 and SymPy.
"""
import argparse
from collections import Counter, defaultdict, deque
from functools import cache
import gzip
from hashlib import file_digest, sha256
import json
from math import gcd, prod
from pathlib import Path

import numpy as np
from check_1229_height_two_norm_pairs import require
from check_1229_height_two_primary_orders import cofactor_exponents
from check_1229_height_two_trace_line_descent import CubicConstants, LAMBDA, MU, T, circle_logs, circle_table, model
from check_1229_seroussi_cubic_orders import read_data
from check_1229_seroussi_degree_ten import BASE_LOGS, native_checks, signed_product
from check_1229_seroussi_eleven_quartics import prescribed_logs
from check_1229_seroussi_eleven_siblings import image, translate
from check_1229_seroussi_eleven_trace_lines import prime_checks, trace_edges
from check_1229_seroussi_fifteen_fibre_transfers import binary_field
from check_1229_seroussi_large_places import Q, packed, read_model
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of
from recover_1229_seroussi_quartic_logs import decode_archive
from seroussi_cubic_pullback_graph import CubicPullbacks

RECEIPT = DATA/'degree-1229-seroussi-cubic-relation-forest.json'
HALF, INV_Q = pow(2,-1,COFACTOR), pow(Q,-1,COFACTOR)


def load_graph_data(work):
    singles = np.load(work/'singles.npy',allow_pickle=False).astype(np.int64)
    pairs = np.load(work/'pairs.npy',allow_pickle=False).astype(np.int64)
    raw = (work/'target.logs').read_bytes()
    require(len(raw)==118*Q*(Q+1), 'incorrect number of compact log slots')

    def primary(j):
        return int.from_bytes(raw[118*j:118*(j+1)],'little')

    field = CubicConstants()
    linear = cofactor_exponents(BASE_LOGS)
    keys, values = circle_logs(linear, COFACTOR, model())
    circles = circle_table(field,keys,values)
    known = {k|(1<<30):e for k,e in circles.items()}
    def scalar(t):
        return int(linear[field.squares[t]])*HALF%COFACTOR

    mu = scalar(MU)
    chart = int(field.table[LAMBDA ^ field.table[MU,T],field.reciprocal[1 ^ T]])

    @cache
    def trace(param,side):
        source = sum(circles[int(k)]-3*mu for k in field.line(param,side))
        return (source*INV_Q+3*(scalar(chart)-mu)+3*(scalar(LAMBDA)-mu)*(side==0)+6*mu)%COFACTOR

    only_cubic = singles[singles[:,0]>>30==1]
    overlap = 0
    for m,j in only_cubic.tolist():
        e = primary(j)
        if m in known:
            overlap += 1
            require(known[m]==e,'incompatible circle and singleton logs')
        known[m] = e
    require((len(circles),len(only_cubic),overlap)==(349867,233373,226),'incorrect initial cubic banks')
    prescribed = prescribed_logs()[0x4b393fe6]
    require(known[0x4b393fe6]==prescribed and len(known)==583014,'prescribed cubic')
    return known, trace, primary, trace_edges(field), singles, pairs


def closure(maps, known, trace, primary, edges, pairs):
    """Peel simultaneously in waves. Check all alternate derivations of the same entry."""
    proofs = {}
    for wave in range(3):
        keys = np.asarray(sorted(known),dtype=np.int64)
        parent, sibling = maps.image(keys), translate(keys,3)
        have_parent, have_sibling = np.isin(parent,keys), np.isin(sibling,keys)
        fresh = {}
        last_kind = {}

        def add(m,kind,e):
            m = int(m)
            e %= COFACTOR
            require(fresh.setdefault(m,e)==e, 'conflicting simultaneous deductions')
            last_kind[m] = kind

        for i in np.flatnonzero(have_sibling & ~have_parent):
            add(parent[i],'up',Q*(known[keys[i]]+known[sibling[i]])+3*HALF)
        for i in np.flatnonzero(have_parent & ~have_sibling):
            add(sibling[i],'down',(known[parent[i]]-3*HALF)*INV_Q-known[keys[i]])
        for left,right in [(0,1),(1,0)]:
            for i in np.flatnonzero(np.isin(edges[left],keys) & ~np.isin(edges[right],keys)):
                add(edges[right,i],'trace',trace(int(edges[2,i]),int(edges[3,i]))-known[edges[left,i]])
            for a,b,j in pairs[np.isin(pairs[:,left],keys) & ~np.isin(pairs[:,right],keys)].tolist():
                start,end = (a,b) if left==0 else (b,a)
                add(end,'compact',primary(j)-known[start])
        require(len(fresh)==(2087,7,0)[wave],'incorrect cubic closure wave')
        proofs.update(last_kind)
        known.update(fresh)
    return proofs


def relation_forest(maps, known, edges, pairs, signed, scalars):
    keys = np.asarray(sorted(known),dtype=np.int64)
    child, parent = maps.children(keys)
    # Independently expand P(X)P(X+1)=F(h(X)) and reverse F for every distinct fibre.
    places = np.r_[keys,child]
    representatives = np.unique(np.minimum(places,translate(places,3)))
    require(len(representatives)==875237,'incorrect distinct pullback fibres')
    table = maps.mul.astype(np.uint16)
    for start in range(0,len(representatives),50000):
        subset = representatives[start:start+50000]
        general = image(subset,translate(subset,3),3,table,maps.inv,scalars)
        require(np.array_equal(general,maps.image(subset)),'cubic image disagrees with polynomial pullback')

    def edge(a,b,kind,key):
        return np.column_stack((a,b,np.full(len(a),kind),key))
    rows = np.vstack((edge(translate(keys,3),maps.image(keys),0,keys),edge(child,translate(child,3),1,parent),
                      edge(edges[0],edges[1],2,2*edges[2]+edges[3]),edge(pairs[:,0],pairs[:,1],3,pairs[:,2])))
    fixed = np.isin(rows[:,0],keys)
    require(np.array_equal(fixed,np.isin(rows[:,1],keys)), 'unexhausted cubic closure')
    rows = rows[~fixed]
    require(np.bincount(rows[:,2]).tolist()==[582940,291213,348466,58606],'incorrect edge counts')
    ids, loc = np.unique(rows[:,:2].ravel(),return_inverse=True)
    loc = loc.reshape(-1,2)
    # The minimum label propagates one edge per round. Then E=V-1 is checked in every component.
    labels = np.arange(len(ids))
    for _ in range(5):
        before = labels.copy()
        np.minimum.at(labels,loc[:,0],before[loc[:,1]])
        np.minimum.at(labels,loc[:,1],before[loc[:,0]])
        if np.array_equal(before,labels):
            break
    require(np.all(labels[loc[:,0]]==labels[loc[:,1]]),'incomplete component propagation')
    sizes = np.bincount(labels,minlength=len(ids))
    counts = np.bincount(labels[loc[:,0]],minlength=len(ids))
    require(np.array_equal(counts+(sizes>0),sizes) and Counter(sizes[sizes>0])=={2:1269195,3:5959,4:36,5:1},
            'wrong component counts or a cycle in the unknown graph')
    present = np.isin(ids,signed)
    n = np.bincount(labels[present],minlength=len(ids))
    multi = np.flatnonzero(n>=2)
    require(Counter(n[multi])=={2:825,3:1} and sum(sizes[multi])==1665,'incorrect active components')
    return rows[np.isin(labels[loc[:,0]],multi)], ids[present & np.isin(labels,multi)]


def coefficient_banks(known, singles, pairs, primary):
    """Merge all singleton banks and identify the previous 53 two-cubic rows."""
    def remember(m,e):
        require(m>>30!=1 or m in known,'cubic seed omitted from graph closure')
        require(known.setdefault(m,e)==e,'incompatible overlapping logarithm')
    for m,j in singles[singles[:,0]>>40==1].tolist():
        remember(m,primary(j))
    for m,e in prescribed_logs().items():
        remember(m,e)
    pair_rows = {(a,b):j for a,b,j in pairs.tolist()}
    old = read_data('seroussi-eleven-compact-pencils.json.gz')['rows']
    raw = gzip.decompress((DATA/'degree-1229-seroussi-eleven-compact-logs.bin.gz').read_bytes())
    require(len(raw)==118*8781 and len(old)==8771,'invalid earlier compact bank')
    for i,(_,terms) in enumerate(old):
        e = int.from_bytes(raw[118*i:118*(i+1)],'little')
        if len(terms)==1:
            remember(terms[0][0],e)
        else:
            pair = tuple(sorted(m for m,_ in terms))
            require(len(pair)==2 and pair in pair_rows and primary(pair_rows[pair])==e,'missing old pair')
    masks = np.frombuffer(gzip.decompress((DATA/'degree-1229-seroussi-all-quartic-masks.bin.gz').read_bytes()),dtype='<u8')
    values = decode_archive(DATA/'degree-1229-seroussi-all-quartic-cofactor-logs.bin.gz',b'SCFA',1<<18)
    for m,e in zip(masks.tolist(),values,strict=True):
        remember(m,e)
    direct = read_data('seroussi-eleven-quartics.json.gz')['pencil']
    require(len(direct)==10 and all(known[int(m,16)]==int.from_bytes(raw[118*i:118*(i+1)],'little')
            for i,(m,*_) in enumerate(direct,len(old))),'incompatible ten direct pencil logarithms')


def contract(active, weights, known, trace, primary, individual):
    neighbours = defaultdict(list)
    for a,b,kind,c in active.tolist():
        if kind==0:
            sign, step, offset = 1, 1, Q*known[c]+3*HALF
        elif kind==1:
            sign, step, offset = -1, 0, (known[c]-3*HALF)*INV_Q
        else:
            sign, step, offset = -1, 0, trace(c>>1,c&1) if kind==2 else primary(c)
        neighbours[a].append((b,sign,step,offset%COFACTOR))
        neighbours[b].append((a,sign,-step,-sign*pow(Q,-step,COFACTOR)*offset%COFACTOR))

    def propagate(start):
        values = {start:(1,0,0)}
        queue = deque([start])
        while queue:
            p = queue.popleft()
            s,k,e = values[p]
            for v,sign,step,offset in neighbours[p]:
                value = (s*sign,k+step,(sign*pow(Q,step,COFACTOR)*e+offset)%COFACTOR)
                if v in values:
                    require(values[v]==value,'inconsistent affine relation')
                else:
                    values[v] = value
                    queue.append(v)
        return values

    delta = Counter(individual)
    exponent = sum(e*known[m] for m,e in individual.items())
    done = set()
    zero = new = 0
    for m in sorted(weights):
        if m in done:
            continue
        first = propagate(m)
        root = min(first,key=lambda v:(first[v][1],v not in weights,v))
        places = propagate(root)
        total = 0
        for v,(sign,step,offset) in places.items():
            require(step>=0,'negative Frobenius height')
            w = weights.get(v,0)
            total += sign*Q**step*w
            exponent += w*offset
            delta[v] += w
        require(abs(total)<COFACTOR,'integer and cofactor tests of cancellation may differ')
        delta[root] -= total
        zero += total==0
        new += bool(total and root not in weights)
        done.update(places)
    require(len(done)==1665 and (zero,new)==(45,1),'incorrect contracted components')
    return {m:w for m,w in delta.items() if w},exponent%COFACTOR


def reduce_frontier(rows, masks, deletion):
    changed = np.asarray(sorted(deletion),dtype='<i8')
    weights = np.asarray([deletion[m] for m in changed],dtype='<i8')
    pos = np.searchsorted(masks,changed)
    hit = pos<len(masks)
    hit[hit] &= masks[pos[hit]]==changed[hit]
    rows[pos[hit],1] -= weights[hit]
    rows = rows[rows[:,1]!=0]
    if not np.all(hit):
        rows = np.vstack((rows,np.column_stack((changed[~hit],-weights[~hit]))))
        rows = rows[np.argsort(rows[:,0])]
    require(np.all(rows[1:,0]>rows[:-1,0]) and np.all(rows[:,1]) and
            np.count_nonzero(rows[:,0]>>30==1)==12566422 and np.count_nonzero(rows[:,0]>>40==1)==9707505 and
            len(rows)==22273927,'incorrect signed final support')
    return rows


def verify_field(model_data, field, scalars, deletion, e, expected, backend):
    common, base = binary_field()
    increment = expected['increment']
    z = polynomial(int(increment['coordinate'],16))
    selected = signed_product(deletion,field,scalars)
    native_checks(backend,model_data,{packed(selected):(mask_of(z),e)})
    prev = read_data('seroussi-eleven-trace-lines.json.gz')['multipliers']
    for name,sign in [('increment',1),('degree11',1),('degree44',-1),('whole',-1)]:
        u = polynomial(1) if name=='increment' else polynomial(int(prev[name]['coordinate'],16))
        v = 0 if name=='increment' else int(prev[name]['log'])
        u = u*(z if sign==1 else z.xgcd(common)[1])%common
        v = (v+sign*e)%COFACTOR
        require(u.pow_mod(KNOWN,common)==base.pow_mod(KNOWN*v,common),'invalid updated cofactor power')
        index = gcd(v,COFACTOR)*prod(p for p in PRIMES if u.pow_mod(GROUP//p,common).is_one())
        require(expected[name]=={'coordinate':hex(mask_of(u)),'log':str(v),'index':index} and index==1,
                'invalid multiplier receipt or order')


def run(args):
    receipt = json.loads(RECEIPT.read_text())
    for name,digest in receipt['catalogue_sha256'].items():
        with (args.work_dir/name).open('rb') as source:
            require(file_digest(source,'sha256').hexdigest()==digest, 'incorrect catalogue file '+name)
    known, trace, primary, edges, singles, pairs = load_graph_data(args.work_dir)
    maps = CubicPullbacks()
    proofs = closure(maps,known,trace,primary,edges,pairs)
    recovered = sorted(proofs)
    exponent_bytes = b''.join(m.to_bytes(4,'little')+int(known[m]).to_bytes(118,'little') for m in recovered)
    require(sha256(exponent_bytes).hexdigest()==receipt['derived_sha256'],'incorrect derived cubic log column')
    print('Recovered all 2,094 cubics in two waves.',flush=True)
    original, field, scalars, _, _ = read_model()
    indices = prime_checks(args.orders_backend,recovered,[known[m] for m in recovered],original,args.jobs)
    require(indices==[1]*2094,'incorrect newly derived individual order')
    print('All 2,094 norms are primitive by direct original-field tests.',flush=True)
    rows = np.loadtxt(args.terms,dtype='<i8')
    masks = np.ascontiguousarray(rows[:,0])
    require(sha256(rows).hexdigest()==receipt['input_sha256'] and np.all(masks[1:]>masks[:-1]) and np.all(rows[:,1]) and
            int(max(abs(rows[:,1])))<COFACTOR, 'incorrect trace-folded signed frontier')
    active, used = relation_forest(maps,known,edges,pairs,masks[masks>>30==1],scalars)
    weights = {int(m):int(w) for m,w in zip(used,rows[np.searchsorted(masks,used),1],strict=True)}
    coefficient_banks(known,singles,pairs,primary)
    keys = np.asarray(list(known),dtype=np.int64)
    pos = np.searchsorted(masks,keys)
    hit = pos<len(masks)
    hit[hit] &= masks[pos[hit]]==keys[hit]
    individual = {int(k):int(w) for k,w in zip(keys[hit],rows[pos[hit],1],strict=True)}
    require(Counter((m.bit_length()-1)//10 for m in individual)=={3:8231,4:411} and
            Counter(proofs[m] for m in individual if m in proofs)=={'up':16,'down':22,'trace':14},
            'incorrect individual absorptions')
    deletion, e = contract(active,weights,known,trace,primary,individual)
    require(len(deletion)==10296 and e==int(receipt['multipliers']['increment']['log']),
            'incorrect aggregate exponent')
    signed = np.asarray(sorted(deletion.items()),dtype='<i8')
    require(sha256(signed).hexdigest()==receipt['changes_sha256'],'incorrect signed changes')
    final = reduce_frontier(rows,masks,deletion)
    require(sha256(final).hexdigest()==receipt['output_sha256'],'incorrect reduced frontier')
    verify_field(original,field,scalars,deletion,e,receipt['multipliers'],args.norm_backend)
    if args.export_terms:
        np.savetxt(args.export_terms,final,fmt='%d')
    print('The 825 two-hit trees and one three-hit tree remove 872 more cubic labels.')
    print('Verified 12,566,422 cubics and 9,707,505 quartics, the primitive increment and all three primitive multipliers.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work-dir',type=Path,required=True)
    parser.add_argument('--terms',type=Path,required=True)
    parser.add_argument('--norm-backend',type=Path,required=True)
    parser.add_argument('--orders-backend',type=Path,required=True)
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--export-terms',type=Path)
    run(parser.parse_args())
