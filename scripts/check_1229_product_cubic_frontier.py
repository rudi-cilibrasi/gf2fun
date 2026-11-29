"""Verify the Product root quotients and their successive binary degree halvings.

The two large replay modes require a compiled degree_1229_dyadic.cpp.
--last adds the compact certificates for every final pencil.
"""
import argparse
from array import array
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import sys
import subprocess

from check_1229_factor_base_orders import read_table
from check_1229_norm_height import sparse_root
from check_1229_quintic_quadratic_frontier import cubic_row
from check_1229_seroussi_five_frontier import command, expansions
from check_1229_three_place_quotients import field_product, require
from check_degree_1229 import GROUP, PRIMES
from check_factor_base import DATA, irreducible, polynomial
from period_coordinate import mask_of

Q = 1024
RECEIPT = DATA / "degree-1229-product-cubic-frontier.json"
SECOND = DATA / "degree-1229-product-cubic-second.bin.gz"
LAST = DATA / "degree-1229-product-cubic-last.bin.gz"


def index_array(path, digest, length):
    data = gzip.decompress(path.read_bytes())
    require(len(data) == 2*length and sha256(data).hexdigest() == digest, "invalid line archive")
    values = array("H")
    values.frombytes(data)
    if sys.byteorder != "little":
        values.byteswap()
    return values


def verify_starts(data, modulus, backend):
    field = polynomial(modulus)
    root = sparse_root("product", field)
    generator = polynomial(2)
    used = set()
    quotients = {}
    primary = None
    for row in data["quotients"]:
        j, s = row["j"], row["gshift"]
        parents = [int(p, 16) for p in row["parents"]]
        require(row["name"] == "product" and 0 <= j < 1229 and s in (0, 1) and
                j not in quotients and len(set(parents)) == 3 and used.isdisjoint(parents),
                "duplicate or unexpected quotient")
        used.update(parents)
        a, b, c = map(polynomial, parents)
        require([a.degree(), b.degree(), c.degree()] == [480,480,320] and
                all(irreducible(h) for h in (a,b,c)), "incorrect irreducibles")
        left = root.pow_mod(1 << j, field) * generator**s % field
        require(a*b % field == left*c % field, "incorrect Product quotient")
        quotients[j] = (s, left)
        if backend:
            initial = expansions(backend, modulus, list(zip(parents, row["lines"], strict=True)))
            front = Counter()
            h1 = 0
            for p, sign in zip(parents, (1, 1, -1), strict=True):
                require(front.keys().isdisjoint(initial[p]), "shared first-level child")
                front.update({c: sign*e for c, e in initial[p].items()})
                h1 += sign*Q*((p.bit_length()-1)//2)
            require(h1 == 320*Q and Counter(c.bit_length()-1 for c in front) == {240:2058,160:1029},
                    "wrong first wave")
            corrected = front.copy()
            corrected[10] += h1
            require(field_product(corrected, field) == left.pow_mod(Q, field), "first signed product differs")
            if j == data["primary"]:
                primary = front
    primitive_pairs = 0
    for j, (sj,yj) in quotients.items():
        for l,(sl,yl) in quotients.items():
            if j >= l:
                continue
            e = (sl-(sj << (l-j))) % GROUP
            if gcd(e,GROUP) == 1:
                require(yl == yj.pow_mod(1 << (l-j),field)*generator.pow_mod(e,field)%field,
                        "six-place generator power differs")
                primitive_pairs += 1
    require(len(quotients) == 9 and len(used) == 27 and primitive_pairs == 15, "quotient counts differ")
    print("Nine exact 480/480/320 quotients, 27 distinct places, 15 primitive six-place ratios.")
    return primary


def shifted_offsets(rows, modulus):
    field=polynomial(modulus)
    root=sparse_root("product",field)
    generator=polynomial(2)
    prime_images=[(generator.pow_mod(GROUP//p,field),root.pow_mod(GROUP//p,field)) for p in PRIMES]
    offsets=set()
    seen=set()
    orbits=set()
    for j,masks in rows:
        indices=[int(z,16) for z in masks]
        require(0<=j<1229 and len(set(indices))==3 and seen.isdisjoint(indices),"repeated shifted place")
        seen.update(indices)
        a,b,c=map(polynomial,indices)
        require([a.degree(),b.degree(),c.degree()]==[480,480,320] and
                all(irreducible(z) for z in (a,b,c)), "incorrect shifted factor degrees")
        y=generator*root.pow_mod(1<<j,field)%field
        require(y*c%field==a*b%field and all(g*r.pow_mod(1<<j,field)%field!=1 for g,r in prime_images),
                "shifted quotient or prime-index component fails")
        offset=pow(2,-j,GROUP)
        require(all(gcd(other-offset,GROUP)==1 for other in offsets),"nonunit offset difference")
        offsets.add(offset)
        z=y
        smallest=mask_of(z)
        for _ in range(1,1229):
            z=z*z%field
            smallest=min(smallest,mask_of(z))
        require(smallest not in orbits and z*z%field==y,"shared shifted Frobenius orbit")
        orbits.add(smallest)
    require(len(offsets)==len(rows)==14,"wrong offset family size")
    print("Fourteen shifted three-place quotients pass all four known primes in disjoint Frobenius orbits. At least one is primitive.")


def samples(meta, backend, modulus, level1, steps, base):
    field = polynomial(modulus)
    for n, section in meta["samples"].items():
        n = int(n)
        parent = int(section["parent"], 16)
        require(parent in level1 and steps[parent] == section["line"], "invalid sample grandparent")
        children = expansions(backend, modulus, [(parent,steps[parent])])[parent]
        if n == 120:
            child = int(section["child"], 16)
            require(child in children, "missing relative sextic")
            cubics = expansions(backend, modulus, [(child, section["child_line"])])[child]
            for label, row in section["cubics"]:
                m = int(label, 16)
                require(m in cubics, "missing sampled cubic")
                _, terms = cubic_row((m,row["hermitian"],modulus))
                require(len(terms) == row["total"] and sum(p in base for p in terms) == row["base"] and
                        all(40 % (p.bit_length()-1) == 0 for p in terms) and
                        len(terms)-row["base"] == row["quadratics"], "cubic counts differ")
            print(f'Verified full signed descent for {len(section["cubics"])} actual cubic leaves.')
        else:
            from check_1229_terminal_census import RECORD, TABLES, catalogue
            known={mask for _,path,n,sha in TABLES for mask,_,_ in RECORD.iter_unpack(catalogue(path,n,sha))}
            known.difference_update(base)
            chosen=sorted(children)[:250]
            lines=section["sample_lines"]
            require(len(lines)==250, "incomplete sample pencil indices")
            links=dict(zip(chosen,lines,strict=True))
            hits={}
            for k in range(0,len(chosen),10):
                batch=[(p,links[p]) for p in chosen[k:k+10]]
                for p,c,a,b in command(backend,"expand-lines",modulus,batch):
                    require(40%(c.bit_length()-1)==0,"unexpected terminal degree")
                    if c in known:
                        hits[p,c] = a-Q*b
            expected={(int(p,16),int(c,16)):e for p,_,c,e,_,_ in section["terminals"]}
            require(len(expected)==len(section["terminals"])==17 and hits==expected,"incomplete terminal catalogue intersection")
            require(len({c for p,c in hits})==17, "repeated numerical terminal")
            for p,step,c,e,value,index in section["terminals"]:
                c, value = int(c,16), int(value)
                require(links[int(p,16)]==step and 0 <= value < GROUP and
                        polynomial(2).pow_mod(value,field) == polynomial(c) and
                        gcd(value,GROUP) == index == 1, "incorrect terminal logarithm or multiplicity")
            print(f'Verified {len(section["terminals"])} actual numerical terminal occurrences.')


def second_wave(backend, modulus, level1, steps, jobs):
    masks = sorted(steps)
    def chunk(group):
        return expansions(backend, modulus, [(p,steps[p]) for p in group])
    second = set()
    weights = Counter()
    h1 = 320*Q**2
    with ThreadPoolExecutor(jobs) as pool:
        for rows in pool.map(chunk,[masks[i:i+5] for i in range(0,len(masks),5)]):
            for p,children in rows.items():
                require(second.isdisjoint(children), "a second-level child repeats")
                second.update(children)
                weights.update(level1[p]*c for c in children.values())
                h1 += Q*((p.bit_length()-1)//2)*level1[p]
    require(Counter(p.bit_length()-1 for p in second) == {80:1_058_841,120:2_117_682} and
            weights == {1:2_101_250,-1:1_050_625,-1024:16_400,1024:8_200,1048576:32,-1048576:16}
            and h1 == -167608320, "incorrect second-level support, signs or fixed factor")
    h3=Q*h1 + Q*(1025-4*Q)*sum(((p.bit_length()-1)//4)*e for p,e in level1.items())
    require(h3 == 600959959040, "incorrect third-level fixed-factor exponent")
    print("Verified 3,087 second-level field identities and 3,176,523 distinct places of relative degrees four and six.")
    return second


def last_wave(meta, backend, modulus, second, jobs):
    indices = index_array(LAST,meta["sha256"],len(second))
    require(max(indices)==meta["max_line"]==1324,"wrong maximum final line")
    parents = sorted(second)
    exceptions = {int(p,16):tuple(map(int,v)) for p,v in meta["matrices"].items()}
    require({p for p,i in zip(parents,indices,strict=True) if not i} == exceptions.keys(),
            "inconsistent exceptional matrices")
    for p,mat in exceptions.items():
        request = f"{modulus}\n{p} " + " ".join(map(str,mat)) + "\n"
        proc = subprocess.run([backend,"verify"],input=request,text=True,capture_output=True,check=True)
        v,count,maximum = map(int,proc.stdout.split())
        require(v == p and 1 <= count <= 1029 and maximum <= (p.bit_length()-1)//40,
                "explicit alternative matrix fails")
    def verify(start):
        pairs = [(p,i) for p,i in zip(parents[start:start+256],indices[start:start+256],strict=True) if i]
        output=command(backend,"replay-lines",modulus,pairs)
        require(len(output)==len(pairs) and all(p==q and 1<=num<=1029 and d==(p.bit_length()-1)//40
                    for (p,i),(q,num,d) in zip(pairs,output,strict=True)), "invalid last line")
    with ThreadPoolExecutor(jobs) as pool:
        for _ in pool.map(verify,range(0,len(parents),256)):
            pass
    print("Every final line has a split compact cofactor. Its output factors have relative degree at most three.")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path,help="compiled scripts/degree_1229_dyadic.cpp")
    parser.add_argument("--second",action="store_true",help="verify the complete second frontier")
    parser.add_argument("--last",action="store_true",help="replay all final quadratic eliminations")
    parser.add_argument("--jobs",type=int,default=4)
    args=parser.parse_args()
    if args.jobs<1 or ((args.second or args.last) and not args.backend):
        parser.error("positive job count and an appropriate native backend are required")
    meta=json.loads(RECEIPT.read_text())
    modulus,base=read_table()
    backend=args.backend.resolve() if args.backend else None
    level1=verify_starts(meta,modulus,backend)
    shifted_offsets(meta["shifted_offsets"],modulus)
    if backend:
        steps=dict(zip(sorted(level1),index_array(SECOND,meta["second_index_sha256"],len(level1)),strict=True))
        samples(meta,backend,modulus,level1,steps,base)
        if args.second or args.last:
            second=second_wave(backend,modulus,level1,steps,args.jobs)
            if args.last:
                last_wave(meta["final"],backend,modulus,second,args.jobs)


if __name__ == "__main__":
    main()
