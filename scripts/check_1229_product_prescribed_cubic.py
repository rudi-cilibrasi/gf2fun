"""Check the numerical cubic and its signed occurrence in the Product descent.

Pass --dyadic PATH to the executable built from scripts/degree_1229_dyadic.cpp.
"""
import argparse
from collections import Counter
import json
from itertools import product as choices
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import subprocess

from check_1229_complete_factor_base_logs import full_logarithms
from check_1229_factor_base_orders import read_table
from check_1229_hermitian_descent import (
    F, H0, H1, T, binary_factors, bits, coefficient_norm, element, product, scalar_groups,
)
from check_1229_norm_height import sparse_root
from check_1229_product_cubic_frontier import LAST, RECEIPT, SECOND, index_array
from check_1229_seroussi_five_frontier import command, expansions
from check_1229_three_place_quotients import field_product, require
from check_degree_1229 import GROUP
from check_factor_base import DATA, irreducible, polynomial

Q = 1024
ARCHIVE = DATA / "degree-1229-product-prescribed-cubic.json"


def numerical(row, target, field, base):
    degree = (target.bit_length()-1)//20
    a, b, d = map(element, row["ordinary"])
    conjugate = b.frobenius(10)
    require(a.is_one() and d.frobenius(10) == d and d != b*conjugate,
            "invalid ordinary Hermitian pencil")
    compact = (a*T+b)*H0 + (conjugate*T+d)*H1
    compact_log = 0
    degrees = []
    for piece, multiplicity in compact.factor()[1]:
        norms = binary_factors(coefficient_norm(piece))
        degrees.extend([piece.degree()]*multiplicity)
        if piece.degree() == degree:
            require(norms == {target: 1} and multiplicity == 1, "incorrect target norm")
        else:
            compact_log += multiplicity * sum(base[m]*e for m, e in norms.items())
    require(sorted(degrees) == [1]*(6-degree) + [degree],
            "incorrect compact factorization")
    radius = (d+b*conjugate).sqrt()
    roots = [conjugate+radius*t for t in scalar_groups()[0]]
    source = T**(Q+1) + conjugate*T**Q + b*T + d
    require(len({bits(s) for s in roots}) == Q+1 and product([T+s for s in roots]) == source,
            "incorrect Hermitian source")
    source_log = 0
    for s in roots:
        norms = binary_factors(coefficient_norm(T+s))
        source_log += sum(base[m]*e for m, e in norms.items())
    # H1(T) = T*(T+1)^2, whose logarithm is supplied by the full factor base.
    value = (pow(Q, -1, GROUP)*source_log + 20*(base[2]+2*base[3]) - compact_log) % GROUP
    require(value == int(row["exponent"]) and gcd(value, GROUP) == 1 and
            polynomial(2).pow_mod(value, field) == polynomial(target),
            "full field power or order failed")
    return gcd(value, GROUP)


def ancestry(row, model, backend):
    field = polynomial(model)
    meta = json.loads(RECEIPT.read_text())
    primary = next(r for r in meta["quotients"] if r["j"] == 80)
    parents = [int(p, 16) for p in primary["parents"]]
    x, y, z = map(polynomial, parents)
    root = sparse_root("product", field)
    require(all(irreducible(p) for p in (x, y, z)) and
            [p.degree() for p in (x, y, z)] == [480, 480, 320] and
            x*y % field == z*root.pow_mod(1 << 80, field) % field,
            "Product root quotient differs")
    first = expansions(backend, model, list(zip(parents, primary["lines"], strict=True)))
    labels = sorted(set().union(*(set(group) for group in first.values())))
    require(len(labels) == 3087, "first-level labels repeat")
    ancestor = int(row["ancestor_240"], 16)
    require(ancestor.bit_length()-1 == 240 and
            sum(sign*first[p].get(ancestor, 0) for sign, p in zip((1, 1, -1), parents)) == 1,
            "incorrect ancestor")
    weights = {m: sign*e for sign, p in zip((1, 1, -1), parents) for m, e in first[p].items()}
    indices = index_array(SECOND, meta["second_index_sha256"], len(labels))
    line = indices[labels.index(ancestor)]
    children = expansions(backend, model, [(ancestor, line)])[ancestor]
    require(line == 107, "unexpected second line")
    return children, weights, dict(zip(labels, indices, strict=True))


def final_pencil(row, model, backend, children):
    field = polynomial(model)
    parent = int(row["parent_120"], 16)
    cubic = int(row["cubic_60"], 16)
    require(parent.bit_length()-1 == 120 and children.get(parent) == 1,
            "the parent is missing from the indexed second pencil")

    return prescribed_pencil(row, model, backend, parent, cubic)


def prescribed_pencil(row, model, backend, parent, target):
    field = polynomial(model)
    target_degree = target.bit_length()-1
    entries = [int(v, 16) for v in row["matrix"]]
    require(len(entries) == 4 and entries[2] == 1, "expected a normalized matrix")
    # The pole of the substitution is the prescribed cubic's half-field root.
    require(polynomial(target).compose_mod(polynomial(entries[3]), polynomial(parent)) == 0,
            "incorrect pole")
    request = f"{model}\n{parent} " + " ".join(map(str, entries)) + "\n"
    result = subprocess.run([backend, "expand"], input=request, text=True, capture_output=True, check=True)
    sides = {}
    for record in result.stdout.splitlines():
        p, c, source, compact = map(int, record.split())
        require(p == parent and c not in sides and c.bit_length()-1 == target_degree,
                "incorrect final factor")
        sides[c] = source, compact
    require(Counter(sides.values()) == {(1, 0): 1025, (0, 1): 4} and sides[target] == (1, 0),
            "prescribed cubic occurrence or residual differs")
    terms = Counter({c: a-Q*b for c, (a, b) in sides.items()})
    terms[10] += target_degree*Q
    require(field_product(terms, field) == polynomial(parent).pow_mod(Q, field),
            "independent full-field branch product failed")
    return terms


def sextic_pencil(row, model, backend, base, first_weights):
    parent = int(row["ancestor_240"], 16)
    target = int(row["source_120"], 16)
    require(first_weights.get(parent) == 1 and parent.bit_length() == 241 and
            target.bit_length() == 121 and irreducible(polynomial(target)), "incorrect sextic path")
    numerical(row, target, polynomial(model), base)
    children = prescribed_pencil(row, model, backend, parent, target)
    del children[10], children[target]
    lines = list(zip(sorted(children), row["final_lines"], strict=True))
    remaining = command(backend, "replay-lines", model, lines)
    require(len(lines) == len(remaining) == 1028 and
            all(p == c and 1 <= n <= 1029 and d == 3
                for (p, i), (c, n, d) in zip(lines, remaining, strict=True)),
            "a sextic sibling fails the final halving")
    print("One primitive binary degree-120 sextic has a complete numerical log.")
    print("The remaining 1,028 siblings have final pencils of relative degree at most three.")
    return {p: (i, children[p]) for p, i in lines}


def initial_pencil(row, model, backend, base):
    meta = json.loads(RECEIPT.read_text())
    shift = row["j"]
    root_row = next(r for r in meta["quotients"] if r["j"] == shift)
    parents = [int(p, 16) for p in root_row["parents"]]
    index = row["index"]
    target = int(row["mask"], 16)
    parent = parents[index]
    matrix = [int(x, 16) for x in row["matrix"]]
    field = polynomial(model)
    require(matrix[2] == 1 and
            polynomial(target).compose_mod(polynomial(matrix[3]), polynomial(parent)) == 0,
            "incorrect prescribed initial pole")
    other = [(p, i) for p, i in zip(parents, row["ordinary_lines"], strict=True) if p != parent]
    pencils = expansions(backend, model, other)
    request = f"{model}\n{parent} " + " ".join(map(str, matrix)) + "\n"
    result = subprocess.run([backend, "expand"], input=request, text=True, capture_output=True, check=True)
    pencil = {}
    for line in result.stdout.splitlines():
        p, child, a, b = map(int, line.split())
        require(p == parent and child not in pencil, "repeated initial pencil row")
        pencil[child] = a-Q*b
    pencils[parent] = pencil
    terms = {c: sign*e for p, sign in zip(parents, (1, 1, -1)) for c, e in pencils[p].items()}
    require(len(terms) == sum(len(r) for r in pencils.values()) and
            dict(Counter(c.bit_length()-1 for c in terms)) == {int(k): v for k, v in row["degrees"].items()}
            and terms[target] == row["weight"], "incorrect initial signed counts")
    root = sparse_root("product", field)
    generator = polynomial(2)
    left = root.pow_mod(1 << shift, field)*generator**root_row["gshift"] % field
    terms[10] = 320*Q
    require(field_product(terms, field) == left.pow_mod(Q, field), "entire first-round product differs")
    if target in base:
        exponent = base[target]
    else:
        exponent = int(row["exponent"])
    require(generator.pow_mod(exponent, field) == polynomial(target) and
            gcd(exponent*row["weight"], GROUP) == 1, "initial numerical factor or its order differs")
    print(f"Shift {shift} has first-round numerical factor {target:#x} of signed multiplicity {terms[target]}.")
    return pencil


def all_first_pencils(certificates, model, backend, base):
    rows = [[], [], []]
    field = polynomial(model)
    for row in certificates:
        terms = initial_pencil(row, model, backend, base)
        if row["j"] == 80:
            rows[row["index"]].append((row, terms))
    left = sparse_root("product", field).pow_mod(Q << 80, field)
    count = 0
    for selected in choices(*rows):
        equation = Counter({10: 320*Q})
        numerical = {}
        for sign, (row, terms) in zip((1, 1, -1), selected, strict=True):
            require(equation.keys().isdisjoint(terms), "shared numerical first-round factor")
            equation.update({c: sign*e for c, e in terms.items()})
            numerical[int(row["mask"], 16)] = row["weight"]
        exponent = sum(int(row["exponent"])*row["weight"] for row, _ in selected) % GROUP
        require(field_product(equation, field) == left and gcd(exponent, GROUP) == 1 and
                field_product(numerical, field) == polynomial(2).pow_mod(exponent, field),
                "simultaneous first-round product or order differs")
        require(Counter(c.bit_length()-1 for c in equation if c != 10) ==
                {40: 3, 240: 2056, 160: 1028}, "wrong simultaneous first-round degrees")
        count += 1
    require(count >= 1, "missing simultaneous first-round choices")
    print(f"{count} simultaneous first-round alternatives have a primitive numerical factor of weights 6, 6, -4.")


def global_incidence(model, dyadic, backend, jobs, rows, weights, second_lines, sextic, siblings):
    """Rebuild every cubic-bearing parent, replay the final matrices and collect the 44 masks."""
    meta = json.loads(RECEIPT.read_text())["final"]
    ancestors = sorted(p for p in weights if p.bit_length() == 241)
    require(len(ancestors) == 2058, "unexpected set of degree-240 ancestors")
    second = {}
    def expand(group):
        return expansions(dyadic, model, [(p, second_lines[p]) for p in group])
    with ThreadPoolExecutor(jobs) as pool:
        for expanded in pool.map(expand, [ancestors[i:i+8] for i in range(0, len(ancestors), 8)]):
            for p, children in expanded.items():
                require(second.keys().isdisjoint(children), "repeated degree-120 parent")
                second.update({c: weights[p]*e for c, e in children.items()})
    require(len(second) == 2_117_682, "missing cubic-bearing final pencil")
    # The first 1,058,841 labels in the sorted final line archive have degree 80.
    # Their descendants have binary degrees dividing 40.
    indices = index_array(LAST, meta["sha256"], 3_176_523)[1_058_841:]
    original_parents = sorted(second)
    former = int(sextic["ancestor_240"], 16)
    old_children = expansions(dyadic, model, [(former, second_lines[former])])[former]
    require(second.keys().isdisjoint(siblings) and int(sextic["source_120"], 16) not in second,
            "new sextic children collide with the old frontier")
    parents = [p for p in original_parents if p not in old_children] + list(siblings)
    lines = dict(zip(original_parents, indices, strict=True))
    for p, (i, e) in siblings.items():
        lines[p] = i
        second[p] = e
    require(len(parents) == 2_117_681, "one solved sextic should leave the cubic-bearing frontier")
    override = {int(r["parent_120"], 16): [int(v, 16) for v in r["matrix"]] for r in rows}
    expected = {(int(r["parent_120"], 16), int(r["cubic_60"], 16), 0, 1, 1, 0) for r in rows}
    with TemporaryDirectory() as temp:
        mask_file = Path(temp)/"masks.txt"
        mask_file.write_text("".join(f"{c}\n" for c in sorted(e[1] for e in expected)))
        def screen(start):
            requests = []
            for p in parents[start:start+4096]:
                number = lines[p]
                require(number > 0, "unexpected unindexed degree-120 pencil")
                if p in override:
                    requests.append(" ".join(map(str, (p, 0, second[p], *override[p]))))
                else:
                    requests.append(f"{p} {number} {second[p]}")
            result = subprocess.run([backend, mask_file], text=True, input="\n".join(requests)+"\n",
                                    check=True, capture_output=True)
            return [tuple(map(int, l.split())) for l in result.stdout.splitlines()]
        observed = []
        with ThreadPoolExecutor(jobs) as pool:
            for batch in pool.map(screen, range(0, len(parents), 4096)):
                observed.extend(batch)
    require(len(observed) == len(expected) and set(observed) == expected,
            "unexpected signed intersection on the entire Product frontier")
    print("Exactly 44 simple source occurrences and zero compact occurrences in all final pencils.")


def updated_denominator(meta, model, dyadic, incidence, jobs, base):
    data = meta["denominator"]
    mask = int(data["mask"], 16)
    row = next(r for r in meta["initial"] if r["j"] == 80 and int(r["mask"], 16) == mask)
    first = initial_pencil(row, model, dyadic, base)
    require(first.pop(mask) == 4, "the first pencil should contribute four copies of the known place")
    first = {p: -e for p, e in first.items()}
    require(Counter((p.bit_length()-1, e) for p, e in first.items()) ==
            {(160, -1): 1024, (160, Q): 4}, "incorrect first-round denominator siblings")
    lines = list(zip(sorted(first), data["second"], strict=True))
    second = {}
    def expand(group):
        return expansions(dyadic, model, group)
    with ThreadPoolExecutor(jobs) as pool:
        for batch in pool.map(expand, [lines[i:i+8] for i in range(0, len(lines), 8)]):
            for p, group in batch.items():
                require(second.keys().isdisjoint(group), "repeated second-level denominator child")
                second.update({c: first[p]*e for c, e in group.items()})
    require(len(second) == 1_057_812 and Counter(second.values()) ==
            {-1: 1_049_600, Q: 8_196, -Q**2: 16}, "incorrect degree-80 denominator frontier")
    indices = index_array(DATA/"degree-1229-product-prescribed-denominator-lines.bin.gz",
                          data["sha256"], len(second))
    labels = sorted(second)
    exceptions = {int(p, 16): [int(v, 16) for v in mat] for p, mat in data["matrices"].items()}
    require({p for p, i in zip(labels, indices, strict=True) if not i} == exceptions.keys(),
            "incorrect number of exceptional denominator matrices")
    observed = []
    with TemporaryDirectory() as temp:
        mask_file = Path(temp)/"mask.txt"
        controls = json.loads(RECEIPT.read_text())["samples"]["80"]["terminals"]
        control_masks = sorted({int(r[2], 16) for r in controls})
        control_lines = sorted({(int(r[0], 16), r[1]) for r in controls})
        mask_file.write_text("".join(f"{v}\n" for v in control_masks))
        result = subprocess.run([incidence, mask_file], input="".join(f"{p} {i} 1\n" for p, i in control_lines),
                                text=True, capture_output=True, check=True)
        detected = {(p, c): a-Q*b for record in result.stdout.splitlines()
                    for p, c, _, _, a, b in [map(int, record.split())]}
        require(detected == {(int(r[0], 16), int(r[2], 16)): r[3] for r in controls} and
                len(detected) == 17, "positive quadratic incidence controls failed")
        mask_file.write_text(f"{mask}\n")
        def screen(start):
            requests = []
            for p, number in zip(labels[start:start+4096], indices[start:start+4096], strict=True):
                fields = [p, number, second[p]]
                if not number:
                    fields.extend(exceptions[p])
                requests.append(" ".join(map(str, fields)))
            result = subprocess.run([incidence, mask_file], text=True, input="\n".join(requests)+"\n",
                                    check=True, capture_output=True)
            return [tuple(map(int, l.split())) for l in result.stdout.splitlines()]
        with ThreadPoolExecutor(jobs) as pool:
            for batch in pool.map(screen, range(0, len(labels), 4096)):
                observed.extend(batch)
    require(sorted(observed) == sorted(tuple(map(int, rec)) for rec in data["further_occurrences"]),
            "incorrect final occurrences of the numerical degree-40 place")
    coefficient = -4*Q**2 + sum(weight*(left-Q*right) for _, c, _, weight, left, right in observed)
    exponent = (int(meta["removed_exponent"]) + coefficient*int(row["exponent"])) % GROUP
    require(coefficient == data["coefficient"] and exponent == int(data["removed_exponent"])
            and gcd(exponent, GROUP) == data["order_index"], "incorrect updated whole-root multiplier")
    # Whole old second-round correction, plus the omitted generic 160-degree source.
    h2 = -167608320 + 80*Q
    h3 = (Q*h2 + Q*(1025-4*Q)*(120*(1025-4*Q) + 40*(-1024+4*Q)) - 60*Q)
    require(h3 == 600917995520 and gcd(exponent+h3*(base[2]+2*base[3]), GROUP) == 1,
            "incorrect denominator correction or combined index")
    print(f"All {len(labels):,} final denominator pencils verified. "
          f"Net known degree-40 coefficient {coefficient} and combined order index {gcd(exponent, GROUP)}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dyadic", type=Path, required=True)
    parser.add_argument("--incidence", type=Path, help="optional full-frontier replay using degree_1229_prescribed_cubic_incidence.cpp")
    parser.add_argument("--updated-denominator", type=Path, help="replay the changed denominator using the same incidence executable")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    row = json.loads(ARCHIVE.read_text())
    rows = [row, *row["additional"]]
    masks = {int(r["cubic_60"], 16) for r in rows}
    require(len(rows) == len(masks) == len({r["parent_120"] for r in rows}) == 44,
            "duplicate prescribed cubic or parent")
    model, _ = read_table()
    field = polynomial(model)
    backend = args.dyadic.resolve()
    base = full_logarithms()
    children, first_weights, second_lines = ancestry(row, model, backend)
    total = Counter()
    for record in rows:
        cubic = int(record["cubic_60"], 16)
        require(cubic.bit_length() == 61 and irreducible(polynomial(cubic)), "invalid cubic norm")
        numerical(record, cubic, field, base)
        total.update(final_pencil(record, model, backend, children))
    require(all(total[c] == 1 for c in masks), "cross-incidence among the selected pencils")
    print("44 canonical full exponents, direct field powers and order indices 1 verified.")
    print("All 44 signed source paths have multiplicity +1, also after merging the 44 selected pencils.")
    sextic = row["sextic"]
    siblings = sextic_pencil(sextic, model, backend, base, first_weights)
    values = {c: 1 for c in masks}
    values[int(sextic["source_120"], 16)] = Q
    exponent = (Q*int(sextic["exponent"]) + sum(int(r["exponent"]) for r in rows)) % GROUP
    require(int(row["removed_exponent"]) == exponent and gcd(exponent, GROUP) == 1 and
            field_product(values, field) == polynomial(2).pow_mod(exponent, field),
            "combined removed value or its order differs")
    correction = 600959897600
    full_offset = (exponent + correction*(base[2]+2*base[3])) % GROUP
    require(gcd(full_offset, GROUP) == 1 and
            field_product(values, field)*polynomial(10).pow_mod(correction, field) % field ==
            polynomial(2).pow_mod(full_offset, field), "numerator multiplier including H1 differs")
    print("The combined numerical product of 45 values has order index 1, also after the H1 correction.")
    all_first_pencils(row["initial"], model, backend, base)
    if args.incidence:
        global_incidence(model, args.dyadic.resolve(), args.incidence.resolve(), args.jobs,
                         rows, first_weights, second_lines, sextic, siblings)
    if args.updated_denominator:
        updated_denominator(row, model, backend, args.updated_denominator.resolve(), args.jobs, base)


if __name__ == "__main__":
    main()
