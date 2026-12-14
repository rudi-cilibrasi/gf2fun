"""Replay the degree-32 reductions of both degree-256 numerator factors.

Build scripts/check_1229_q256_numerator.cpp with NTL and OpenMP. Pass the
executable as the sole argument. Python requires python-flint.
"""

import argparse
import gzip
import json
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from check_factor_base import DATA, polynomial
from period_coordinate import mask_of


def check_half_field_source(name, rows, modulus):
    examples = {
        "seroussi": (2827, 0x1F07133F8FB4EA84, 0x1F663BDFF, 0x19FF5),
        "product": (6634, 0x04E59F78E9A1E759, 0x181981BCB, 0x1846F),
    }
    index, point_mask, child_mask, label_mask = examples[name]
    parent_mask, weight, image_mask = rows[index]
    parent, image = polynomial(int(parent_mask,16)), polynomial(int(image_mask,16))
    point, child, label = map(polynomial, (point_mask, child_mask, label_mask))
    x = polynomial(2)
    h0, h1 = polynomial(103), polynomial(4)
    gamma = x.pow_mod(1 << 56, parent)
    beta = h0*h1.xgcd(parent)[1] % parent
    gamma_bar, image_bar = (v.pow_mod(1 << 32,parent) for v in (gamma,image))
    image_q = image.pow_mod(256,parent)
    # Reconstruct the image of the specified point by the two ordered triples.
    left = (point+gamma)*(beta+gamma_bar)*(image_q+image) % parent
    right = (point+gamma_bar)*(beta+gamma)*(image_q+image_bar) % parent
    top, bottom = (left*image_bar+right*image) % parent, left+right
    if weight != 1 or not (top or bottom) or (top*bottom.pow_mod(256,parent)+bottom*top.pow_mod(256,parent)) % parent:
        raise ArithmeticError("the indicated point is absent from the split source")
    if (child.degree() != 32 or child.factor()[1] != [(child,1)]
            or child.compose_mod(point,parent)):
        raise ArithmeticError("incorrect degree-32 source factor")
    value = h0*h1.xgcd(child)[1] % child
    if label.degree() != 16 or label.factor()[1] != [(label,1)] or label.compose_mod(value,child):
        raise ArithmeticError("the point does not have the stated half-field image")
    fibre = polynomial(1)
    for j in reversed(range(label.degree())):
        fibre = fibre*h0 + int(label[j])*h1**(label.degree()-j)
    factors = fibre.factor()[1]
    if (child,1) not in factors or sorted((p.degree(),e) for p,e in factors) != [(16,1)]*4+[(32,1)]:
        raise ArithmeticError("the half-field fibre does not isolate the source factor")
    if fibre.pow_mod(256,modulus) != x.pow_mod(512*16,modulus)*label % modulus:
        raise ArithmeticError("the half-field fibre identity failed in the original field")


ORIGINAL_EXPANSIONS = {
    "product": ((20116468, 18680172, 221363, 11921178624), {8: 1, 16: 281, 32: 18458527}),
    "seroussi": ((20164828, 18722802, 226423, 8650637312), {16: 317, 32: 18496062}),
}

UNTRAPPED_EXPANSIONS = {
    "product": ((20134148, 18695519, 223045, 11932696576), {8: 1, 16: 282, 32: 18472191}),
    "seroussi": ((20183548, 18739087, 228409, 8657879040), {16: 317, 32: 18510361}),
}


def apply_replacements(rows, records, count):
    changes = {}
    for record in records:
        if len(record) not in (2, 3) or record[0] in changes:
            raise ValueError("invalid or repeated replacement witness")
        changes[record[0]] = record[1:]
    if len(changes) != count:
        raise ValueError("incorrect number of replacement rows")
    patched = []
    for row in rows:
        if row[0] in changes:
            images = changes.pop(row[0])
            if images == row[2:]:
                raise ValueError("replacement is identical to the original row")
            row = row[:2] + images
        patched.append(row)
    if changes:
        raise ValueError("replacement refers to an unknown degree-64 parent")
    return patched


def check_expansion(name, report, occurrences, requirements):
    summary, degrees, trapped = None, {}, []
    for line in report.splitlines():
        kind, *values = line.split()
        fields = tuple(map(int, values))
        if kind == "summary" and summary is None:
            summary = fields
        elif kind == "degree" and len(fields) == 2 and fields[0] not in degrees:
            degrees[fields[0]] = fields[1]
        elif kind == "trap" and len(fields) == 3:
            trapped.append([format(fields[0],"x"),fields[1],fields[2]])
        else:
            raise ValueError("invalid expansion report")
    if (summary, degrees) != requirements[name] or trapped != occurrences:
        raise ArithmeticError("incorrect expanded numerator or trapped exponents")
    print(f"{name} expanded to {degrees[32]:,} distinct degree-32 factors. "
          f"Verified {sum(n for _,_,n in trapped)} raw half-field occurrences "
          f"and {sum(e != 0 for _,e,_ in trapped)} nonzero half-field inputs.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path)
    parser.add_argument("--labels", type=Path, help="also save degree-32 masks and exponents in this directory")
    parser.add_argument("--expand", action="store_true", help="multiply both full degree-32 products and check the trapped exponents")
    parser.add_argument("--avoid-half-field", action="store_true",
                        help="apply the replacement rows and verify zero raw half-field occurrences in both full products")
    args = parser.parse_args()
    expand = args.expand or args.avoid_half_field or args.labels is not None
    if expand:
        from check_1229_q256_cubic_cover import half_field_inputs
        trapped = sorted(mask_of(h) for h, _, _, _ in half_field_inputs())
        if len(trapped) != 2080 or len(set(trapped)) != len(trapped):
            raise ArithmeticError("incorrect half-field input census")
        if args.avoid_half_field:
            with gzip.open(DATA / "degree-1229-q256-numerator-replacements.json.gz", "rt") as stream:
                replacements = json.load(stream)
            if set(replacements) != {"product", "seroussi"}:
                raise ValueError("missing numerator replacements")
            occurrences = {"product": [], "seroussi": []}
            requirements = UNTRAPPED_EXPANSIONS
        else:
            with gzip.open(DATA / "degree-1229-q256-numerator-traps.json.gz", "rt") as stream:
                occurrences = json.load(stream)
            requirements = ORIGINAL_EXPANSIONS
    model, = (m for m in json.loads((DATA / "degree-1229-frobenius-models.json").read_text()) if m["q"] == 256)
    modulus = polynomial(int(model["modulus_hex"], 16))
    with gzip.open(DATA / "degree-1229-q256-dyadic.json.gz", "rt") as stream:
        ratios = json.load(stream)
    with gzip.open(DATA / "degree-1229-q256-numerator-descent.json.gz", "rt") as stream:
        branches = json.load(stream)
    taps = {"product": (27, 50, 77), "seroussi": (2, 6, 15)}
    expected = {"product": (60445, 8199), "seroussi": (60259, 8385)}
    if args.avoid_half_field:
        expected = {"product": (60377, 8267), "seroussi": (60187, 8457)}
    if set(branches) != set(taps):
        raise ValueError("missing numerator branch")
    all_labels = set()
    for name, rows in branches.items():
        check_half_field_source(name, rows, modulus)
        if args.avoid_half_field:
            rows = apply_replacements(rows, replacements[name], {"product": 289, "seroussi": 314}[name])
        root = polynomial(int(model["sparse_root_hex"][name], 16))
        if (root.pow_mod(1229, modulus)+sum((root.pow_mod(i, modulus) for i in taps[name]), polynomial(1))) % modulus:
            raise ArithmeticError("incorrect pentanomial root")
        denominator = polynomial(int(ratios[name]["ratio"]["denominator"], 16))
        factors = (root*denominator % modulus).factor()[1]
        if (denominator.degree() != 512 or denominator.factor()[1] != [(denominator, 1)]
                or sorted((p.degree(), e) for p, e in factors) != [(256, 1), (512, 1)]):
            raise ArithmeticError("incorrect three-factor sparse-root quotient")
        numerator, = (p for p, e in factors if p.degree() == 256)
        lines = [f"{mask_of(modulus)} {mask_of(numerator)} {len(rows)}"]
        parents, weights = set(), Counter()
        for row in rows:
            if len(row) not in (3, 4):
                raise ValueError("invalid projective witness")
            parent, weight, image = int(row[0],16), row[1], int(row[2],16)
            repair = int(row[3],16) if len(row) == 4 else 0
            if (parent.bit_length() != 65 or parent in parents or not 0 < image < 2**64
                    or len(row) == 4 and not 0 < repair < 2**64):
                raise ValueError("incorrect witness degree or repeated parent")
            parents.add(parent)
            weights[weight] += 1
            lines.append(f"{parent} {weight} {image} {repair}")
        if weights != {1: 66049, -256: 2570, 65536: 25}:
            raise ArithmeticError("incorrect multiplicities in the original numerator branch")
        with tempfile.TemporaryDirectory() as directory:
            report = Path(directory) / "expansion"
            command = [args.backend.resolve()]
            if expand:
                command.extend(["--expand", report])
                if args.labels is not None:
                    command.append(args.labels / f"{name}.txt")
                lines.extend(map(str,trapped))
            result = subprocess.run(command, input="\n".join(lines)+"\n", text=True,
                                    stdout=subprocess.PIPE, check=True)
            if expand:
                check_expansion(name, report.read_text(), occurrences[name], requirements)
        first, *remaining = result.stdout.splitlines()
        direct, via_quadratic = map(int, first.split())
        children = set(map(int, remaining))
        if ((direct, via_quadratic) != expected[name] or len(children) != via_quadratic
                or parents & children or all_labels & (parents | children)):
            raise ArithmeticError("incorrect total or repeated degree-64 label")
        all_labels.update(parents | children)
        print(f"{name}: the degree-256 numerator factor reduces to degrees dividing 32 "
              f"with {direct:,} direct splits and {via_quadratic:,} quadratic repairs.", flush=True)
    if len(all_labels) != (154012 if args.avoid_half_field else 153872):
        raise ArithmeticError("incorrect total number of verified degree-64 labels")


if __name__ == "__main__":
    main()
