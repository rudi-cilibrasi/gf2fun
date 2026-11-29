"""Check numerical eliminations in the original degree-80 Product denominator sector.

--power takes a build of census_1229_factor_base.cpp. For --sector supply the packed
incidence executable built from degree_1229_product_quadratic_sector.cpp and --dyadic.
That optional mode uses NumPy and about ten gigabytes of temporary disk space.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from math import gcd
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check_1229_complete_factor_base_logs import native_powers
from check_1229_factor_base_orders import read_table
from check_1229_hermitian_descent import H0, H1, T, binary_factors, coefficient_norm, element
from check_1229_isogeny_logs import pullback
from check_1229_product_cubic_frontier import LAST, RECEIPT, index_array
from check_1229_product_prescribed_cubic import ARCHIVE as PRIMARY, ancestry
from check_1229_seroussi_five_frontier import expansions
from check_1229_three_place_quotients import require
from check_degree_1229 import GROUP
from check_factor_base import DATA, polynomial
from period_coordinate import mask_of

ARCHIVE = DATA/"degree-1229-product-quadratic-sector.json.gz"


def numerical(data, model, power, jobs):
    known = {m: (e, int(value)) for m, e, value in data["terms"]}
    observed = {m: e for m, (e, _) in known.items()}
    require(0x12B not in known and 0x1D7 not in known, "unexpected numerical octic")
    observed.update({0x12B: -5, 0x1D7: -5})
    powers = {m: value for m, (_, value) in known.items()}
    used = set()
    require(len(known) == len(data["terms"]) == 48_225 and
            sum(m.bit_length() != 41 for m in known) == 1_002, "duplicate or missing numerical factor")
    exponent = sum(e*value for e, value in known.values()) % GROUP
    gain = 0
    for a, b, d, row, decrease, num, den, value in data["rows"]:
        require(a in (-1, 0, 1) and len(row) in (2, 3), "unexpected relation")
        factors = Counter()
        if a == -1:
            factors.update({m: k for m, k in binary_factors(polynomial(pullback(b))).items()
                            if m.bit_length()-1 == 40})
        else:
            aa, bb, dd = map(element, (a, b, d))
            compact = (aa*T+bb)*H0+(bb.frobenius(10)*T+dd)*H1
            for factor, k in compact.factor()[1]:
                require(factor.degree() in (1, 2), "unexpected compact factor degree")
                if factor.degree() == 2:
                    factors.update({m: e*k for m, e in binary_factors(coefficient_norm(factor)).items()})
        require(dict(factors) == {m: k for m, k, _ in row}, "wrong quadratic coefficient norms")
        product = polynomial(1)
        coefficient = num*pow(den, -1, GROUP) % GROUP
        before = after = 0
        log = int(value)
        for m, multiplicity, e in row:
            require(m not in used and multiplicity > 0 and (m.bit_length()-1) in (8, 40),
                    "shared or invalid numerical product term")
            used.add(m)
            product *= polynomial(m)**multiplicity
            require(m not in observed or observed[m] == e, "conflicting signed incidence")
            observed[m] = e
            if m in known:
                log -= multiplicity*known[m][1]
            else:
                before += bool(e)
                after += bool((e-coefficient*multiplicity) % GROUP)
        require(before-after == decrease > 0, "wrong support reduction")
        gain += decrease
        product_mask = mask_of(product)
        require(product_mask not in powers, "duplicate product value")
        powers[product_mask] = int(value)
        exponent = (exponent+coefficient*log) % GROUP
    require(len(data["rows"]) == 9_682 and gain == data["gain"] == 14_600 and
            exponent == int(data["exponent"]), "wrong numerical offset or total reduction")
    native_powers(power, model, powers.items(), jobs)
    print(f"{len(known):,} individual and {len(data['rows']):,} product powers verified. "
          f"Known multiplier order index {gcd(exponent, GROUP)}.")
    return observed


def collect(records, observed):
    import numpy as np
    records.sort()
    requested = np.array(sorted(observed), dtype=np.uint64)
    signed = {}
    count = Counter()
    begin = 0
    while begin < len(records):
        end = min(begin+2_000_000, len(records))
        if end < len(records):
            end = int(np.searchsorted(records, np.uint64(((int(records[end-1])>>14)+1) << 14)))
        packed_rows = records[begin:end]
        labels = packed_rows >> 14
        starts = np.r_[0, np.flatnonzero(labels[1:] != labels[:-1])+1]
        source = (packed_rows & 63).astype(np.int64)
        compact = ((packed_rows >> 6) & 63).astype(np.int64)
        tag = ((packed_rows >> 12) & 3).astype(np.intp)
        terms = np.add.reduceat((source-1024*compact)*np.array([-1,1024,-1048576])[tag], starts)
        labels = labels[starts]
        active = labels[terms != 0]
        count["all"] += len(active)
        count["degree40"] += int(np.count_nonzero(active >= 1<<40))
        lo = int(np.searchsorted(requested, labels[0]))
        hi = int(np.searchsorted(requested, labels[-1], side="right"))
        wanted = requested[lo:hi]
        positions = np.searchsorted(labels, wanted)
        for m, where in zip(wanted, positions, strict=True):
            if labels[where] == m:
                signed[int(m)] = int(terms[where])
        begin = end
    return signed, count


def sector(data, model, dyadic, backend, jobs, observed, temp):
    import numpy as np
    first = json.loads(PRIMARY.read_text())
    _, weights, lines = ancestry(first, model, dyadic)
    ancestors = sorted(p for p in weights if p.bit_length() == 161)
    require(len(ancestors) == 1029, "wrong original denominator branch")
    def expand(group):
        return expansions(dyadic, model, [(p, lines[p]) for p in group])
    second = {}
    with ThreadPoolExecutor(jobs) as pool:
        for batch in pool.map(expand, [ancestors[i:i+8] for i in range(0, len(ancestors), 8)]):
            for parent, edges in batch.items():
                require(second.keys().isdisjoint(edges), "repeated degree-80 parent")
                second.update({m: weights[parent]*e for m, e in edges.items()})
    require(len(second) == 1_058_841, "missing terminal parent")
    meta = json.loads(RECEIPT.read_text())["final"]
    indices = index_array(LAST, meta["sha256"], 3_176_523)
    parents = sorted(second)
    exceptions = {int(m, 16): list(map(int, v)) for m, v in meta["matrices"].items()}
    with TemporaryDirectory(dir=temp) as directory:
        root = Path(directory)
        def packed(pos):
            req = [str(model)]
            for p, j in zip(parents[pos:pos+512], indices[pos:pos+min(512, len(parents)-pos)], strict=True):
                req.append(" ".join(map(str, [p, j, second[p], *([] if j else exceptions[p])])))
            path = root/f"{pos}.packed"
            subprocess.run([backend, path], input="\n".join(req)+"\n", text=True, check=True)
            return path
        path = root/"all.packed"
        with path.open("wb") as out, ThreadPoolExecutor(jobs) as pool:
            for fragment in pool.map(packed, range(0, len(parents), 512)):
                with fragment.open("rb") as f:
                    shutil.copyfileobj(f, out)
                fragment.unlink()
        records = np.memmap(path, dtype="<u8", mode="r+")
        require(len(records) == 1_089_547_368, "incorrect raw record count")
        signed, count = collect(records, observed)
        require(all(signed.get(m, 0) == e for m, e in observed.items()),
                "incorrect full-frontier signed coefficient")
        require(count == {"all": 1_068_232_051, "degree40": 1_068_231_047},
                "incorrect collected support")
    print("Original denominator leaves 1,068,169,224 degree-40 unknowns and two octics of weight -5.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--power", required=True, type=Path)
    parser.add_argument("--dyadic", type=Path)
    parser.add_argument("--sector", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--temp-directory", type=Path)
    args = parser.parse_args()
    if args.jobs <= 0 or bool(args.sector) != bool(args.dyadic):
        parser.error("use a positive job count and supply both sector binaries together")
    model, _ = read_table()
    with gzip.open(ARCHIVE, "rt") as f:
        data = json.load(f)
    observed = numerical(data, model, args.power.resolve(), args.jobs)
    if args.sector:
        sector(data, model, args.dyadic.resolve(), args.sector.resolve(), args.jobs, observed, args.temp_directory)


if __name__ == "__main__":
    main()
