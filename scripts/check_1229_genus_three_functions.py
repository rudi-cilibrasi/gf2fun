"""Verify the coordinate power factorization and evaluate it at seven sparse places."""

from itertools import permutations
from math import gcd, prod

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_1229_genus_three_pencils import COLUMNS, evaluate, read_pencils, require
from check_degree_1229 import GROUP, KNOWN, N, PRIMES


def determinant(matrix, ring):
    return sum((prod((row[j] for row, j in zip(matrix, p)), start=ring.one())
                for p in permutations(range(4))), ring.zero())


def multiply(a, b, relation):
    zero = relation[0]*0
    coeffs = [zero]*7
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            coeffs[i+j] += u*v
    for j in range(6, 3, -1):
        for i, c in enumerate(relation[:4]):
            coeffs[j-4+i] += c*coeffs[j]
    return coeffs[:4]


def quotient(ring, relation, numerator, denominator):
    # The columns are denominator times the basis 1,Y,Y²,Y³.
    columns = [denominator]
    for _ in range(3):
        previous = columns[-1]
        columns.append([a+previous[3]*b for a, b in zip([ring.zero(), *previous[:3]], relation)])
    det = determinant(columns, ring)
    values = []
    for j in range(4):
        replaced = columns.copy()
        replaced[j] = numerator
        polynomial, remainder = divmod(determinant(replaced, ring), det)
        require(not remainder and polynomial.degree()+j <= 616, "inexact quadratic-place section")
        values.append(polynomial)
    require(multiply(values, denominator, relation) == numerator, "incorrect section product")
    return values


def in_chart(raw, degree, ring, constants, chart, center):
    x = ring.gen()
    cols = [ring.zero() for _ in range(degree+1 if chart == "swap" else len(raw))]
    for j, col in enumerate(raw):
        for i, value in enumerate(col):
            if not int(value):
                continue
            a, b = i, j
            if chart == "infinity":
                a = degree-i-j
            elif chart == "swap":
                a, b = j, i
            cols[b] += x**a*constants[int(value)]
    if center:
        cols = [p.compose(x+constants[center]) for p in cols]
    return cols


def local_zero(raw, degree, chart, center, ordinate, multiplicity, ring, constants):
    curve = in_chart(COLUMNS, 4, ring, constants, chart, center)
    section = in_chart(raw, degree, ring, constants, chart, center)
    def value(cols, w, precision):
        ans = ring.zero()
        for c in reversed(cols):
            ans = (ans*w+c).truncate(precision)
        return ans
    derivative = [c if j % 2 else ring.zero() for j, c in enumerate(curve) if j]
    w = ring([constants[ordinate]])
    require(value(curve, w, 1).is_zero() and not value(derivative, w, 1).is_zero(),
            "invalid smooth chart")
    precision = 1
    while precision < multiplicity:
        precision = min(2*precision, multiplicity)
        correction = value(curve, w, precision)*value(derivative, w, precision).inverse_series_trunc(precision)
        w = (w+correction).truncate(precision)
    require(value(curve, w, precision).is_zero() and value(section, w, precision).is_zero(),
            "incorrect order of vanishing")


def check():
    record = read_pencils()
    raw = record["coordinate_sections"]
    base = fmpz_mod_poly_ctx(2)
    small = fq_default_ctx(modulus=base([1, 1, 0, 1]), var="z")
    constants = [small([i >> j & 1 for j in range(3)]) for i in range(8)]
    ring = fq_default_poly_ctx(small)
    def decode(codes):
        return [ring([constants[int(a)] for a in col]) for col in codes]
    relation = decode(COLUMNS)
    x = ring.gen()
    quadratic = x**2+constants[4]*x+constants[6]
    zero_fibre = ring([p[0] for p in relation])
    infinity_fibre = ring([p[4-j] for j, p in enumerate(relation)])
    require(quadratic.is_irreducible() and
            zero_fibre == (x+constants[2])*(x+constants[5])*quadratic and
            infinity_fibre == (x+constants[3])*(x+constants[4])*quadratic,
            "incorrect rational or quadratic places above zero and infinity")
    require(gcd(3*N, GROUP) == 1, "the triple product exponent must preserve order")
    residual = (("finite", 5, 3), ("swap", 1, 6), ("infinity", 0, 3))
    for name, degree in (("cubic", 3), ("zero_2", 308), ("zero_5", 308),
                         ("infinity_3", 308), ("infinity_4", 308)):
        form = decode(raw[name])
        require(len(form) == 4 and any(form) and
                all(p.degree()+j <= degree for j, p in enumerate(form)),
                f"invalid degree-{degree} section {name}")
    for place in residual:
        local_zero(raw["cubic"], 3, *place, 4, ring, constants)
    for name, chart, ordinate in (("zero_2", "finite", 2), ("zero_5", "finite", 5),
                                  ("infinity_3", "infinity", 3), ("infinity_4", "infinity", 4)):
        target = (chart, 0, ordinate)
        local_zero(raw[name], 308, *target, N+int(target in residual), ring, constants)
        for place in residual:
            local_zero(raw[name], 308, *place, 1, ring, constants)

    cubic = decode(raw["cubic"])
    sources = [decode(raw["zero_2"]), decode(raw["zero_5"])]
    poles = [decode(raw["infinity_3"]), decode(raw["infinity_4"])]
    sources.append(quotient(ring, relation, [v*x**N for v in cubic],
                            multiply(*sources, relation)))
    poles.append(quotient(ring, relation, cubic, multiply(*poles, relation)))
    # O_1=(1,[2]) is disjoint from all three principal divisors.
    def at_o1(form):
        return sum((c(constants[1])*constants[2]**j for j, c in enumerate(form)), small.zero())
    require(at_o1(relation).is_zero() and all(not at_o1(form).is_zero() for form in [*sources, *poles]),
            "the reciprocity base point misses the curve or a section vanishes there")
    # Coefficient conjugation fixes the binary coordinate X at each sparse place.
    conjugates = {c: c**2 for c in constants}
    def conjugate(v):
        return ring([conjugates[c] for c in v])
    for row in record["pencils"]:
        taps = tuple(row["taps"])
        f = x**N+1+sum((x**a for a in taps), ring.zero())
        w = decode([row["ordinate"]])[0]
        require(not evaluate(relation, w, f) and not evaluate(decode(row["sections"][0]["coefficients"]), w, f),
                "recorded ordinate misses its specified fibre")
        hf = base([int(j in (0, *taps, N)) for j in range(N+1)])
        factors = []
        for source, pole in zip(sources, poles):
            z = evaluate(source, w, f)*evaluate(pole, w, f).inverse_mod(f) % f
            z2 = conjugate(z)
            norm = z*z2*conjugate(z2) % f
            require(all(c == 0 or c == 1 for c in norm), "nonbinary coefficient norm")
            factors.append(base([int(c == 1) for c in norm]))
        require(prod(factors, start=base.one()) % hf == base.gen().pow_mod(3*N, hf),
                "incorrect sparse root order equation")
        signatures = [sum(int(z.pow_mod(GROUP//p, hf) == 1) << j for j, p in enumerate(PRIMES)) for z in factors]
        require(signatures == [0, 0, 0], "a norm fails a known-prime index test")
        require(all(z.pow_mod(KNOWN, hf) != 1 for z in factors), "trivial cofactor projection")
        observed = [sum(int(c) << j for j, c in enumerate(z)) for z in factors]
        require(observed == [int(s, 16) for s in row["norm_hex"]], "incorrect norm values")
        print(taps, "known-prime failure masks", signatures)


if __name__ == "__main__":
    check()
