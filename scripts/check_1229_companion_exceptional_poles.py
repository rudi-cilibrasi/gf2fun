"""Verify the exceptional-pole formula for the two searches and its 257-pole control."""
import json

from check_1229_cubic_constant_descent import coefficient_norm, field_context, map_polynomials
from check_factor_base import DATA, polynomial


def encode(value):
    return sum(int(v) << j for j, v in enumerate(value.to_list()))


def binary_rank(values):
    pivots = {}
    for v in values:
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def main():
    data = json.loads((DATA / "degree-1229-companion-exceptional-poles.json").read_text())
    field, ring = field_context(24, 0x100001B)
    t = ring.gen()
    h0, h1 = map_polynomials(t)
    q = 256

    def el(n):
        return field([(n >> i) & 1 for i in range(24)])

    basis = [el(1 << i) for i in range(24)]
    subfield = [v for v, _ in (t**q + t).roots()]
    cases = []
    for n in (61, 87):
        rows = data["fields"][str(n)]
        if len(rows) != n:
            raise ArithmeticError("wrong number of scheduled labels")
        cases.extend((row, False) for row in rows)
    cases.append((data["control"], True))
    if len({r[0] for r, _ in cases}) != len(cases):
        raise ArithmeticError("duplicate input")
    checked = 0
    for row, control in cases:
        label, c, l = int(row[0], 16), el(row[1]), el(row[2])
        Q = t*t + l*t + c
        if not Q.is_irreducible() or coefficient_norm(Q, 24) != polynomial(label):
            raise ArithmeticError("incorrect quadratic input or binary norm")
        beta, gamma = h0*h1.inverse_mod(Q) % Q, t.pow_mod(q*q, Q)

        def trace_norm(v):
            return v[1]*l, v[0]**2 + l*v[0]*v[1] + c*v[1]**2

        b, nb = trace_norm(beta)
        g, ng = trace_norm(gamma)
        if b.is_zero() or g.is_zero() or b == g:
            raise ArithmeticError("nongeneric input")
        p = ((b*ng + g*nb)/(b + g)).frobenius(23)
        u = (p*p + b*p + nb)/b
        f = (beta + p + u)/b + 1
        invariant = (gamma + p + u)/g + 1 + f.pow_mod(q*q, Q)
        if invariant.degree() > 0:
            raise ArithmeticError("invariant outside the cubic constant field")
        invariant = invariant[0]
        trace = invariant + invariant.frobenius(8) + invariant.frobenius(16)
        poles = [p]
        if trace.is_zero():
            for v in subfield:
                z = invariant.frobenius(16) + v
                if z + z.frobenius(16) != invariant:
                    raise ArithmeticError("wrong additive preimage")
                poles.append(None if z.is_zero() else p + u/z.frobenius(23))
        packed = {None if v is None else encode(v) for v in poles}
        if len(packed) != (257 if control else 1) or (not control and encode(p) != row[3]):
            raise ArithmeticError("incorrect exceptional poles")

        def dimension(pole):
            if pole is None:
                x, y = t, beta
            else:
                x = (t + pole.frobenius(8)).inverse_mod(Q)
                y = (beta + pole).inverse_mod(Q)
            vectors = []
            for a, b0 in ((x, y), (x*x % Q, y*y % Q)):
                for v in basis:
                    term = a*v.frobenius(8) + b0*v
                    constant = term[0]
                    rel = constant + constant.frobenius(8) + constant.frobenius(16)
                    vectors.append(encode(term[1]) | (encode(rel) << 24))
            return 48 - binary_rank(vectors)

        for v in poles:
            if dimension(v) != 24:
                raise ArithmeticError("predicted rank-three kernel failed")
            checked += 1
        ordinary = next(i for i in range(512) if i not in packed)
        if dimension(el(ordinary)) != 16:
            raise ArithmeticError("ordinary kernel control failed")
    print(f"Verified {checked} exceptional projective poles and {len(cases)} ordinary controls.")
    print("Each of the 148 scheduled labels has one exceptional pole. The additional label has 257.")


if __name__ == "__main__":
    main()
