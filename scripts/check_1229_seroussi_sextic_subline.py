"""Test every ordinary Fq subline over Fq³ for both actual Seroussi sextics."""

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from check_1229_height_two import binary_polynomial, bits
from check_1229_height_two_norm_pairs import require
from check_1229_height_two_place_halves import absolute_parent
from check_1229_seroussi_large_places import Q, read_model, unpack


def column_space(columns, rhs):
    """Return binary rank and whether the given right-hand side lies in the image."""
    pivots = {}
    for col in columns:
        while col and col.bit_length() in pivots:
            col ^= pivots[col.bit_length()]
        if col:
            pivots[col.bit_length()] = col
    while rhs and rhs.bit_length() in pivots:
        rhs ^= pivots[rhs.bit_length()]
    return len(pivots), rhs == 0


def check(parent, mask):
    modulus = absolute_parent(parent)
    field = fq_default_ctx(
        modulus=binary_polynomial(modulus, fmpz_mod_poly_ctx(2)), var="z"
    )
    ring = fq_default_poly_ctx(field)
    variable = ring.gen()
    alpha = field.gen()

    def at(n, z):
        value = field.zero()
        for j in reversed(range(n.bit_length())):
            value = value * z + ((n >> j) & 1)
        return value

    candidates = (variable**10 + variable**3 + 1).roots()
    (theta,) = [
        z
        for z, _ in candidates
        if sum(
            (at((mask >> (10 * j)) % Q, z) * alpha**j for j in range(7)), field.zero()
        )
        == 0
    ]
    scalars = [at(i, theta) for i in range(Q)]

    def q(z):
        return z.frobenius(10)

    def bar(z):
        return z.frobenius(30)

    gamma = alpha.frobenius(50)
    beta = scalars[6] / (alpha**2 + alpha + scalars[246])

    def invariant(g, b):
        pts = (g, bar(g), b, bar(b))
        require(len({bits(v) for v in pts}) == 4, "cross-ratio points coincide")
        value = (g + b) * (bar(g) + bar(b)) / ((g + bar(g)) * (b + bar(b)))
        require(bar(value) == value, "cross ratio lies outside the cubic field")
        return value

    I = invariant(gamma, beta)
    basis = [alpha**i for i in range(60)]
    B = [t + bar(t) for t in basis]
    D = [t + q(t) for t in basis]
    differences = [bits(t + q(t)) for t in B]

    def problem(I):
        constant = [d * d + I * b * b for b, d in zip(B, D)]
        linear = [d + I * b for b, d in zip(B, D)]

        def test(delta):
            columns = [
                v | (bits(c + delta * l) << 60)
                for v, c, l in zip(differences, constant, linear)
            ]
            return column_space(columns, bits(delta))

        return test

    # Inject the identity projectivity with beta=gamma^q as a control.
    test_control = problem(invariant(gamma, q(gamma)))
    expected = gamma + bar(gamma)
    require(test_control(expected + q(expected))[1], "missed an actual split source")
    test = problem(I)
    require(test(field.zero()) == (50, True), "unexpected zero-direction kernel")
    s = next(t for t in B if q(t) != t)
    a = s + q(s)
    b = a * a
    # The absolute degree of s over Fq is three, so 1,s,s² is a basis.
    require(q(a / b) != a / b, "dependent trace-zero directions")
    directions = [b, *[a + c * b for c in scalars]]
    require(
        all(not test(delta)[1] for delta in directions),
        "found a nonzero soluble direction",
    )
    print(
        f"{mask:#x}: all 1,025 nonzero ordinary subline directions fail; zero-direction kernel dimension 10."
    )


def verify():
    _, ext, sc, _, _ = read_model()
    for mask in (0x15D0ACFBA70138F2, 0x14D254BBB8D376F5):
        check(unpack(mask, ext.context(), sc), mask)


if __name__ == "__main__":
    verify()
