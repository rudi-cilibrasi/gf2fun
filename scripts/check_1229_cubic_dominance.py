"""Check dominant cubic and quartic equations in the (6,246) model.

The full run needs python-flint, SymPy, NumPy and a C++17 compiler with OpenMP.
Use --bounds for the determinant arithmetic alone. The two earlier incidence
counts are verified separately by check_1229_cubic_planes.py and
check_1229_cubic_secants.py.
"""
import argparse
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

Q = 1024
N = (Q**3-Q)//3
HIST = [179308894, 89384312, 44654983, 22304483, 11141853, 5565225,
        2777515, 1388882, 695340, 346910, 172757, 86279, 43051, 21601,
        10791, 5431, 2612, 1340, 659, 333, 153, 104, 54, 18, 10, 6, 2, 1, 1, 0]


def bounds():
    # Chandler, Sin and Xiang, Theorem 3.3 for lines of PG(2,1024).
    mult = [1]+[0]*10
    for t in product((1, 2), repeat=10):
        mult[t.count(1)] += prod(comb(3, 2*y-x) for x, y in zip(t, t[1:]+t[:1]))
    assert sum(mult) == Q*Q+Q+1
    assert mult[:3] == [59050, 65610, 91125]
    # Delete the extra unit invariant from the line at infinity (Theorem 8.2).
    mult[0] -= 1
    planes, secants = 241048940, 348229556
    twos = 3*planes-1022*sum((3-i)*mult[i] for i in range(3))
    assert twos == 314865996
    exceptional = Q*(Q+1)//2
    for weight, cost in [(363, 4252), (683, 4710), (Q*Q+683, 10001)]:
        assert weight**1000 < 2**(2*cost)
    cost = 4252*(secants-exceptional)+4710*exceptional+10001*(N-secants)-1000*twos
    rank = N-cost//68000
    free = (cost+941999)//942000
    print("2-adic valuation at least", twos, "odd part log2 below", cost, "/ 1000")
    print("prime rank, exponent bound", rank, free)
    assert (rank, free) == (339341592, 1340655)
    return cost


def kernel(columns, height):
    """Nullspace of a list of polynomial columns in the coefficient basis."""
    matrix = [[p[i] for p in columns] for i in range(height)]
    pivots = []
    for j in range(len(columns)):
        k = len(pivots)
        i = next((i for i in range(k, height) if matrix[i][j] != 0), None)
        if i is None:
            continue
        matrix[i], matrix[k] = matrix[k], matrix[i]
        matrix[k] = [a/matrix[k][j] for a in matrix[k]]
        for i in range(height):
            if i != k:
                matrix[i] = [a+matrix[i][j]*b for a, b in zip(matrix[i], matrix[k])]
        pivots.append(j)
    for j in range(len(columns)):
        if j not in pivots:
            v = [columns[0][0]*0]*len(columns)
            v[j] += 1
            for i, k in enumerate(pivots):
                v[k] = matrix[i][j]
            yield v


def construct(p, z, h, u, U, sc):
    ring = p.context()
    x = ring.gen()
    d = p.degree()

    def pull(f):
        return sum((f[i]*u**i*h**(d-i) for i in range(d+1)), ring.zero())

    def compact(a, b):
        return a*pull(b)+b*pull(a)

    if d == 4:
        H = [U, U*x, U*x*x]
        base = [compact(a, b) % p for a, b in combinations(H, 2)]
        assert not list(kernel(base, 4))
        # Left null vector of the first three columns.
        dual, = kernel([ring([f[i] for f in base]) for i in range(4)], 3)

        def test(a, b):
            f = compact(a, b) % p
            return sum((v*f[i] for i, v in enumerate(dual)), sc[0])

        coords = next(kernel([ring([test(a, ring.one()), test(a, x)]) for a in H], 2))
        A = sum((a*v for a, v in zip(H, coords)), ring.zero())
        # A second kernel vector independent of A gives the desired pencil.
        basis = [ring.one(), x, x*x, x**3, x**4]
        for v in kernel([compact(A, b) % p for b in basis], 4):
            D = ring(v)
            if not compact(A, D).is_zero():
                return A, D, compact(A, D)
        raise AssertionError("no quartic pencil")
    assert d == 3
    basis = [ring.one(), x, x*x, x**3]
    quotient = [divmod(compact(a, b), x*h+u) for a, b in combinations(basis, 2)]
    assert all(r.is_zero() for _, r in quotient)
    mod = p*(x+z)
    vec = list(kernel([f % mod for f, _ in quotient], 4))
    assert len(vec) == 2
    for t in [None, *sc]:
        v = vec[1] if t is None else [a+t*b for a, b in zip(*vec)]
        if v[0]*v[5]+v[1]*v[4]+v[2]*v[3] != 0:
            continue
        mat = [[sc[0]]*4 for _ in range(4)]
        for (i, j), value in zip(combinations(range(4), 2), v):
            mat[i][j] = mat[j][i] = value
        i, j = next((i, j) for i, j in combinations(range(4), 2) if mat[i][j] != 0)
        A, D = ring(mat[i]), ring(mat[j])
        return A, D, compact(A, D)
    raise AssertionError("no cubic pencil")


def verify():
    from check_1229_seroussi_large_places import read_model, unpack
    from check_degree_1229 import COFACTOR
    assert COFACTOR > 2**942
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"census"
        run(["g++", "-O3", "-std=c++17", "-fopenmp", "-march=native",
             Path(__file__).with_suffix(".cpp"), "-o", exe], check=True)
        assert list(map(int, check_output([exe]).split())) == HIST
        assert sum(HIST) == N
    _, field, sc, _, _ = read_model()
    ring = field.context()
    x, u = ring.gen(), sc[6]
    h = x*x+x+sc[246]
    U = (x+sc[713])*(x+sc[879])
    assert u == sc[713]*h(sc[879]) == sc[879]*h(sc[713])
    W = x*h+u
    assert W(sc[569]) == 0
    samples = [(ring([sc[c], sc[b], sc[a], sc[1]]), sc[z])
               for a, b, c, z in [(131,333,476,27), (494,112,964,28)]]
    samples += [(unpack(mask, ring, sc), None) for mask in
                (0x1dbaebb2480, 0x15ecd36ba05, 0x1001b86e79f, 0x1000012566a, 0x1000061ddc1)]
    for p, z in samples:
        assert p.is_irreducible()
        A, D, J = construct(p, z, h, u, U, sc)
        d = p.degree()
        residual, rem = divmod(J, W*p*(U if d == 4 else x+z))
        assert rem.is_zero() and 0 <= residual.degree() < d
        value, weight = D, int(D.degree() == d and D.is_irreducible())
        for t in sc:
            member = A+t*D
            value = value*member % field
            weight += int(member.degree() == d and member.is_irreducible())
        assert J.pow_mod(Q, field) == h.pow_mod(d*Q, field)*value % field
        assert weight <= Q+1-(Q+d)//d
        print("degree, source weight", d, weight)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bounds", action="store_true")
    bounds()
    if not parser.parse_args().bounds:
        verify()
