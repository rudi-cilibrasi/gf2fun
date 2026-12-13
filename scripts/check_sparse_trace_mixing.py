"""Check the exact five-thirds threshold in all prime degrees through a million."""

from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from check_sparse_trace_spacing import split


def check_variance():
    """Check the grouped Fourier norm before any asymptotic bounds."""
    from cmath import exp, pi
    from math import gcd, isclose

    for r in range(3, 256, 2):
        group = [1]
        while (a := 2 * group[-1] % r) != 1:
            group.append(a)
        n = len(group)
        x = (n - 1) // 2
        counts = [sum(1 <= h*j % r <= x for h in group) for j in range(r)]
        variance = sum((count - n*x/r)**2 for count in counts) / r
        # Each distinct frequency orbit has size u, stabilizer size n/u.
        seen = {0}
        norm = 0.0
        roots = [exp(2j*pi*j/r) for j in range(r)]
        for frequency in range(1, r):
            if frequency in seen:
                continue
            orbit = {frequency*h % r for h in group}
            seen.update(orbit)
            q = r // gcd(r, frequency)
            u = len({h % q for h in group})
            assert len(orbit) == u and n % u == 0
            coeff = sum(roots[a*j % r] for a in orbit for j in range(1, x+1))
            norm += u * (n//u)**2 * abs(coeff/r)**2
        assert isclose(variance, norm, rel_tol=1e-9, abs_tol=1e-9)


def possible(n, r):
    k = (r - 1) // n
    # Coset multiplication becomes addition of indices mod k.
    for g in range(2, r):
        root = pow(g, n, r)
        labels = {pow(root, i, r): i for i in range(k)}
        if len(labels) == k:
            break
    assert len(labels) == k and labels[r - 1] == k // 2
    taps = range(1, (n - 1) // 2 + 1, 2)
    indices = [labels[pow(j, n, r)] for j in taps]
    unseen = set(range(k)) - set(indices)
    # A final odd a beyond the prefix also tests the all-zero prefix.
    for a in range(1, n // 2 + 3, 2):
        ones = set(indices[a // 2::a])
        if any(i in ones and j % a for j, i in zip(taps, indices)):
            continue
        # For a=1 check the complement, whose correlation is identical.
        allowed = unseen if a == 1 else ones | unseen
        if len(allowed) * (len(allowed) - 1) < k - 2:
            continue
        differences = {(i - j) % k for i in allowed for j in allowed}
        if len(differences | {k // 2}) == k:
            return True
    return False


def census():
    with TemporaryDirectory() as tmp:
        source = Path(__file__).with_suffix(".cpp")
        binary = Path(tmp) / "mixing"
        run(["g++", "-std=c++17", "-O3", "-fopenmp", str(source), "-o", str(binary)],
            check=True)
        header, *rows = check_output([str(binary)], text=True).splitlines()
    assert header == ("78497 degrees, 227158787 tests, 34239 orders, "
                      "34187 by mixing, 1 by full coverage")
    print(header)
    candidates = [tuple(map(int, row.split())) for row in rows]
    assert len(candidates) == 51
    left = [(n, r) for n, r in candidates if possible(n, r)]
    assert left == [(11, 23), (29, 233), (43, 431)]
    for n, r in left:
        weights = sorted(f.bit_count() for f in split(r, n))
        assert min(weights) > 5
        print(n, r, weights)


if __name__ == "__main__":
    check_variance()
    census()
