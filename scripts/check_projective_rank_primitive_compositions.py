"""Check three relative projective constructions and their translates by exact field powers."""
import json
from math import prod

from flint import fmpz, fmpz_mod_poly_ctx, nmod_poly

from check_factor_base import DATA


def main():
    x = nmod_poly([0, 1], 2)
    samples = json.loads((DATA / "projective-rank-primitive-compositions.json").read_text())
    if {(s["rank"], s["degree"]) for s in samples} != {(3, 657), (4, 1755), (5, 682)}:
        raise ArithmeticError("wrong rank or degree")
    for row in samples:
        s = 1 << row["u"]
        d = (s ** row["rank"] - 1) // (s - 1)
        k, tap = row["outer_degree"], row["outer_tap"]
        n = d * k
        order = (1 << n) - 1
        primes = row["primes_with_multiplicity"]
        if n != row["degree"] or prod(primes) != order or not all(fmpz(p).is_prime() for p in set(primes)):
            raise ArithmeticError("invalid factorization")
        h = x ** d + x
        f = h ** k + h ** tap + 1
        weights = []
        for value in (f, f(x + 1)):
            if not fmpz_mod_poly_ctx(2)([int(a) for a in value]).is_irreducible() or x.pow_mod(order, value) != 1:
                raise ArithmeticError(f"field test failed in degree {n}")
            if any(x.pow_mod(order // p, value) == 1 for p in set(primes)):
                raise ArithmeticError(f"prime-index test failed in degree {n}")
            weights.append(sum(int(a) for a in value))
        print(f"Rank {row['rank']}, degree {n}: both primitive, weights {weights}.")


if __name__ == "__main__":
    main()
