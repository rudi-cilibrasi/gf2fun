"""Check the finite bounds for split covers and the thirty binary octic incidences."""
from collections import Counter

from check_factor_base import polynomial
from period_coordinate import mask_of


def component_bounds(s):
    q = s*s
    last = s//2+1
    for d in range(2, last+1):
        forced = q*d-4*(d-1)
        for c in range(1,d):
            if d == last and c == 1:
                continue
            if (q+1)*c+2*s*(d-c)**2 >= forced:
                raise ArithmeticError("component count does not force complete splitting")
    genus = (last-1)**2
    forced = q*last-4*(last-1)
    if not ((q+1)+2*s*(genus-2) < forced
            and (s-1)**2 < 4*(genus-1) and 2*genus < q-s
            and q-2+2*s*(genus-1) < forced
            and q-2+2*s*genus < q*last):
        raise ArithmeticError("endpoint genus bounds failed")
    return [d for d in range(1,last+1)
            if d&(d-1) == 0 or (q-1)%d == 0 or (q+1)%d == 0]


def moore_rank(f):
    x = polynomial(2)
    value = polynomial(37)*polynomial(10).xgcd(f)[1] % f
    omega = next(polynomial(a) for a in range(256)
                 if polynomial(a).pow_mod(4,f)+polynomial(a) == 1)
    columns = [polynomial(1),x*value % f,x+value,
               (omega*value+omega.pow_mod(4,f)*x) % f]
    rows = [[v.pow_mod(4**j,f) for v in columns] for j in range(4)]
    rank, determinant = 0, polynomial(1)
    for i in range(4):
        pivot = next((j for j in range(rank,4) if rows[j][i]),None)
        if pivot is None:
            continue
        rows[rank],rows[pivot] = rows[pivot],rows[rank]
        p = rows[rank][i]
        determinant = determinant*p % f
        for j in range(rank+1,4):
            multiple = rows[j][i]*p.xgcd(f)[1] % f
            rows[j] = [(a+multiple*b) % f for a,b in zip(rows[j],rows[rank])]
        rank += 1
    return rank, mask_of(omega), mask_of(determinant) if rank == 4 else 0


def check():
    for s in (16,32,64):
        print(f"q={s*s}, split-cover degrees through {s//2+1}: {component_bounds(s)}")
    if component_bounds(32) != [1,2,3,4,5,8,11,16]:
        raise ArithmeticError("incorrect degree list over F1024")
    ranks = Counter()
    for mask in range(256,512):
        f = polynomial(mask)
        if f.factor()[1] != [(f,1)]:
            continue
        result = moore_rank(f)
        ranks[result[0]] += 1
        if mask == 0x15F and result != (4,0x84,0x1a):
            raise ArithmeticError("incorrect Moore determinant at the pentanomial descent input")
    if ranks != {3:7,4:23}:
        raise ArithmeticError("incorrect binary octic rank census")
    print("23 octics have full rank, including mask 15f with Moore determinant 1a.")


if __name__ == "__main__":
    check()
