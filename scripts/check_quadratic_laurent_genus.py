"""Independently reduce Y²+(1+T^d)Y+T^s+T^t over the algebraic closure of F2.

Default census: 1 <= d <= 32 and -64 <= s < t <= 2d+64, same parity,
excluding triples all divisible by two. Requires python-flint. --case
accepts arbitrary s<t and also reports the positive genus or disconnection.
"""
import argparse
from dataclasses import dataclass

from flint import nmod_poly


X = nmod_poly([0,1],2)
ONE = nmod_poly([1],2)


def mask(poly):
    return sum(int(c)<<i for i,c in enumerate(poly))


@dataclass
class Place:
    polynomial: nmod_poly
    powers: list
    inverse_unit: nmod_poly
    offset: int

    @property
    def degree(self):
        return self.polynomial.degree()

    @property
    def order(self):
        return len(self.powers)-1


class Reduction:
    """Additive coordinates for the odd principal parts at every pole."""

    def __init__(self, d, lower):
        # Simultaneously put all T^e/(1+T^d)^2 on one denominator.
        self.lower = min(0,lower)
        denominator = (1+X**d)**2
        factors = denominator.factor()[1]
        if self.lower < 0:
            factors = [(X,-self.lower),*factors]
        self.denominator = X**(-self.lower)*denominator
        self.places = []
        self.simple_bits = 0
        offset = 0
        for p,m in factors:
            powers = [ONE]
            for _ in range(m):
                powers.append(powers[-1]*p)
            unit = self.denominator//powers[-1]
            gcd,inverse,_ = unit.xgcd(powers[-1])
            if gcd != 1:
                raise ArithmeticError("nonunit local denominator")
            self.places.append(Place(p,powers,inverse,offset))
            if p.degree() == 1:
                self.simple_bits |= 1<<offset
            offset += ((m+1)//2)*p.degree()
        self.infinity = offset
        self.simple_bits |= 1<<offset

    def monomial(self, e):
        numerator = X**(e-self.lower)
        result = 0
        for place in self.places:
            p = place.polynomial
            reduced_modulus = place.powers[-1]
            local = (numerator*place.inverse_unit)%reduced_modulus
            for j in range(place.order,0,-1):
                leading = local%p
                if j%2:
                    # Record the chosen polynomial representative of this
                    # odd pole's coefficient. Lower orders are still reduced.
                    pos = place.offset+((j-1)//2)*place.degree
                    result |= mask(leading)<<pos
                    local = (local-leading)//p
                else:
                    # Modulo the residue field, a² is the leading term.
                    # Subtract (a/p^(j/2))² + a/p^(j/2) and descend one slot.
                    a = leading.pow_mod(1<<(place.degree-1),p)
                    local = (local-a*a-a*place.powers[j//2])//p
        polynomial_part = mask(numerator//self.denominator)
        while polynomial_part >= 2:
            j = polynomial_part.bit_length()-1
            polynomial_part ^= 1<<j
            if j%2:
                result ^= 1<<(self.infinity+(j-1)//2)
            else:
                polynomial_part ^= 1<<(j//2)
        return result

    def genus_zero(self, reduced):
        return reduced.bit_count() == 1 and bool(reduced & self.simple_bits)

    def different_degree(self, reduced):
        total = 0
        for place in self.places:
            width = ((place.order+1)//2)*place.degree
            local = (reduced>>place.offset) & ((1<<width)-1)
            if local:
                j = 1+2*((local.bit_length()-1)//place.degree)
                total += (j+1)*place.degree
        infinity = reduced>>self.infinity
        if infinity:
            total += 2*infinity.bit_length()
        return total


def predicted(d,s,t):
    if t-s == 2*d and abs(s).bit_count() == 1:
        return True
    if s%2:
        return d in (2,3) and (s,t) in ((-1,1),(2*d-1,2*d+1))
    if d == 1:
        return (s,t) in ((0,4),(-2,2),(-2,6),(-4,4))
    return d == 3 and (s,t) in ((-8,10),(-4,14))


def census(dmax, radius):
    checked = connected_zero = disconnected = 0
    for d in range(1,dmax+1):
        lower,upper = -radius,2*d+radius
        reducer = Reduction(d,lower)
        mono = {s: reducer.monomial(s) for s in range(lower,upper+1)}
        for s in range(lower,upper):
            if d%2 == s%2 == 0:
                continue
            for t in range(s+2,upper+1,2):
                reduced = mono[s]^mono[t]
                observed = reducer.genus_zero(reduced)
                if observed != predicted(d,s,t):
                    raise ArithmeticError(f"Incorrect prediction at {(d,s,t)}")
                checked += 1
                connected_zero += observed
                disconnected += reduced == 0
    print(f"d <= {dmax}, -{radius} <= s < t <= 2d+{radius}.")
    print(f"Checked {checked:,} normalized same-parity curves, including "
          f"{connected_zero:,} geometrically connected genus-zero curves and "
          f"{disconnected:,} geometrically disconnected curves.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dmax", type=int, default=32)
    parser.add_argument("--radius", type=int, default=64)
    parser.add_argument("--case", type=int, nargs=3, metavar=("D","S","T"))
    args = parser.parse_args()
    if args.case:
        d,s,t = args.case
        if not 0 < d or not s < t:
            parser.error("need d>0 and s<t")
        reducer = Reduction(d,s)
        reduced = reducer.monomial(s)^reducer.monomial(t)
        diff = reducer.different_degree(reduced)
        if (diff == 2) != reducer.genus_zero(reduced):
            raise ArithmeticError("inconsistent local conductor")
        if diff == 0:
            print("Geometrically disconnected (unramified Artin–Schreier class).")
        else:
            print(f"Geometrically connected, different degree {diff}, genus {(diff-2)//2}.")
    else:
        if args.dmax < 1 or args.radius < 0:
            parser.error("need dmax>0 and radius>=0")
        census(args.dmax,args.radius)


if __name__ == "__main__":
    main()
