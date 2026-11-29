"""Verify the 104-bit bridge joining the height-two anchor, Gauss period and an actual quartic."""
import argparse
import gzip
import json
import subprocess
from pathlib import Path
from math import gcd, prod

from check_1229_height_two import CERTIFICATE
from check_1229_three_prime_logarithms import check_collision
from check_degree_1229 import GROUP, KNOWN, PRIMES
from check_factor_base import DATA, polynomial


def require(test, explanation):
    if not test:
        raise ArithmeticError(explanation)


def check(backend=None):
    receipt = json.loads((DATA / "degree-1229-height-two-gauss-bridge.json").read_text())
    gauss = json.loads((DATA / "degree-1229-period-cubic-logarithms.json").read_text())
    ordinary = next(row for row in json.loads((DATA / "degree-1229-frobenius-models.json").read_text())
                    if row["q"] == 1024)
    with gzip.open(CERTIFICATE, "rt") as stream:
        model = next(row for row in json.load(stream)["models"] if (row["u"],row["v"]) == (6,246))
    field = polynomial(int(ordinary["modulus_hex"],16))
    group = prod(PRIMES[:3])
    require(group == receipt["modulus"] == gauss["modulus"], "wrong primary component")
    g = polynomial(2)
    base = g.pow_mod(GROUP//group,field)
    require(base.pow_mod(group,field) == 1 and
            all(base.pow_mod(group//p,field) != 1 for p in PRIMES[:3]), "unverified projection order")

    extended = polynomial(int(model["binary_modulus_hex"],16))
    common = polynomial(int(model["certified_generator_hex"],16))
    period = polynomial(int(ordinary["period_hex"],16))
    require(period.compose_mod(common,extended) == polynomial(int(model["period_hex"],16)),
            "the normal basis orientation differs between the fields")
    qlog = gauss["period"]["logarithm"]
    require(base.pow_mod(qlog,field) == period.pow_mod(GROUP//group,field), "incorrect period log")
    coeffs = next(row["p"] for row in json.loads((DATA / "degree-1229-height-two-sparse-pencils.json").read_text())
                  if (row["u"],row["v"],row["root"],row["j"]) == (6,246,"seroussi",643))
    theta = polynomial(int(model["constant_generator_hex"],16))
    extra = json.loads((DATA/"degree-1229-height-two-period-factors.json").read_text())
    prescribed = [("W0",[0,0,1]),("quartic",coeffs)]
    prescribed.extend((r["source"]+"-"+str(r["j"]),r["p"]) for r in extra)
    require(len(prescribed) == 8 and len({name for name,_ in prescribed}) == 8,
            "incorrect height-two input list")
    masks = [int(r["power_basis_hex"],16) for r in receipt["elements"]]
    all_norms = [(mask,cs) for mask,(_,cs) in zip(masks,prescribed,strict=True)]
    all_norms.extend((int(r["solved_block_power_basis_hex"],16),r["solved_block"]) for r in extra)
    if backend:
        header = [int(model[k],16) for k in ("binary_modulus_hex","constant_generator_hex",
                                             "certified_generator_hex","period_hex")]
        lines = [header+[int(ordinary["period_hex"],16),len(all_norms)]]
        lines.extend([mask,len(cs)-1,*cs] for mask,cs in all_norms)
        subprocess.run([backend.resolve()],input="\n".join(" ".join(map(str,l)) for l in lines),
                       text=True,check=True)
    else:
        # Nine repeated Frobenius steps suffice for every norm.
        points = [g]
        for _ in range(9):
            points.append(points[-1].pow_mod(1<<1229,extended))
        constants = [theta.pow_mod(1<<((1229*j)%10),extended) for j in range(10)]
        for mask,coefficients in all_norms:
            value = polynomial(1)
            for point,constant in zip(points,constants,strict=True):
                local = polynomial(0)
                for c in reversed(coefficients):
                    local = (local*point+polynomial(c).compose_mod(constant,extended))%extended
                value = value*local%extended
            require(value == polynomial(mask).compose_mod(common,extended), "incorrect original-field norm")
    logs = []
    elements = {}
    for rec,(name,_) in zip(receipt["elements"],prescribed,strict=True):
        require(rec["name"] == name, "incorrect factor ordering")
        logarithm = rec["logarithm"]
        h = polynomial(int(rec["power_basis_hex"],16))
        require(0 <= logarithm < group and rec["prime_residues"] == [logarithm%p for p in PRIMES[:3]],
                "incorrect CRT combination")
        check_collision(rec["collision"],logarithm % PRIMES[2],PRIMES[2])
        require(base.pow_mod(logarithm,field) == h.pow_mod(GROUP//group,field),
                "the common-field product disagrees with the reported logarithm")
        logs.append(logarithm)
        elements[name] = h
        if len(logs) > 2:
            relative = logarithm*pow(logs[0],-1,group)%group
            expected = extra[len(logs)-3]["log_to_anchor_mod_36871"]
            require(relative == rec["log_to_anchor"] and relative%PRIMES[0] == expected,
                    "direct logarithm disagrees with the Radon solution")
    elements["joint-cubics"] = elements["w0-840"]**2*elements["l0-840"]%field
    for r in extra:
        key = r["source"]+"-"+str(r["j"])+"-block"
        elements[key] = polynomial(int(r["solved_block_power_basis_hex"],16))
    elements["joint-block"] = elements["w0-840-block"]**2*elements["l0-840-block"]%field
    for case,(r,power,name) in enumerate(zip(gauss["cubic_models"],[290<<840,10<<824],
                                             ["joint-block","s1-824-block"],strict=True)):
        root = polynomial(int(r["root_hex"],16))
        block = elements[name]
        residual = root.pow_mod(power,field)*block.xgcd(field)[1]%field
        rec = receipt["whole_products"][case]
        value = rec["logarithm"]
        remainder = (power*r["root"]["logarithm"]-value)%group
        require(rec["name"] == name and rec["power"] == power and rec["complement_log"] == remainder and
                0<=value<group and rec["prime_residues"] == [value%p for p in PRIMES[:3]],
                "incorrect whole-root decomposition")
        check_collision(rec["collision"],value%PRIMES[2],PRIMES[2])
        require(block.pow_mod(GROUP//group,field) == base.pow_mod(value,field) and
                residual.pow_mod(GROUP//group,field) == base.pow_mod(remainder,field),
                "incorrect exponent for the whole-root decomposition")
        elements[name+"-complement"] = residual
    for name,h in elements.items():
        projected = h.pow_mod(GROUP//KNOWN,field)
        require(all(projected.pow_mod(KNOWN//p,field)!=1 for p in PRIMES) and h.pow_mod(KNOWN,field)!=1,
                f"failed order test for {name}")
    anchor, target = logs[:2]
    require(gcd(anchor,group) == 1 and target*pow(anchor,-1,group)%group == receipt["quartic_to_anchor"]
            and qlog*pow(anchor,-1,group)%group == receipt["period_to_anchor"], "incorrect change of base")
    print(f"Verified ten collision logarithms, two complementary logarithms and 14 original-field norms. The Gauss-period log to the "
          f"height-two anchor is {receipt['period_to_anchor']} and the quartic log is {receipt['quartic_to_anchor']}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend",type=Path,help="use the optional NTL norm verifier")
    check(parser.parse_args().backend)
