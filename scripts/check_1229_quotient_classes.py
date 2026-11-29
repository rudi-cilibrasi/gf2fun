"""Count signed Frobenius classes of degree-1229 binomial quotients. Requires gmpy2 and python-flint."""
import argparse
from array import array
from collections import Counter, defaultdict
from pathlib import Path
from math import gcd
import json
import struct
import subprocess
import sys
import tempfile

import gmpy2

from check_1229_sparse_exponents import COFACTOR, GROUP, N, representatives


def check():
    modulus = gmpy2.mpz(COFACTOR)
    rotations = {sign*(1 << j) % modulus:sign*(1 << j)
                 for j in range(N) for sign in (1,-1)}
    if len(rotations) != 2*N or GROUP % modulus:
        raise ArithmeticError('incorrect signed rotation group')

    def label(value):
        return gmpy2.powmod(value, 2*N, modulus)

    def check_rotation(left, right):
        quotient = gmpy2.f_mod(left*gmpy2.invert(right,modulus),modulus)
        rotation = rotations.get(quotient)
        if rotation is None or (left-rotation*right) % GROUP:
            raise ArithmeticError('collision does not lift to the full group order')

    binomials = list(representatives(2))
    count = len(binomials)
    tags = [label(value) for value in binomials]
    inverse = [gmpy2.invert(tag,modulus) for tag in tags]
    first, repeated = {}, Counter()
    for j, reciprocal in enumerate(inverse):
        for i, tag in enumerate(tags):
            key = tag*reciprocal % modulus
            raw = j*count+i
            previous = first.setdefault(key,raw)
            if raw != previous:
                j0,i0 = divmod(previous,count)
                check_rotation(binomials[i]*binomials[j0],binomials[i0]*binomials[j])
                repeated[key] += 1

    histogram = Counter(v+1 for v in repeated.values())
    histogram[1] = len(first)-len(repeated)
    if histogram != {1:1499396, 2:2450, 3:2, 1227:1}:
        raise ArithmeticError('unexpected quotient multiplicities')
    binary_tags = set(tags) | set(inverse)
    if set(repeated) - binary_tags != {
            label(5)*gmpy2.invert(label(3),modulus) % modulus,
            label(3)*gmpy2.invert(label(5),modulus) % modulus}:
        raise ArithmeticError('unexpected nonbinary repeated class')

    overlap = set()
    for value in representatives(3):
        key = label(value)
        if key in first:
            j,i = divmod(first[key],count)
            check_rotation(value*binomials[j],binomials[i])
            overlap.add(key)

    progression = {label(1+sign*(1<<j)+(1<<(2*j)))
                   for j in range(1,N//2+1) for sign in (1,-1)}
    special = {1-(1<<409)+sign*(1<<819) for sign in (1,-1)}
    special.update(1-4+sign*(1<<616) for sign in (1,-1))
    special.add(-11)
    if len(overlap) != 2458 or overlap != set(tags) | progression | {label(x) for x in special}:
        raise ArithmeticError('incorrect three-digit intersection')
    if len(progression-set(tags)) != 1226:
        raise ArithmeticError('unexpected progression count')
    complementary = {label(1+s*((1 << j)+(1 << (N-1-j))))
                     for j in range(N//2+1) for s in (1,-1)}
    if len(complementary) != 1229 or len(complementary-overlap) != 1222:
        raise ArithmeticError('incorrect complementary-digit count')

    # The quotient set is closed under inversion. Within its intersection
    # with E3, a second inversion lookup gives the three-way overlap.
    common = sum(gmpy2.invert(key,modulus) in overlap for key in overlap)
    if common != 7:
        raise ArithmeticError('unexpected intersection with both orientations')
    new = len(first)-2*len(overlap)+common
    prior = 2*1000827-7
    print(f'{count**2:,} binomial quotients give {len(first):,} signed rotation classes.')
    print(f'Both intersections with the three-digit families have {len(overlap):,} classes.')
    print(f'{new:,} classes are new. The three families together give {prior+new:,}.')
    return len(first),len(overlap),new


def write_native_input(path, exponents):
    modulus = gmpy2.mpz(COFACTOR)
    limbs = (modulus.bit_length()+63)//64
    radix = gmpy2.mpz(1) << (64*limbs)
    forward = array('Q')
    binomials = list(representatives(2))
    with path.open('wb') as output:
        output.write(struct.pack('<3Q',limbs,len(binomials),len(exponents)))

        def put(value):
            output.write(int(value).to_bytes(8*limbs,'little'))

        put(modulus)
        for e in binomials:
            put(gmpy2.powmod(e,2*N,modulus)*radix % modulus)
        for e in exponents:
            tag = gmpy2.powmod(e,2*N,modulus)
            forward.append(int(tag) & (2**64-1))
            put(gmpy2.invert(tag,modulus))
        forward.tofile(output)


def fraction_equalities():
    modulus = gmpy2.mpz(COFACTOR)
    group = gmpy2.mpz(GROUP)
    rotations = {s*(1 << j) % modulus:s*(1 << j) for j in range(N) for s in (1,-1)}

    def equivalent(frac, other):
        p,d = frac
        a,b = other
        left,right = gmpy2.mpz(p)*b,gmpy2.mpz(a)*d
        if left == right:
            return True
        shift = rotations.get(left*gmpy2.invert(right,modulus) % modulus)
        if shift is None:
            return False
        if (left-shift*right) % group:
            raise ArithmeticError('cofactor cross-product identity fails modulo the full order')
        return True

    return equivalent


def classify_buckets(path, distinct, exponents):
    """Separate congruence classes in repeated keys and compare the old labels."""
    size = len(exponents)
    width = len(list(representatives(2)))
    total = size*width

    def fraction(row):
        if row < total:
            j,i = divmod(row,width)
            return exponents[i],exponents[j]
        if row < total+size:
            return exponents[row-total],1
        return 1,exponents[row-total-size]

    equivalent = fraction_equalities()

    packed = array('I')
    with path.open('rb') as input_file:
        packed.fromfile(input_file,path.stat().st_size//4)
    index_counts = Counter(gcd(e,GROUP) for e in exponents)
    index_counts = {index:width*count for index,count in index_counts.items()}
    hist = Counter({1:distinct})
    seen_forward,seen_inverse,seen_both = set(),set(),0
    offset = split_count = 0
    while offset < len(packed):
        length = packed[offset]
        rows = packed[offset+1:offset+1+length]
        offset += length+1
        if len(rows) != length or length < 2 or max(rows) >= total+2*size:
            raise ValueError('invalid collision group')
        # Numerator one supplies the inverse of every three-digit exponent.
        if length == 2:
            lower,upper = sorted(rows)
            if lower < total and lower%width == 0 and upper == total+size+lower//width:
                seen_inverse.add(lower//width)
                continue

        classes = []
        for raw in (r for r in rows if r < total):
            frac = fraction(raw)
            for item in classes:
                if equivalent(frac,item[0]):
                    item[1] += 1
                    break
            else:
                classes.append([frac,1,False,False])
        if not classes:
            raise ValueError('group with no quotient')
        hist[1] -= 1
        split_count += len(classes)-1
        for old in (r for r in rows if r >= total):
            for item in classes:
                if equivalent(fraction(old),item[0]):
                    if old < total+size:
                        seen_forward.add(old-total)
                        item[2] = True
                    else:
                        seen_inverse.add(old-total-size)
                        item[3] = True
                    break
        for frac,multiplicity,forward,inverse in classes:
            hist[multiplicity] += 1
            if multiplicity > 1:
                index_counts[gcd(frac[1],GROUP)] -= multiplicity-1
            seen_both += int(forward and inverse)
    if sum(k*v for k,v in hist.items()) != total or len(seen_inverse) != size:
        raise ArithmeticError('incorrect quotient multiplicities or inverse coverage')
    return distinct+split_count,len(seen_forward),len(seen_inverse),seen_both,hist,index_counts


def explicit_reciprocal_labels():
    """The two unordered quotient pairs from each of five product identities."""
    modulus = gmpy2.mpz(COFACTOR)
    labels = defaultdict(list)
    for j in range(N):
        x = 1 << j
        shapes = [
            (1+s*x, 1+s*x**3, (1+s*x)**2, 1-s*x+x*x) for s in (1,-1)
        ] + [
            (1+2*s*x, 1-s*x**3, 1+s*x-2*x*x, 1+s*x+x*x) for s in (1,-1)
        ] + [(1-x*x, 1+4*x**4, 1+x-2*x**3, 1-x+2*x**3)]
        for a,c,b,d in shapes:
            if a*c != b*d:
                raise ArithmeticError('invalid binomial product identity')
            if gcd(a*c,COFACTOR) != 1:
                continue
            for denom in (b,d):
                frac = a % GROUP, denom % GROUP
                quotient = frac[0]*gmpy2.invert(frac[1],modulus) % modulus
                h = gmpy2.powmod(quotient,2*N,modulus)
                labels[min(h,gmpy2.invert(h,modulus))].append(frac)
    return labels


def radical_catalogue():
    """Check the short Laurent identities and their 45 distinct degree-1229 pairs."""
    path = Path(__file__).resolve().parents[1]/'data/degree-1229-quotient-radicals.json'
    result = {}
    for d,*entry in json.loads(path.read_text())['rows']:
        tails, (shift,sign) = entry[:4],entry[4]
        if d not in (1,2,3,4,5,6,7,9) or sign not in (-1,1) or abs(shift) > 12:
            raise ArithmeticError('invalid radical parameters')
        if [len(tail) for tail in tails] != [1,1,2,2]:
            raise ArithmeticError('incorrect radical support')
        polys = [[(0,1),*tail] for tail in tails]
        if any(abs(k)>12 or s not in (-1,1) for poly in polys for k,s in poly):
            raise ArithmeticError('invalid radical monomial')
        coefficients = [0]*d
        for first,second,offset,scale in ((0,1,0,1),(2,3,shift,-sign)):
            for k,s in polys[first]:
                for h,t in polys[second]:
                    # The common factor Y^36 clears all negative powers.
                    power,residue = divmod(36+k+h+offset,d)
                    coefficients[residue] += (scale*s*t) << power
        if any(coefficients):
            raise ArithmeticError('invalid Laurent identity modulo Y^d-2')
        for tail in tails[:2]:
            k,s = tail[0]
            if s == -1 and abs(k) not in {1,2,3,4,6,8,9}:
                raise ArithmeticError('unexpected difference-binomial gap')
        inverse = pow(d,-1,N)
        a,c,b,e = (sum(s << (k*inverse % N) for k,s in poly) for poly in polys)
        if gcd(a*b*c*e,GROUP) != 1 or (a*c - sign*(1 << (shift*inverse % N))*b*e) % GROUP:
            raise ArithmeticError('invalid specialization of a reciprocal pair')
        h = gmpy2.powmod(a*gmpy2.invert(b,COFACTOR),2*N,COFACTOR)
        key = min(h,gmpy2.invert(h,COFACTOR))
        if key in result:
            raise ArithmeticError('duplicate radical pair')
        result[key] = d,(a,b)
    expected = {1:7,2:2,3:5,4:14,5:5,6:6,7:3,9:3}
    if Counter(d for d,_ in result.values()) != expected:
        raise ArithmeticError('incomplete radical catalogue')
    return result


def classify_with_inverses(path, distinct, exponents, structural=False):
    width = len(list(representatives(2)))
    total = width*len(exponents)
    equivalent = fraction_equalities()
    if structural:
        labels = explicit_reciprocal_labels()
        radicals = radical_catalogue()
    formal_count = 0
    radical_degrees = Counter()

    def fraction(row):
        j,i = divmod(row,width)
        return exponents[i],exponents[j]

    packed = array('I')
    with path.open('rb') as input_file:
        packed.fromfile(input_file,path.stat().st_size//4)
    offset = splits = self_inverse = 0
    while offset < len(packed):
        length = packed[offset]
        rows = packed[offset+1:offset+1+length]
        offset += 1+length
        if len(rows) != length or length < 2 or max(rows) >= 2*total:
            raise ValueError('invalid inversion collision group')
        markers = {row-total for row in rows if row >= total}
        classes = []
        for row in rows:
            if row >= total:
                continue
            frac = fraction(row)
            old = row < width**2 or row % width == 0
            for item in classes:
                if not equivalent(frac,item[0]):
                    if not equivalent(frac,item[0][::-1]):
                        continue
                    item[3] = frac
                item[1] |= row in markers
                item[2] |= old
                break
            else:
                classes.append([frac,row in markers,old,None])
        if not classes or any(row not in rows for row in markers):
            raise ArithmeticError('invalid inversion group')
        splits += len(classes)-1
        for frac,marked,old,reciprocal in classes:
            if marked and equivalent(frac,frac[::-1]):
                self_inverse += 1
            if structural and not old and reciprocal is not None:
                a,b = frac
                quotient = a*gmpy2.invert(b,COFACTOR) % COFACTOR
                h = gmpy2.powmod(quotient,2*N,COFACTOR)
                key = min(h,gmpy2.invert(h,COFACTOR))
                candidates = labels.get(key,[])
                if any(equivalent(frac,p) or equivalent(frac,p[::-1]) for p in candidates):
                    formal_count += 1
                else:
                    d,p = radicals[key]
                    if not (equivalent(frac,p) or equivalent(frac,p[::-1])):
                        raise ArithmeticError('radical pair does not match its signed class')
                    radical_degrees[d] += 1
    if structural:
        if formal_count != 6095 or radical_degrees != {1:7,2:2,3:5,4:14,5:5,6:6,7:3,9:3}:
            raise ArithmeticError('incorrect classification of reciprocal identities')
        print(f'{formal_count:,} genuine reciprocal pairs arise from the five polynomial identities.')
        print('Remaining pairs by radical degree:',sorted(radical_degrees.items()))
    return distinct+splits,self_inverse


def append_reverse_input(path, exponents):
    modulus = gmpy2.mpz(COFACTOR)
    radix = gmpy2.mpz(1) << 960
    with path.open('ab') as output:
        for e in representatives(2):
            tag = gmpy2.powmod(e,2*N,modulus)
            output.write(int(gmpy2.invert(tag,modulus)*radix%modulus).to_bytes(120,'little'))
        for e in exponents:
            output.write(int(gmpy2.powmod(e,2*N,modulus)).to_bytes(120,'little'))


def check_large(backend, workers, passes, both_orientations=False):
    if sys.byteorder != 'little' or array('Q').itemsize != 8 or array('I').itemsize != 4:
        raise RuntimeError('the native replay requires 64-bit little-endian limbs')
    exponents = list(representatives(3))
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        inputs, groups = directory/'inputs.bin',directory/'groups.bin'
        write_native_input(inputs,exponents)
        result = subprocess.run([str(Path(backend).resolve()),str(inputs),str(groups),
                                 str(workers),str(passes)],check=True,capture_output=True,text=True)
        rows,distinct = map(int,result.stdout.split())
        answer = classify_buckets(groups,distinct,exponents)
        if both_orientations:
            append_reverse_input(inputs,exponents)
            result = subprocess.run([str(Path(backend).resolve()),str(inputs),str(groups),
                                     str(workers),str(passes),'--both'],check=True,capture_output=True,text=True)
            nrows,paired = map(int,result.stdout.split())
            if nrows != rows:
                raise ArithmeticError('incomplete inverse census')
            unordered,self_inverse = classify_with_inverses(groups,paired,exponents,structural=True)
    count,forward,inverse,both,hist,index_counts = answer
    if (rows,distinct,count,forward,inverse,both) != (1228014729,1227976691,1227976691,3697,1000827,7):
        raise ArithmeticError('incorrect forward quotient census')
    if hist != {1:1227949737,2:19572,3:6132,4:21,5:1227,6:1,1227:1}:
        raise ArithmeticError('incorrect quotient multiplicities')
    if index_counts != {1:1227907985,36871:44166,46703:24540}:
        raise ArithmeticError('unexpected large quotient census')
    print(f'{rows:,} ordered quotients give {count:,} signed rotation classes.')
    print(f'Intersections with E3, its inverse, and both: {forward:,}, {inverse:,}, {both:,}.')
    print(f'{count-forward-inverse+both:,} quotient classes lie outside both old families.')
    print('Multiplicity histogram:',sorted(hist.items()))
    print('Classes by denominator index in the full group:',sorted(index_counts.items()))
    if both_orientations:
        union = 2*unordered-self_inverse
        overlap = 2*count-union
        if (paired,unordered,self_inverse,union,overlap) != (1227218388,1227218388,1,2454436775,1516607):
            raise ArithmeticError('incorrect two-orientation quotient count')
        print(f'Both orientations together give {union:,} signed classes, with {overlap:,} in their intersection.')
        print(f'{self_inverse:,} classes are self-inverse.')
        print(f'The union contains {union*2*N:,} individual unit residues modulo the cofactor.')
    return answer


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--large', metavar='BACKEND', help='path to the compiled quotient_classes_1229.cpp')
    parser.add_argument('--both', action='store_true', help='also compare all reciprocal quotient labels')
    parser.add_argument('--workers', type=int, default=8)
    parser.add_argument('--passes', type=int, default=1, help='use a power of two through 256 to reduce memory')
    options = parser.parse_args()
    if options.both and not options.large:
        parser.error('--both requires --large BACKEND')
    check()
    radical_catalogue()
    print('Verified 45 short radical identities and their distinct reciprocal pairs.')
    if options.large:
        check_large(options.large,options.workers,options.passes,options.both)
