"""Build with c++ -O3 -std=c++17 scripts/cunningham_minima.cpp -lntl -lgmp -o minima.
Run python scripts/check_cunningham_minima.py ./minima --jobs 8 [--table pmain1126a.txt].
The optional table from https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt
checks the choice of degrees. The proof of each minimum is self-contained.
"""
import argparse
import csv
import hashlib
import re
import subprocess
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from math import comb, gcd, prod
from pathlib import Path

from flint import fmpz

DATA = Path(__file__).resolve().parents[1] / 'data'
DIGEST = '5a917968983744c9eaba595a553b4867952e06ee1ad78eb5dc30c8cb3d278670'


def require(test, message):
    if not test:
        raise ValueError(message)


def selection(path):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == DIGEST, 'expected November 29, 2026 snapshot')
    lines = raw.decode().splitlines()
    # The three plus tables encode component 2m in row m. The M line and
    # any continuation lines belong to the preceding numbered row.
    complete = {}
    for start, stop, scale in [(0, 1225, 1), (1225, 2480, 2),
                               (2480, 4956, 2), (4956, 5563, 2)]:
        n = None
        for line in lines[start:stop]:
            match = re.match(r'^ {1,4}(\d{1,4})[L ]', line)
            if match:
                n = scale * int(match[1])
                require(n not in complete, f'duplicate component {n}')
                complete[n] = True
            if n and re.search(r'C\d+', line):
                complete[n] = False
    expected = set(range(3, 1500, 2)) | set(range(2, 3001, 2)) | set(range(3004, 6000, 8))
    require(complete.keys() == expected, 'wrong table coverage')
    return {n for n in complete if all(complete.get(d) for d in range(2, n+1) if n % d == 0)}


def read_orders(table):
    components = {}
    for line in (DATA/'cunningham-components.txt').read_text().splitlines():
        n, *row = map(int, line.split())
        require(2 <= n <= 5996 and n not in components and min(row) >= 2, 'invalid row')
        components[n] = row
    if table:
        require(components.keys() == selection(table), 'component selection differs')
    require(len(components) == 2379, 'wrong component count')
    orders = {}
    for n in sorted(components):
        factors = sorted(p for d in range(2, n+1) if n % d == 0 for p in components[d])
        require(prod(factors) == 2**n-1, f'wrong order product in degree {n}')
        orders[n] = factors
    return orders


def prime(p):
    return bool(fmpz(p).is_prime())


def batch(job):
    exe, rows = job
    inputs = ''.join(' '.join(map(str, [n, len(row), *row])) + '\n' for n, row in rows)
    out = subprocess.check_output([exe], input=inputs, text=True)
    return [tuple(map(int, r)) for r in csv.reader(out.splitlines())]


def summarize(orders, records):
    tri = Counter()
    penta = Counter()
    minima = {}
    for n in orders:
        group = records[n]
        require(any(i == 1 for a,b,c,i in group), f'no primitive in degree {n}')
        simple = [a for a,b,c,i in group if c == 0]
        full = [a for a,b,c,i in group if c == 0 and i == 1]
        tri['irreducible'] += len(simple)
        tri['primitive'] += len(full)
        tri['degrees'] += bool(full)
        tri['only_compositions'] += bool(simple) and all(gcd(n,a)>1 for a in simple)
        tri['coprime_failure'] += not full and any(gcd(n,a)==1 for a in simple)
        if n >= 5:
            best = [(a,b,c) for a,b,c,i in group if c and i == 1]
            minima[n] = best[0][2]
            penta['unique'] += len(best) == 1
            penta['primitive'] += len(best)
            penta['irreducible'] += sum(c != 0 for a,b,c,i in group)
    print(len(orders), 'degrees above one')
    print(sum(n//2 for n in orders), 'trinomial classes', dict(tri))
    print(len(minima), 'pentanomial minima', sum(comb(c,3) for c in minima.values()),
          'pentanomials', dict(penta))
    print('largest minimum', max(minima.values()), 'at',
          [n for n in minima if minima[n] == max(minima.values())])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('exe', type=Path)
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--table', type=Path)
    args = parser.parse_args()
    orders = read_orders(args.table)
    primes = sorted({p for row in orders.values() for p in row}, reverse=True)
    results = defaultdict(list)
    with ProcessPoolExecutor(args.jobs) as pool:
        require(all(pool.map(prime, primes, chunksize=2)), 'composite order factor')
        print(len(primes), 'distinct primes proved', flush=True)
        rows = list(reversed(orders.items()))
        jobs = [(args.exe.resolve(), rows[j::args.jobs]) for j in range(args.jobs)]
        for group in pool.map(batch, jobs):
            for n, *entry in group:
                results[n].append(entry)
    with (DATA/'cunningham-minima.csv').open() as stream:
        reader = csv.reader(stream)
        require(next(reader) == ['degree','a','b','c','index'], 'wrong header')
        expected = [list(map(int, r)) for r in reader]
    require(results.keys() == orders.keys(), 'wrong output degrees')
    require(expected == [[n,*row] for n in orders for row in results[n]], 'census mismatch')
    summarize(orders, results)


if __name__ == '__main__':
    main()
