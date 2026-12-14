"""Verify the four-point rotation bounds and the short translate arithmetic."""
from itertools import combinations
from math import gcd

N = 1229
SIZE = 400
SHARP = {
    (0, 1, 2, 4): (71, 152334402673214361732),
    (0, 1, 2, 5): (110, 101809742324212306441774437827844),
    (0, 1, 5, 7): (107, 2863399002868471118674906063908),
}


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def holes(bits, pattern):
    require(len(bits) == N and sum(bits) <= SIZE, 'support size')
    return sum(not any(bits[i-j] for j in pattern) for i in range(N))


def potential(pattern):
    d = max(pattern)
    mask = sum(1 << (j-1) for j in pattern if j)
    size = 1 << d
    edges = [(x, (2*x+b) % size, 3*b-1+2*int(not (b or x & mask)))
             for x in range(size) for b in (0, 1)]
    v = [0]*size
    for _ in range(size):
        for x, y, cost in edges:
            v[y] = min(v[y], v[x]+cost)
    require(all(v[y]-v[x] <= cost for x, y, cost in edges), 'potential inequality')


def covers(pattern):
    # Find a periodic binary word from a low-cost path through the same
    # graph. Only the direct coverage check on the final cycle is needed.
    d = max(pattern)
    size = 1 << d
    mask = sum(1 << (j-1) for j in pattern if j)
    states = [(0, 0)]*size
    for i in range(300):
        nxt = [(N, 0)]*size
        for x, (k, t) in enumerate(states):
            if k == N:
                continue
            y = 2*x % size
            if x & mask:
                nxt[y] = min(nxt[y], (k, t))
            nxt[y+1] = min(nxt[y+1], (k+1, t+(1 << i)))
        states = nxt
        if i not in (39, 79, 159, 299):
            continue
        _, t = min(states)
        for x, y in combinations(range(d, i+2), 2):
            if ((t >> (x-d)) ^ (t >> (y-d))) % size:
                continue
            bits = [int(j < d or (t >> (x+j % (y-x))) & 1) for j in range(N)]
            if sum(bits) <= SIZE and holes(bits, pattern) == 0:
                return True
    return False


def main():
    tests = 0
    for d in range(3, 11):
        for a, b in combinations(range(1, d), 2):
            if a+b > d or gcd(a, b, d) > 1:
                continue
            tests += 1
            pattern = (0, a, b, d)
            if pattern in SHARP:
                potential(pattern)
                k, prefix = SHARP[pattern]
                seq = format(prefix, f'0{k}b')+'100'*((N-k)//3)
                bits = list(map(int, seq))
                require(sum(bits) == SIZE and holes(bits, pattern) == 15, 'sharpness')
            else:
                require(covers(pattern), f'no covering example for {pattern}')
    require(tests == 62 and N-3*SIZE == 29, 'pattern count')
    require(12*10**17*15 > N*146*10**14, 'collision count')
    print('Three sharp bounds of 15 and 59 covering examples verified.')
    terms = 2**201-4
    limit = 2**200-2
    require(2*limit+1 >= terms and limit//2 == 2**199-1, 'symmetric interval')
    require(615//4+2 < 200 and (2**200-1)**2 < 2**N, 'order split')
    print('Checked the translate test lengths.')


if __name__ == '__main__':
    main()
