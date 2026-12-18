"""Small checks of the paper's explicit formulas. No dependencies or proof role."""
from itertools import permutations, product
from math import prod


def sign(x):
    if len(set(x)) != len(x):
        return 0
    return (-1) ** sum(a > b for i, a in enumerate(x) for b in x[i + 1:])


def paired(x, w):
    # Pair columns (0, 1), (2, 3), ... with even representatives.
    n = len(x)
    total = 0
    for i in range(1, n):
        if x[i] != (x[0] ^ 1):
            continue
        left = (-1) ** x[0] * w[0][x[0]] * w[i][x[i]]
        right = 0
        for b in range(0, n, 2):
            y = list(x)
            y[0], y[i] = b, b + 1
            right += sign(y)
        right *= prod(w[j][x[j]] for j in range(1, n) if j != i)
        total += left * right
    return total


def check(n, p):
    w = [[1 + ((i + 1) * (b + 1) + b) % (p - 1) for b in range(n)]
         for i in range(n)]
    values = {}
    for x in product(range(n), repeat=n):
        expected = sign(x) * prod(w[i][b] for i, b in enumerate(x)) % p
        if paired(x, w) % p != expected:
            raise ValueError(("paired columns", n, p, x))
        if p == 2 and expected != int(len(set(x)) == n):
            raise ValueError(("characteristic two", n, x))
        if expected:
            values[x] = expected

    def swap(s, i, j):
        y = list(s)
        y[i], y[j] = y[j], y[i]
        return tuple(y)

    def difference(s):
        a = swap(s, 0, 1)
        b = swap(s, 2, 3)
        return (values[s] * values[swap(a, 2, 3)] - values[a] * values[b]) % p

    if any(difference(s) for s in permutations(range(n))):
        raise ValueError(("disjoint swaps", n, p))
    if p > 2:
        identity = tuple(range(n))
        values[identity] = 2 * values[identity] % p
        if not difference(identity):
            raise ValueError(("changed coefficient", n, p))
    print(f"n={n}, p={p}, checked {n**n} entries and the disjoint swaps")


if __name__ == "__main__":
    for size in (4, 6):
        for prime in (2, 3, 5):
            check(size, prime)
