"""Exact simultaneous Lie ranks over F_101. Run with Python 3.10+.

Use sparse skew coordinates R_xy = E_xy - E_yx, x < y. Each edge acts by
a partial signed permutation. Compute the adjoint actions directly on
coordinates, independently of any spectator or complement identities.
"""

from collections import Counter
from itertools import combinations
from math import comb

P = 101


def hopping(n, i, j):
    """Return the nonzero columns and coefficients indexed by row."""
    a, b = 1 << i, 1 << j
    return {s: (s ^ a ^ b, 1 if s & a else -1) for s in range(1 << n)
            if bool(s & a) != bool(s & b)}


def bracket(row, gen):
    out = {}

    def add(x, y, v):
        if x == y:
            return
        if x > y:
            x, y, v = y, x, -v
        out[x, y] = (out.get((x, y), 0) + v) % P

    for (x, y), t in row.items():
        if y in gen:
            z, u = gen[y]
            add(x, z, t * u)
        if x in gen:
            z, u = gen[x]
            add(z, y, t * u)
    return {k: v for k, v in out.items() if v}


def rank(n, edges):
    gens = [hopping(n, *e) for e in edges]
    basis = {}
    todo = []

    def reduce_row(row):
        while row:
            k = min(row)
            c = row[k]
            if k not in basis:
                inv = pow(c, -1, P)
                basis[k] = {i: inv * v % P for i, v in row.items()}
                todo.append(basis[k])
                return
            for i, v in basis[k].items():
                r = (row.get(i, 0) - c * v) % P
                if r:
                    row[i] = r
                else:
                    row.pop(i, None)

    for g in gens:
        reduce_row({(x, y): v for x, (y, v) in g.items() if x < y})
    while todo:
        row = todo.pop()
        for g in gens:
            reduce_row(bracket(row, g))
    return len(basis)


def prediction(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    colour = {0: 0}
    queue = [0]
    bipartite = True
    for v in queue:
        for w in adj[v]:
            if w not in colour:
                colour[w] = 1 - colour[v]
                queue.append(w)
            elif colour[w] == colour[v]:
                bipartite = False
    if len(colour) != n:
        return None
    if max(map(len, adj)) == 2:
        if len(edges) == n:
            return "cycle", n * (n - 1)
        return "path", comb(n, 2)
    if not bipartite:
        return "full", sum(comb(comb(n, k), 2) for k in range(1, n))
    paired = sum(comb(comb(n, k), 2) for k in range(1, (n + 1) // 2))
    if n % 2:
        return "paired", paired
    r = comb(n, n // 2) // 2
    if sum(colour.values()) % 2:
        return "paired+su", paired + r * r - 1
    return "paired+so+so", paired + r * (r - 1)


def graphs(n):
    if n < 6:
        all_edges = list(combinations(range(n), 2))
        for size in range(n - 1, len(all_edges) + 1):
            yield from combinations(all_edges, size)
        return
    path = [(i, i + 1) for i in range(5)]
    yield path
    yield path + [(5, 0)]
    yield [(0, i) for i in range(1, 6)]
    yield [(0, 1), (0, 2), (0, 3), (0, 4), (4, 5)]
    yield path + [(4, 0)]  # triangle-free, odd cycle with one leaf
    yield path + [(5, 0), (0, 2)]


if __name__ == "__main__":
    for n, count in [(4, 38), (5, 728), (6, 6)]:
        results = Counter()
        for edges in graphs(n):
            expected = prediction(n, edges)
            if expected is None:
                continue
            label, dim = expected
            actual = rank(n, edges)
            if actual != dim:
                raise ValueError((n, edges, label, dim, actual))
            results[label, actual] += 1
        if results.total() != count:
            raise ValueError(results)
        print(n, count, sorted(results.items()), flush=True)
