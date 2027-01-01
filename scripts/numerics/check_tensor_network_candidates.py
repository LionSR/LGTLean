"""Exact checks for docs/conjectures/tensor_network_candidates.md.

1. Transfer matrices of the SU(N) AKLT states of arXiv:1904.01822 with the antisymmetric virtual
   representation of N/2 boxes, N <= 60, and of the SU(2) states with physical spin S <= 7.
2. Gauging of the gapped phases (H, psi) of finite abelian groups, arXiv:2504.14380.
3. The edge matrix and the sign of the symmetry for the Levin-Gu state, arXiv:2210.12750.
4. The entropy of an l x l x l cube in Haah's code, arXiv:1710.04220, l <= 8.
5. The dimension of the set of uniform matrix product states, arXiv:1904.07563 (rank modulo a prime
   at a random point, which is a lower bound for the dimension).

Needs numpy. Parts 1, 2, 4 and the edge matrix are exact; the sign is checked on all or on random
configurations. Runs in about a minute: python3 scripts/numerics/check_tensor_network_candidates.py
"""

import itertools

from fractions import Fraction
from math import comb, factorial, lcm

import numpy as np


def johnson(n, f):
    """Eigenvalues of f(|S & T|) on the n-subsets S, T of 2n points, by the eigenspace p."""
    return [sum(f(n - i) * sum((-1) ** j * comb(p, j) * comb(n - p, i - j) ** 2
                               for j in range(i + 1)) for i in range(n + 1))
            for p in range(n + 1)]


def racah_ratio(S, s2, k):
    """lambda_k / lambda_0 for SU(2), virtual spin s = s2 / 2, physical integer spin S."""
    def delta2(j):  # square of the triangle coefficient of (s, s, j)
        return Fraction(factorial(s2 - j) * factorial(j) ** 2, factorial(s2 + j + 1))
    total = Fraction(0)
    for t in range(max(s2 + k, s2 + S), min(2 * s2, s2 + S + k) + 1):
        total += Fraction((-1) ** t * factorial(t + 1),
                          factorial(t - s2 - k) ** 2 * factorial(t - s2 - S) ** 2
                          * factorial(2 * s2 - t) * factorial(s2 + k + S - t) ** 2)
    return (-1) ** (s2 + S + k) * (s2 + 1) * total * delta2(k) * delta2(S)


def aklt():
    good = True
    for n in range(1, 31):
        N = 2 * n
        e = johnson(n, lambda t: Fraction(1, 1 + t))
        good &= e[0] == Fraction(comb(N + 1, n) ** 2, (N + 1) * comb(N, n))
        good &= all(x == e[0] * Fraction((-1) ** p, comb(N + 1, p)) for p, x in enumerate(e))
        adjoint = [1 - Fraction(2 * p * (N + 1 - p), n * (N + 1)) for p in range(n + 1)]
        good &= n == 1 or max(map(abs, adjoint[1:])) == Fraction(N - 3, N + 1)
    print("SU(N), N <= 60: ratios (-1)^p / binom(N+1, p) and adjoint maximum (N-3)/(N+1):", good)
    fails = []
    for S in range(1, 8):
        for s2 in range(S, 4 * S + 5):
            first = 1 - Fraction(2 * S * (S + 1), s2 * (s2 + 2))
            rest = [racah_ratio(S, s2, k) for k in range(1, s2 + 1)]
            assert rest[0] == first
            if any(abs(x) > abs(first) for x in rest):
                fails.append((S, s2 / 2))
    print("SU(2), S <= 7: formula fails for (S, s) in", fails)
    print("  all of them have S/2 < s < S or S = s = 2:",
          all(S / 2 < s < S or S == s == 2 for S, s in fails))


def gauging(mods):
    """For all pairs (H, b), b an alternating form on H: the dual phase from the Lagrangian."""
    G, e, zero = list(itertools.product(*map(range, mods))), lcm(*mods), (0,) * len(mods)

    def add(a, b):
        return tuple((x + y) % m for x, y, m in zip(a, b, mods))

    def pair(c, g):
        return sum(x * y * (e // m) for x, y, m in zip(c, g, mods)) % e

    def span(gens):
        seen, todo = {zero}, [zero]
        for a in todo:
            for g in gens:
                if (c := add(a, g)) not in seen:
                    seen.add(c)
                    todo.append(c)
        return frozenset(seen)

    subgroups = {span(g) for k in range(len(mods) + 1) for g in itertools.combinations(G, k)}
    count = no_complement = 0
    for H in subgroups:
        elements, gens = sorted(H), []
        while span(gens) != H:
            gens.append(max(H - span(gens), key=lambda h: len(span(gens + [h]))))
        restrict = {c: tuple(pair(c, h) for h in elements) for c in G}
        for images in itertools.product(set(restrict.values()), repeat=len(gens)):
            b, todo, good = {zero: (0,) * len(elements)}, [zero], True
            for a in todo:
                for g, c in zip(gens, images):
                    value = tuple((x + y) % e for x, y in zip(b[a], c))
                    if add(a, g) not in b:
                        b[add(a, g)] = value
                        todo.append(add(a, g))
                    good &= b[add(a, g)] == value
            if not good or any(b[h][i] for i, h in enumerate(elements)):
                continue
            kernel = [h for h in elements if not any(b[h])]
            lagrangian = {(h, c) for h in elements for c in G if restrict[c] == b[h]}
            dual = {c for _, c in lagrangian}
            assert len(lagrangian) == len(G)
            assert dual == {c for c in G if all(pair(c, h) == 0 for h in kernel)}
            assert {c for c in dual if (zero, c) in lagrangian} == {
                c for c in G if all(pair(c, h) == 0 for h in elements)}
            count += 1
            no_complement += not any(len(H) * len(C) == len(G) and len(H & C) == 1
                                     for C in subgroups)
    print(f"gauging {mods}: {count} phases, {no_complement} with H without a complement, all agree")


def levin_gu():
    for L in range(3, 10):
        spins = (np.arange(2 ** L)[:, None] >> np.arange(L)) & 1
        a, b = spins[:, None, :], spins[None, :, :]
        a1, b1 = np.roll(a, -1, 2), np.roll(b, -1, 2)
        M = 1 - 2 * ((a * a1 * b + b * b1 * a1 + a * b + b * a1).sum(2) % 2)
        shifted = (np.roll(spins, -1, 1) * (1 << np.arange(L))).sum(1)
        assert (M @ M.T == M.T @ M).all() and (M[np.ix_(shifted, shifted)] == M).all()
        assert (M.T == M[:, shifted]).all() or (M.T == M[:, np.argsort(shifted)]).all()
    print("Levin-Gu edge matrix: [M, M^T] = 0 and M^T = M times a translation for 3 <= L <= 9")
    rng, steps = np.random.default_rng(0), ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
    for R in (1, 2, 3, 4):
        V = [(x, y) for x in range(-R, R + 1) for y in range(-R, R + 1) if abs(x + y) <= R]
        near = {v: [(v[0] + p, v[1] + q) for p, q in steps] for v in V}
        ring = sorted((v for v in V if any(w not in near for w in near[v])),
                      key=lambda v: np.arctan2(v[1] * 3 ** .5 / 2, v[0] + v[1] / 2))
        graph = {v: [w if w in near else "ghost" for w in near[v]] for v in V}
        graph["ghost"] = ring

        def walls(up):  # domain wall loops, the ghost spin up is next to the boundary
            up, seen, regions = {**up, "ghost": True}, set(), 0
            for v in graph:
                if v not in seen:
                    regions, todo = regions + 1, [v]
                    seen.add(v)
                    for x in todo:
                        new = {w for w in graph[x] if up[w] == up[x]} - seen
                        seen |= new
                        todo += new
            return regions - 1

        for s in itertools.product((0, 1), repeat=7) if R == 1 else rng.integers(0, 2, (1000, len(V))):
            up = {v: bool(x) for v, x in zip(V, s)}
            D = sum(up[ring[i]] != up[ring[i - 1]] for i in range(len(ring))) // 2
            assert (walls(up) + walls({v: not x for v, x in up.items()}) - D - 1) % 2 == 0
    print("sign (-1)^(D+1) of X_A: all states of 7 spins, 1000 random ones of 19, 37 and 61 spins")


def rank2(rows):
    pivots = {}
    for r in rows:
        while r and (h := r.bit_length()) in pivots:
            r ^= pivots[h]
        if r:
            pivots[h] = r
    return len(pivots)


def haah():
    one, two = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)), ((0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1))
    for l in range(1, 9):
        qubit = {q: i for i, q in enumerate(itertools.product(itertools.product(range(l), repeat=3), (0, 1)))}
        S = -len(qubit)
        for first, second, sign in ((one, two, 1), (two, one, -1)):
            rows = []
            for v in itertools.product(range(-1, l + 1), repeat=3):
                sites = [(tuple(a + sign * b for a, b in zip(v, q)), s)
                         for s, term in enumerate((first, second)) for q in term]
                rows.append(sum(1 << qubit[q] for q in sites if q in qubit))
            S += rank2(rows)
        assert S == 6 * l * l - 6 * l + 2
    print("Haah's code: S / log 2 = 6 l^2 - 6 l + 2 for l <= 8")


def uniform_mps(prime=2147483629):
    def product(X, Y):
        return np.array([[sum(int(a) * int(b) for a, b in zip(x, y)) % prime for y in Y.T] for x in X])

    def rank(A):
        r = 0
        for c in range(A.shape[1]):
            if r == len(A) or not A[r:, c].any():
                continue
            q = r + np.flatnonzero(A[r:, c])[0]
            A[[r, q]] = A[[q, r]]
            A[r] = A[r] * pow(int(A[r, c]), -1, prime) % prime
            k = np.flatnonzero(A[:, c])
            k = k[k != r]
            A[k] = (A[k] - A[k, c][:, None] * A[r][None] % prime) % prime
            r += 1
        return r

    rng, cases = np.random.default_rng(1), 0
    for D, d, N in itertools.product((2, 3, 4, 5), (2, 3, 4), range(2, 10)):
        if d ** N > 20000 or D * D * d > 90:
            continue
        words = {min(x[i:] + x[:i] for i in range(N)) for x in itertools.product(range(d), repeat=N)}
        if len(words) > 90:
            continue
        A, cache = rng.integers(0, prime, (d, D, D)), {(): np.eye(D, dtype=np.int64)}

        def value(x):
            if x not in cache:
                cache[x] = product(value(x[:-1]), A[x[-1]])
            return cache[x]

        J = np.zeros((len(words), d, D, D), dtype=np.int64)
        for row, x in zip(J, sorted(words)):
            for i in range(N):
                row[x[i]] = (row[x[i]] + value(x[i + 1:] + x[:i]).T) % prime
        assert rank(J.reshape(len(words), -1)) == min(D * D * (d - 1) + 1, len(words))
        cases += 1
    print(f"uniform matrix product states: expected dimension in all {cases} cases")


if __name__ == "__main__":
    aklt()
    for mods in ((4,), (2, 2), (2, 4), (4, 4), (2, 2, 2), (3, 9), (8,), (2, 8), (6, 2), (2, 2, 4)):
        gauging(mods)
    levin_gu()
    haah()
    uniform_mps()
