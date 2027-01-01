"""Exact checks of claims of arXiv:1412.5604v3 (SPT.tex) on gauging a symmetric Hamiltonian.

1. Lines 1426-1433: labels of the flat G-connections on a surface of genus 2.
2. Lines 377-431: H_full = H_m^G + D_B sum_p (1 - B_p) + D_P sum_v (1 - P_v) has gap at least
   min(D_m, D_B, D_P) on a simply connected surface.
3. Line 1585: the same on every oriented surface.

H_full is built on matter and links from its definition, for G = Z_2; the gauged term is
sum_t |t><t| (X_a^t h X_a^t) on the link e = (a, b), the normalization for which G_e[1] = 1.
"""
from itertools import product
import numpy as np

X = np.array([[0.0, 1.0], [1.0, 0.0]])
Z = np.diag([1.0, -1.0])
I2 = np.eye(2)


def op(d, n):
    r = np.eye(1)
    for i in range(n):
        r = np.kron(r, d.get(i, I2))
    return r


def two(h, a, b, n):
    """A two-site operator h (4 x 4) on the sites a, b, through its Pauli expansion."""
    Y = np.array([[0, -1j], [1j, 0]])
    P = [I2, X, Y, Z]
    r = 0
    for p, q in product(P, P):
        c = np.trace(np.kron(p, q) @ h) / 4
        if abs(c) > 1e-14:
            r = r + c * op({a: p, b: q}, n)
    return np.real_if_close(r)


def full(nv, bonds, loops, plaq, DB, DP):
    """bonds: (a, b, h, field), one link each; loops: vertices of self links; plaq: lists of links."""
    ne = len(bonds) + len(loops)
    n = nv + ne
    Hm = sum(two(h, a, b, nv) for a, b, h in bonds)
    w = np.linalg.eigvalsh(Hm)
    H = np.zeros((2**n, 2**n))
    for k, (a, b, h) in enumerate(bonds):
        h1 = np.kron(X, I2) @ h @ np.kron(X, I2)
        for t, g in ((1, h), (-1, h1)):
            H = H + op({nv + k: (I2 + t * Z) / 2}, n) @ two(g, a, b, n)
    one = np.eye(2**n)
    for p in plaq:
        flux = one
        for l in p:
            flux = flux @ op({nv + l: Z}, n)
        H = H + DB * (one - flux) / 2
    for v in range(nv):
        d = {v: X}
        for k, (a, b, _) in enumerate(bonds):
            if v in (a, b):
                d[nv + k] = X
        H = H + DP * (one - op(d, n)) / 2
    assert np.allclose(H, H.T)
    return w, np.linalg.eigvalsh(H)


def genus_two(gens):
    e = tuple(range(len(gens[0])))
    G, new = {e}, [e]
    while new:
        new2 = []
        for a in new:
            for g in gens:
                c = tuple(a[i] for i in g)
                if c not in G:
                    G.add(c)
                    new2.append(c)
        new = new2
    G = sorted(G)
    ix = {g: i for i, g in enumerate(G)}
    R = range(len(G))
    m = [[ix[tuple(a[i] for i in b)] for b in G] for a in G]
    inv = [r.index(ix[e]) for r in m]
    com = [[m[m[a][b]][m[inv[a]][inv[b]]] for b in R] for a in R]
    u = ix[e]

    def orbits(xs):
        xs, k = set(xs), 0
        while xs:
            t = next(iter(xs))
            k += 1
            xs -= {tuple(m[m[g][x]][inv[g]] for x in t) for g in R}
        return k
    q = list(product(R, repeat=4))
    flat = [t for t in q if m[com[t[0]][t[1]]][com[t[2]][t[3]]] == u]
    chain = [t for t in q if com[t[0]][t[1]] == com[t[1]][t[2]] == com[t[2]][t[3]] == u]
    return len(flat), orbits(flat), len(chain), orbits(chain)


if __name__ == "__main__":
    print("1. genus 2: homomorphisms, classes; printed label tuples, classes")
    for name, g in {"Z2": [(1, 0)], "S3": [(1, 0, 2), (1, 2, 0)],
                    "D4": [(1, 2, 3, 0), (0, 3, 2, 1)]}.items():
        print("  ", name, *genus_two(g))

    print("2. triangle on the sphere, H_m = sum ZZ - (1/2) sum X, shifted to ground energy 0")
    J, f = 1.0, 0.5
    h = J * np.kron(Z, Z) - f / 2 * (np.kron(X, I2) + np.kron(I2, X))
    b3 = [(0, 1), (1, 2), (2, 0)]
    E0 = np.linalg.eigvalsh(sum(two(h, a, b, 3) for a, b in b3))[0]
    h = h - E0 / 3 * np.eye(4)
    for DB in (0.25, 0.5, 0.6, 0.8, 1.0):
        w, W = full(3, [(a, b, h) for a, b in b3], [], [[0, 1, 2], [0, 1, 2]], DB, 1.0)
        print(f"   D_B={DB}: gap H_m={w[1]-w[0]:.4f}, H_full lowest={np.round(W[:4], 4)},",
              f"gap={W[1]-W[0]:.4f}, printed bound={min(w[1]-w[0], DB, 1.0):.4f}")

    print("3. torus, 3 x 1 vertices, frustration free, ground state |+++>")
    a, b, c = 1.0, 0.8, 0.4
    pl, mi = np.array([1, 1]) / 2**0.5, np.array([1, -1]) / 2**0.5
    pm, mp, mm = np.kron(pl, mi), np.kron(mi, pl), np.kron(mi, mi)
    h = (a * (np.outer(pm, pm) + np.outer(mp, mp)) + b * (np.outer(pm, mp) + np.outer(mp, pm))
         + c * np.outer(mm, mm))
    print("   eigenvalues of a term", np.round(np.linalg.eigvalsh(h), 4))
    w, W = full(3, [(x, y, h) for x, y in b3], [0, 1, 2], [[3, 4], [4, 5], [5, 3]], 2.0, 2.0)
    print("   H_m:", np.round(w, 4))
    print("   H_full lowest:", np.round(W[:14], 4), " printed bound", round(min(w[1]-w[0], 2.0), 4))

    print("4. torus, 3 x 3 vertices, the same term on horizontal links, weak terms on vertical links")
    # Flat and gauge-invariant states: the even states of the Hamiltonians twisted by (s, t).
    hv = 0.05 * (np.eye(4) - np.outer(np.kron(pl, pl), np.kron(pl, pl)))
    even = op({i: X for i in range(9)}, 9)
    Xa = np.kron(X, I2)
    low, untwisted = [], None
    for s, t in product((1, -1), repeat=2):
        H = 0
        for x, y in product(range(3), repeat=2):
            g = Xa @ h @ Xa if s == -1 and x == 2 else h
            H = H + two(g, 3 * y + x, 3 * y + (x + 1) % 3, 9)
            g = Xa @ hv @ Xa if t == -1 and y == 2 else hv
            H = H + two(g, 3 * y + x, 3 * ((y + 1) % 3) + x, 9)
        if s == t == 1:
            untwisted = np.linalg.eigvalsh(H)
        w = np.linalg.eigvalsh(H + 50 * (np.eye(512) - even))
        low.append(w[:2])
        print("   twist", (s, t), "even levels", np.round(w[:3], 4))
    gap = min(x[1] for x in low)
    print(f"   gap H_m = {untwisted[1] - untwisted[0]:.4f}, gap of the gauged flat sector = {gap:.4f}")
