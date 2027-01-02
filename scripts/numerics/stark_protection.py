#!/usr/bin/env python3
"""Leaving probability of the Z2 gauge theory with Stark gauge protection.

The model of arXiv:2203.01338v3 (eq:Z2LGT, eq:Z2LGT_H1, eq:Z2LGT_SGP) with
hard-core bosons, exact diagonalization.  Printed are

1. the changes of (W_1, ..., W_L) that two terms of H_0 + lambda H_1 on one
   bond or on two neighbouring bonds can make at no cost of the protection,
   for several weights (two terms on disjoint bonds commute, and for opposite
   costs their contributions of second order cancel);
2. the mean over all times of the leaving probability
   sum_w ||(1 - P_w) exp(-iHt) P_w psi||^2, for the initial state psi_0^z of the
   source at L = 4 and for the product state of
   LGTLean/Models/Z2Stark/ProductState.lean at L = 6, not for the periodic
   weights, whose levels are too close for a mean over all times;
3. the leaving probability of psi_0^z at some times for V = 10;
4. the largest leaving probability of a product state at the times V, V^2 and
   V^3, for the ring with L = 6;
5. for the periodic weights 1, -2, 3 on the ring with L = 6, the smallest
   distance between a level that is even and one that is odd under the
   translation by three sites, the condition of
   LGTLean/Models/Z2Stark/TranslationLimit.lean.

This is a numerical illustration.  The statements for V -> infinity at times of
the order V are proved in LGTLean/Models/Z2Stark/.
"""
import itertools

import numpy as np

ALPHA = (0.5110, -0.4953, 0.7696, 0.2147)
LAM, H = 0.5, 0.54
WEIGHTS = {
    "j": lambda j: j,
    "j^2": lambda j: j * j,
    "j^2+1": lambda j: j * j + 1,
    "1,-2,3": lambda j: (1, -2, 3)[(j - 1) % 3],
}


def pseudo(n, s):
    return tuple(s[j - 1] * s[j] + 2 * n[j] for j in range(len(n)))


def move(n, s, l, kind):
    k = (l + 1) % len(n)
    n, s = list(n), list(s)
    if kind != "flip":
        if n[l] == n[k]:
            return None
        n[l], n[k] = n[k], n[l]
    if kind != "swap":
        s[l] = -s[l]
    return tuple(n), tuple(s)


def free_changes(size, c, ring):
    bonds = range(size if ring else size - 1)
    pairs = [(a, b) for a in bonds for b in bonds if (a - b) % size in (0, 1, size - 1)]
    kinds = ("flip", "swap", "hop")
    found = set()
    for n in itertools.product((0, 1), repeat=size):
        for s in itertools.product((1, -1), repeat=size):
            w = pseudo(n, s)
            for (a, b), t, u in itertools.product(pairs, kinds, kinds):
                x = move(n, s, a, t)
                y = x and move(*x, b, u)
                if not y:
                    continue
                d = tuple(p - q for p, q in zip(pseudo(*y), w))
                if any(d) and sum(p * q for p, q in zip(d, c)) == 0:
                    found.add(max(d, tuple(-v for v in d)))
    return sorted(found)


def model(size, bosons, ring=True):
    conf = [
        (n, s)
        for n in itertools.product((0, 1), repeat=size)
        if sum(n) == bosons
        for s in itertools.product((1, -1), repeat=size)
    ]
    index = {b: i for i, b in enumerate(conf)}
    a1, a2, a3, a4 = ALPHA
    m = np.zeros((len(conf), len(conf)))
    for (n, s), i in index.items():
        m[i, i] -= H * sum(s)
        for l in range(size if ring else size - 1):
            k = (l + 1) % size
            m[index[move(n, s, l, "flip")], i] += LAM * (a3 * n[l] - a4 * n[k] + 1)
            if n[l] != n[k]:
                sign = 1 if n[k] else -1
                m[index[move(n, s, l, "hop")], i] += 1 + LAM * sign * (a1 - a2) * s[l] / 2
                m[index[move(n, s, l, "swap")], i] += LAM * ((a1 + a2) * s[l] / 2 + 1)
    assert np.allclose(m, m.T)
    return conf, index, m, np.array([pseudo(n, s) for n, s in conf])


def parts(psi, w):
    for v in {tuple(w[i]) for i in np.nonzero(psi)[0]}:
        inside = (w == v).all(axis=1)
        yield inside, np.where(inside, psi, 0)


def leaving_mean(m, w, c, v, psi):
    _, u = np.linalg.eigh(m + v * np.diag((w - 1) @ c))
    return sum(((u[~i] ** 2) @ (u.T @ x) ** 2).sum() for i, x in parts(psi, w))


def leaving(m, w, c, v, psi, t):
    e, u = np.linalg.eigh(m + v * np.diag((w - 1) @ c))
    phase = np.exp(-1j * e * t)
    return sum((abs(u[~i] @ (phase * (u.T @ x))) ** 2).sum() for i, x in parts(psi, w))


def worst_leaving(m, w, c, v, times):
    e, u = np.linalg.eigh(m + v * np.diag((w - 1) @ c))
    other = (w[:, None] != w[None]).any(axis=2)
    for t in times:
        prob = abs((u * np.exp(-1j * e * t)) @ u.T) ** 2
        yield (prob * other).sum(axis=0).max()


def parity_distance(conf, index, m, w, c, v):
    half = len(c) // 2

    def turn(x):
        return x[-half:] + x[:-half]

    t = np.zeros_like(m)
    for (n, s), i in index.items():
        t[index[turn(n), turn(s)], i] = 1
    h = m + v * np.diag((w - 1) @ c)
    assert np.allclose(t @ h, h @ t)
    levels = []
    for z in (1, -1):
        e, u = np.linalg.eigh((np.eye(len(m)) + z * t) / 2)
        b = u[:, e > 0.5]
        levels.append(np.linalg.eigvalsh(b.T @ h @ b))
    return abs(levels[0][:, None] - levels[1][None]).min()


def main():
    print("changes of W at no cost of the protection, two neighbouring terms")
    for name, f in WEIGHTS.items():
        for size, ring in itertools.product((4, 6), (True, False)):
            c = [f(j) for j in range(1, size + 1)]
            print(f"  c_j = {name:6} L = {size} {'ring' if ring else 'open'}:",
                  free_changes(size, c, ring))

    conf, index, m, w = model(4, 2)
    wall = np.array([0.25 if n == (1, 1, 0, 0) else 0.0 for n, _ in conf])
    data = [("psi_0^z, L = 4 ring", m, w, wall)]
    for ring in (True, False):
        conf, index, m6, w6 = model(6, 2, ring)
        prod = np.zeros(len(conf))
        prod[index[(0, 1, 0, 0, 0, 1), (-1, -1, 1, 1, 1, 1)]] = 1
        data.append((f"product, L = 6 {'ring' if ring else 'open'}", m6, w6, prod))
    print("mean over all times of the leaving probability")
    for label, mm, ww, psi in data:
        for name, f in WEIGHTS.items():
            if name == "1,-2,3":  # even and odd levels closer than the rounding errors
                continue
            c = np.array([f(j) for j in range(1, ww.shape[1] + 1)], float)
            row = [f"V={v}: {leaving_mean(mm, ww, c, v, psi):.4f}" for v in (10, 30, 100, 300)]
            print(f"  {label:20} c_j = {name:6}", "  ".join(row))
    print("leaving probability of psi_0^z, L = 4, c_j = j, V = 10")
    c = np.arange(1.0, 5)
    for t in (1, 10, 100, 300, 1000, 3000):
        print(f"  t = {t:5}: {leaving(m, w, c, 10, wall, t):.4f}")
    print("largest leaving probability of a product state, L = 6 ring, t = V, V^2, V^3")
    for bosons in (1, 2, 3):
        conf, index, m, w = model(6, bosons)
        for name, f in WEIGHTS.items():
            c = np.array([f(j) for j in range(1, 7)], float)
            for v in (30, 100):
                row = "  ".join(f"{x:.1e}" for x in worst_leaving(m, w, c, v, (v, v**2, v**3)))
                print(f"  N = {bosons}  c_j = {name:6}  V = {v:3}:  {row}")
        c = np.array([1.0, -2, 3] * 2)
        print(f"  N = {bosons}  period three, V = 1: distance of even and odd levels",
              f"{parity_distance(conf, index, m, w, c, 1.0):.1e}")


if __name__ == "__main__":
    main()
