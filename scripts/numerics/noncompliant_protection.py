#!/usr/bin/env python3
"""Exact dynamics of the spin-1/2 quantum link model under the noncompliant gauge protection.

The model is that of arXiv:2104.07040v1 with S = 1/2, a = 1, on a ring of L sites, as in
``LGTLean/Models/QuantumLinkRing/Defs.lean``: H = H0 + lam H1 + V sum_j (-1)^(j+1) G_j. The script
prints the gauge violation (1/L) sum_j <G_j^2> at the times t = s V / lam^2, for the initial state of
the source, for the resonant state of ``NoncompliantResonance.lean`` (L = 6), and the largest value
over all normalized states that satisfy Gauss's law. It needs numpy and runs in a few seconds.

    python3 scripts/numerics/noncompliant_protection.py
"""

import numpy as np

SPIN = np.sqrt(0.75)


def moves(c, L):
    """The gauge-invariant hops and the error terms from the configuration c = (matter, links)."""
    n, m = c
    hops, errors = [], []
    for j in range(L):
        k = (j + 1) % L
        pair = tuple(1 - x if i in (j, k) else x for i, x in enumerate(n))
        flip = tuple(1 - x if i == j else x for i, x in enumerate(m))
        if n[j] == n[k]:
            errors.append(((pair, m), 1.0))
            if n[j] != m[j]:
                hops.append((pair, flip))
        errors.append(((n, flip), 1 / SPIN))
    return hops, errors


def charges(c, L):
    n, m = c
    return [n[j] + m[j - 1] + m[j] - 1 for j in range(L)]


def model(L, J, mu, lam):
    start = ((0,) * L, tuple(j % 2 for j in range(L)))
    basis, index, entries = [start], {start: 0}, []
    for i, c in enumerate(basis):  # the list grows during the loop
        hops, errors = moves(c, L)
        for d, x in [(d, -J / (2 * SPIN)) for d in hops] + [(d, lam * x) for d, x in errors]:
            if d not in index:
                index[d] = len(basis)
                basis.append(d)
            entries.append((index[d], i, x))
    H = np.diag([mu * (sum(n) - L / 2) for n, _ in basis])
    for i, j, x in entries:
        H[i, j] += x
    q = np.array([charges(c, L) for c in basis])
    return H, q, index


def main():
    lam = 0.3
    for L, mu in ((4, 0.5), (6, 0.0), (6, 0.1), (6, 0.5)):
        H, q, index = model(L, 1.0, mu, lam)
        phys = np.flatnonzero(~q.any(axis=1))
        states = {"source": np.eye(len(H))[0]}
        if L == 6:
            v = np.zeros(len(H))
            for m, x in (("101000", 1), ("010100", -1), ("000101", 1), ("100010", -1),
                         ("010010", 1), ("001001", -1)):
                m = tuple(map(int, m))
                v[index[tuple(1 - m[j - 1] - m[j] for j in range(L)), m]] = x / np.sqrt(6)
            states["resonant"] = v
        for V in (20, 40, 80):
            E, U = np.linalg.eigh(H - V * np.diag(q.sum(axis=1)))
            for s in (0.5, 1, 2, 5, 20):
                W = (U * np.exp(-1j * E * s * V / lam**2)) @ U.T
                g = (q**2).sum(axis=1) / L
                out = [f"{k} {abs(W @ v) ** 2 @ g:.4f}" for k, v in states.items()]
                A = W[:, phys]
                top = np.linalg.eigvalsh(A.conj().T @ (g[:, None] * A))[-1]
                print(f"L={L} mu={mu} V={V} s={s}:", ", ".join(out), f", largest {top:.4f}")


if __name__ == "__main__":
    main()
