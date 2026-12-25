#!/usr/bin/env python3
"""Protection of the Z2 gauge symmetry by local pseudogenerators with a noncompliant sequence.

The model is that of arXiv:2108.02203v2: H0 + lam H1 + V sum_j c_j (W_j - 1) on an open chain of L
sites with N bosons, c_j = (6 (-1)^j + 5) / 11, J = 1, h = 0.54, and tau^x_{0,1} = s0 fixed. For all
states in the target sector G_j = 1 the script computes the violation 1 - sum_j <G_j> / L, averaged
over infinite time, by exact diagonalization: its maximum over all states and over product states.
For L = 3 and N = 2 it also computes the time evolution of the state of
`LGT.Z2Pseudogenerator.exists_le_violation`.

The coefficients alpha_j are those used in the source for chi = 1.84, normalized to the sum one.
Nothing in the proofs depends on this script. It needs numpy and runs in about a minute.
"""
import itertools

import numpy as np

ALPHA = (0.5110421, -0.4953434, 0.7695617, 0.2147396)


def flip(s, l):
    return s[:l] + (-s[l],) + s[l + 1:]


def model(L, N, h=0.54, a=ALPHA, s0=1):
    """Configurations, H0, H1, the eigenvalues of G_j, and those of sum_j c_j (W_j - 1)."""
    conf = [(n, s) for n in itertools.product((0, 1), repeat=L) if sum(n) == N
            for s in itertools.product((1, -1), repeat=L)]
    ix = {k: i for i, k in enumerate(conf)}
    h0, h1 = np.zeros((len(conf),) * 2), np.zeros((len(conf),) * 2)
    g, w = np.zeros((len(conf), L)), np.zeros((len(conf), L))
    for (n, s), i in ix.items():
        h0[i, i] -= h * sum(s)
        for j in range(L):
            x = (s0 if j == 0 else s[j - 1]) * s[j]
            g[i, j], w[i, j] = (-1) ** n[j] * x, x + 2 * n[j]
        for l in range(L - 1):
            if n[l] != n[l + 1]:
                m = n[:l] + (n[l + 1], n[l]) + n[l + 2:]
                sg = 1 if n[l + 1] else -1
                h0[ix[m, flip(s, l)], i] += 1
                h1[ix[m, s], i] += (a[0] + a[1]) * s[l] / 2
                h1[ix[m, flip(s, l)], i] += sg * (a[0] - a[1]) * s[l] / 2
            h1[ix[n, flip(s, l)], i] += a[2] * n[l] - a[3] * n[l + 1]
    c = np.array([(6 * (-1) ** (j + 1) + 5) / 11 for j in range(L)])
    return conf, h0, h1, g, (w - 1) @ c


def infinite_time(L, N, lam, V, s0):
    conf, h0, h1, g, d = model(L, N, s0=s0)
    target = np.where((g == 1).all(1))[0]
    e, u = np.linalg.eigh(h0 + lam * h1 + V * np.diag(d))
    m = u.T @ ((1 - g.mean(1))[:, None] * u)
    cut = np.r_[0, np.where(np.diff(e) > 1e-9)[0] + 1, len(e)]
    k = np.zeros_like(m)
    for a, b in zip(cut[:-1], cut[1:]):
        k[a:b, a:b] = m[a:b, a:b]
    r = u[target] @ k @ u[target].T
    return np.linalg.eigvalsh(r)[-1], r.diagonal().max(), conf[target[r.diagonal().argmax()]]


def main():
    print("violation averaged over infinite time, lam = 0.1")
    for L, N in ((3, 2), (4, 2), (5, 2), (6, 2), (6, 3)):
        for V in (100.0, 1000.0):
            for s0 in (1, -1):
                x, y, c = infinite_time(L, N, 0.1, V, s0)
                print(f"L={L} N={N} V={V:.0f} s0={s0:+d}: all states {x:.1e}, product states {y:.1e}"
                      + (f" {c}" if y > 1e-2 else ""))
    conf, h0, h1, g, d = model(3, 2)
    for lam in (0.1, 0.03):
        psi = np.zeros(len(conf))
        t = lam * (ALPHA[0] - ALPHA[1]) / 2
        psi[conf.index(((1, 1, 0), (-1, 1, 1)))] = 1 + t
        psi[conf.index(((0, 1, 1), (1, -1, 1)))] = -(1 - t)
        psi /= np.linalg.norm(psi)
        for V in (100.0, 1000.0):
            e, u = np.linalg.eigh(h0 + lam * h1 + V * np.diag(d))
            s = np.linspace(0, 20, 401)
            v = [(1 - g.mean(1)) @ abs(u @ (np.exp(-1j * e * x * V / lam ** 2) * (u.T @ psi))) ** 2
                 for x in s]
            print(f"L=3, lam={lam}, V={V:.0f}: maximal violation {max(v):.3f} at t = "
                  f"{s[int(np.argmax(v))]:.2f} V / lam^2")


if __name__ == "__main__":
    main()
